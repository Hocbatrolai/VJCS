import sys; sys.dont_write_bytecode = True
r"""Reference interpreter of AWS IAM identity-based policies (stand-alone: stdlib only).

It reads the JSON documents as AWS publishes them and follows the public IAM documentation
("Policy evaluation logic", "IAM JSON policy elements: Condition operators", "Multivalued
context keys", "Policy variables").  It imports nothing from the U2 compiler: wildcards are
matched by a two-pointer scan here and by regular expressions on the compiled side, so a
disagreement between the two is a real finding.

Decision of one request against the policies attached to an identity:

    ExplicitDeny   some Deny statement matches
    Allow          no Deny statement matches and some Allow statement matches
    ImplicitDeny   otherwise                      (the default)

decide_layers() adds the intersection rule of permissions boundaries / SCPs: an explicit
Deny in any layer wins; otherwise every layer must allow.

Conventions fixed where the documentation leaves room (the compiled side follows the same):
  * a context key is a list of strings; an absent key and an empty list are the same;
  * a policy value with an unresolved policy variable matches nothing;
  * no set operator: a positive operator holds when SOME request value matches some policy
    value, a negated one when NO request value matches (so it holds for an absent key);
  * ForAllValues holds vacuously for an absent key, ForAnyValue fails for it;
  * ...IfExists holds for an absent key, whatever the operator; Null tests presence only;
  * a value that does not parse (number, date, address) matches nothing;
  * resource patterns are matched as whole strings (case-sensitive), actions ignoring case;
    Arn operators match the six colon-separated parts one by one.

This is an interpreter of the documented semantics, not AWS itself: no call to the IAM
policy simulator is made anywhere in U2.
"""
import ipaddress
from datetime import datetime, timezone

NEGATED = {'StringNotEquals': 'StringEquals', 'StringNotEqualsIgnoreCase': 'StringEqualsIgnoreCase',
           'StringNotLike': 'StringLike', 'NumericNotEquals': 'NumericEquals', 'DateNotEquals': 'DateEquals',
           'NotIpAddress': 'IpAddress', 'ArnNotEquals': 'ArnEquals', 'ArnNotLike': 'ArnLike'}
POSITIVE = {'StringEquals', 'StringEqualsIgnoreCase', 'StringLike', 'NumericEquals', 'NumericLessThan',
            'NumericLessThanEquals', 'NumericGreaterThan', 'NumericGreaterThanEquals', 'DateEquals', 'DateLessThan',
            'DateLessThanEquals', 'DateGreaterThan', 'DateGreaterThanEquals', 'Bool', 'BinaryEquals', 'IpAddress',
            'ArnEquals', 'ArnLike'}


def as_list(x):
    if x is None:
        return []
    if isinstance(x, bool):
        return ['true' if x else 'false']
    if isinstance(x, (str, int, float)):
        return [str(x)]
    out = []
    for y in x:
        out += as_list(y)
    return out


def statements(doc):
    """Statements of a policy document or of the {"PolicyVersion": {"Document": ...}} wrapper."""
    doc = doc.get('PolicyVersion', {}).get('Document', doc) if 'PolicyVersion' in doc else doc
    st = doc.get('Statement', [])
    return [st] if isinstance(st, dict) else list(st)


def split_op(name):
    """'ForAllValues:StringLikeIfExists' -> ('ForAllValues', 'StringLike', True)."""
    quant, _, base = name.rpartition(':')
    ifx = base.endswith('IfExists')
    return quant, (base[:-8] if ifx else base), ifx


# ------------------------------------------------------------------ patterns
def tokens(pattern, ctx, wild=True):
    """[('L', text) | ('*',) | ('?',)] after variable substitution; None: unresolved variable."""
    out, lit, i, n = [], '', 0, len(pattern)
    while i < n:
        ch = pattern[i]
        if ch == '$' and i + 1 < n and pattern[i + 1] == '{':
            j = pattern.find('}', i)
            if j < 0:
                lit += ch
                i += 1
                continue
            body = pattern[i + 2:j]
            if body in ('*', '?', '$'):
                lit += body
            else:
                key, _, dflt = body.partition(',')
                vals = ctx.get(key.strip().lower(), [])
                dflt = dflt.strip()
                if len(vals) == 1:
                    lit += vals[0]
                elif not vals and len(dflt) >= 2 and dflt[0] == dflt[-1] == "'":
                    lit += dflt[1:-1]
                else:
                    return None
            i = j + 1
            continue
        if wild and ch in '*?':
            if lit:
                out.append(('L', lit))
                lit = ''
            out.append((ch,))
        else:
            lit += ch
        i += 1
    if lit:
        out.append(('L', lit))
    return out


_STAR, _ONE = object(), object()


def glob(toks, s, fold=False):
    """Does the token list match the whole string?  The classic two-pointer scan: on a
    mismatch go back to the last `*` and let it swallow one more character."""
    if toks is None:
        return False
    pat = []
    for t in toks:
        if t[0] == 'L':
            pat.extend(t[1].lower() if fold else t[1])
        else:
            pat.append(_STAR if t[0] == '*' else _ONE)
    if fold:
        s = s.lower()
    i = j = 0
    star, mark = -1, 0
    n, m = len(s), len(pat)
    while i < n:
        if j < m and (pat[j] is _ONE or pat[j] == s[i]):
            i += 1
            j += 1
        elif j < m and pat[j] is _STAR:
            star, mark = j, i
            j += 1
        elif star >= 0:
            j = star + 1
            mark += 1
            i = mark
        else:
            return False
    while j < m and pat[j] is _STAR:
        j += 1
    return j == m


def match_action(pattern, action):
    return glob(tokens(pattern, {}), action, fold=True)


def match_resource(pattern, resource, ctx):
    return glob(tokens(pattern, ctx), resource)


def _arn_parts(v):
    out, cur, inside, i = [], '', False, 0
    while i < len(v):
        ch = v[i]
        if ch == '$' and v[i + 1:i + 2] == '{':
            inside = True
        elif ch == '}':
            inside = False
        if ch == ':' and not inside and len(out) < 5:
            out.append(cur)
            cur = ''
        else:
            cur += ch
        i += 1
    return out + [cur]


def _number(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def _instant(x):
    x = str(x).strip()
    body = x[1:] if x[:1] == '-' else x
    if body.replace('.', '', 1).isdigit():
        return float(x)
    try:
        d = datetime.fromisoformat(x.replace('Z', '+00:00'))
    except ValueError:
        return None
    return (d if d.tzinfo else d.replace(tzinfo=timezone.utc)).timestamp()


def _compare(kind, a, b):
    return {'Equals': a == b, 'LessThan': a < b, 'LessThanEquals': a <= b, 'GreaterThan': a > b,
            'GreaterThanEquals': a >= b}[kind]


def value_matches(op, x, v, ctx):
    """One request value against one policy value under a positive operator."""
    if op in ('StringEquals', 'BinaryEquals'):
        t = tokens(v, ctx, wild=False)
        return t is not None and ''.join(p[1] for p in t) == x
    if op == 'StringEqualsIgnoreCase':
        t = tokens(v, ctx, wild=False)
        return t is not None and ''.join(p[1] for p in t).lower() == x.lower()
    if op == 'StringLike':
        return glob(tokens(v, ctx), x)
    if op in ('ArnEquals', 'ArnLike'):
        xs, vs = x.split(':', 5), _arn_parts(v)
        return len(xs) == 6 and len(vs) == 6 and all(glob(tokens(b, ctx), a) for a, b in zip(xs, vs))
    if op == 'Bool':
        return x.lower() in ('true', 'false') and x.lower() == v.lower()
    if op.startswith('Numeric'):
        a, b = _number(x), _number(v)
        return a is not None and b is not None and _compare(op[len('Numeric'):], a, b)
    if op.startswith('Date'):
        a, b = _instant(x), _instant(v)
        return a is not None and b is not None and _compare(op[len('Date'):], a, b)
    if op == 'IpAddress':
        try:
            return ipaddress.ip_address(x) in ipaddress.ip_network(v, strict=False)
        except ValueError:
            return False
    raise ValueError('unknown condition operator ' + op)


# Counterfactual switches (analysis only; both True is the documented semantics):
# VACUOUS_FORALL = False makes ForAllValues fail on an absent key, IFEXISTS_ABSENT = False
# makes ...IfExists fail on an absent key.
VACUOUS_FORALL = True
IFEXISTS_ABSENT = True


def clause(opname, key, policy_values, ctx):
    quant, base, ifx = split_op(opname)
    xs = ctx.get(key.lower(), [])
    vals = as_list(policy_values)
    if base == 'Null':
        return any((len(xs) == 0) == (v.lower() == 'true') for v in vals)
    if ifx and not xs:
        return IFEXISTS_ABSENT
    if quant == 'ForAllValues' and not xs:
        return VACUOUS_FORALL
    neg = base in NEGATED
    pos = NEGATED.get(base, base)
    if pos not in POSITIVE:
        raise ValueError('unknown condition operator ' + opname)

    def hit(x):
        m = any(value_matches(pos, x, v, ctx) for v in vals)
        return (not m) if neg else m

    if quant == 'ForAllValues':
        return all(hit(x) for x in xs)
    if quant == 'ForAnyValue':
        return any(hit(x) for x in xs)
    if quant:
        raise ValueError('unknown set operator ' + quant)
    return all(hit(x) for x in xs) if neg else any(hit(x) for x in xs)


def condition_holds(cond, ctx):
    return all(clause(op, key, vals, ctx) for op, kv in (cond or {}).items() for key, vals in kv.items())


def statement_matches(st, req):
    ctx = req['context']
    if 'NotAction' in st:
        if any(match_action(p, req['action']) for p in as_list(st['NotAction'])):
            return False
    elif not any(match_action(p, req['action']) for p in as_list(st.get('Action'))):
        return False
    if 'NotResource' in st:
        if any(match_resource(p, req['resource'], ctx) for p in as_list(st['NotResource'])):
            return False
    elif 'Resource' in st and not any(match_resource(p, req['resource'], ctx) for p in as_list(st['Resource'])):
        return False
    return condition_holds(st.get('Condition'), ctx)


def normal_request(req):
    """Context keys are case-insensitive; values are lists of strings."""
    return {'action': req['action'], 'resource': req.get('resource', '*'),
            'context': {k.lower(): as_list(v) for k, v in req.get('context', {}).items()}}


def decide(docs, req):
    """'Allow' | 'ExplicitDeny' | 'ImplicitDeny' for the union of the policy documents."""
    req = normal_request(req)
    allow = False
    for doc in docs:
        for st in statements(doc):
            if statement_matches(st, req):
                if st.get('Effect') == 'Deny':
                    return 'ExplicitDeny'
                allow = True
    return 'Allow' if allow else 'ImplicitDeny'


def decide_layers(layers, req):
    """Identity policies, permissions boundary, SCPs ...: each layer is a list of documents."""
    res = [decide(docs, req) for docs in layers]
    if 'ExplicitDeny' in res:
        return 'ExplicitDeny'
    return 'Allow' if all(r == 'Allow' for r in res) else 'ImplicitDeny'
