import sys; sys.dont_write_bytecode = True
r"""XACML 3.0 writers for U1.

  * a small construction kit (rule, policy, pset, match, is_in, ...) that returns XACML 3.0
    text; the synthetic cases, the reduction gadgets and the random policies of the
    differential tests are all built with it and then compiled like any policy file;
  * export_tree: a compiled tree back to standard XACML 3.0 (the normal form).  It lets the
    real engines evaluate (a) a tree whose algorithm was switched in memory (the DUP / PUD
    trap) and (b) the FACPL e-health sets, whose original files both engines refuse;
  * random_policy / random_requests for differential testing against Balana and AuthzForce.
"""
import random
from pathlib import Path
from xml.sax.saxutils import escape, quoteattr

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import u1_compiler as C  # noqa: E402

XC = C.XC
NS3, XS = XC.NS3, XC.XS
CAT = {'s': XC.CAT_SUBJECT, 'r': XC.CAT_RESOURCE, 'a': XC.CAT_ACTION, 'e': XC.CAT_ENV}
FN30 = {'string-equal-ignore-case', 'any-of', 'any-of-any', 'all-of', 'map'}
_A3 = 'urn:oasis:names:tc:xacml:3.0:{}-combining-algorithm:{}'
_A1 = 'urn:oasis:names:tc:xacml:1.0:{}-combining-algorithm:{}'
_A11 = 'urn:oasis:names:tc:xacml:1.1:{}-combining-algorithm:{}'
RULE_ALGS = ('DO', 'PO', 'FA', 'DUP', 'PUD', 'LDO_R', 'LPO_R')
SET_ALGS = ('DO', 'PO', 'FA', 'OOA', 'DUP', 'PUD', 'LDO_P', 'LPO_P')


class NotExportable(ValueError):
    pass


def fn_urn(fn):
    return f"urn:oasis:names:tc:xacml:{'3.0' if fn in FN30 else '1.0'}:function:{fn}"


def alg_urn(alg, level, ordered=False):
    """level 'rule' (inside a Policy) or 'policy' (inside a PolicySet)."""
    if alg in ('DO', 'PO'):
        return _A3.format(level, ('ordered-' if ordered else '') + ('deny' if alg == 'DO' else 'permit') + '-overrides')
    if alg in ('DUP', 'PUD'):
        return _A3.format(level, 'deny-unless-permit' if alg == 'DUP' else 'permit-unless-deny')
    if alg == 'FA':
        return _A1.format(level, 'first-applicable')
    if alg == 'OOA':
        return _A1.format('policy', 'only-one-applicable')
    name = ('deny' if alg.startswith('LDO') else 'permit') + '-overrides'
    return (_A11.format(level, 'ordered-' + name) if ordered else _A1.format(level, name))


# ------------------------------------------------------------------ construction kit
def key(cat, name, dtype='string'):
    return XC.AttrKey(CAT[cat], 'urn:u1:' + name, dtype)


def des(k, mbp=False):
    tag, attr = ('AttributeSelector', 'Path') if k.selector else ('AttributeDesignator', 'AttributeId')
    return (f'<{tag} Category={quoteattr(k.category)} {attr}={quoteattr(k.attr_id)} '
            f'DataType={quoteattr(XS + k.dtype)} MustBePresent="{"true" if mbp else "false"}"/>')


def val(v, dtype='string'):
    return f'<AttributeValue DataType={quoteattr(XS + dtype)}>{escape(XC.render_value(v, dtype))}</AttributeValue>'


def match(k, v, mbp=False, fn=None):
    return f'<Match MatchId={quoteattr(fn_urn(fn or k.dtype + "-equal"))}>{val(v, k.dtype)}{des(k, mbp)}</Match>'


def target(*anyofs):
    """Each argument is one AnyOf: a list of AllOf's, each a list of match(...) strings."""
    if not anyofs:
        return '<Target/>'
    return '<Target>' + ''.join('<AnyOf>' + ''.join('<AllOf>' + ''.join(ms) + '</AllOf>' for ms in ao) + '</AnyOf>'
                                for ao in anyofs) + '</Target>'


def apply(fn, *args):
    return f'<Apply FunctionId={quoteattr(fn_urn(fn))}>{"".join(args)}</Apply>'


def is_in(k, v, mbp=False):
    return apply(k.dtype + '-is-in', val(v, k.dtype), des(k, mbp))


def eq1(k, v, mbp=False):
    return apply(k.dtype + '-equal', apply(k.dtype + '-one-and-only', des(k, mbp)), val(v, k.dtype))


def c_and(*fs):
    return apply('and', *fs)


def c_or(*fs):
    return apply('or', *fs)


def c_not(f):
    return apply('not', f)


def ob(kind, oid, effect, *assigns):
    """assigns: (attribute id, 'text') | (attribute id, ('d', key, mbp)) | (attribute id, ('1', key, mbp))."""
    tag, ida, effa = (('ObligationExpression', 'ObligationId', 'FulfillOn') if kind == 'O'
                      else ('AdviceExpression', 'AdviceId', 'AppliesTo'))
    body = ''
    for aid, x in assigns:
        if isinstance(x, str):
            inner = val(x)
        elif x[0] == 'd':
            inner = des(x[1], x[2])
        else:
            inner = apply(x[1].dtype + '-one-and-only', des(x[1], x[2]))
        body += f'<AttributeAssignmentExpression AttributeId={quoteattr(aid)}>{inner}</AttributeAssignmentExpression>'
    return kind, f'<{tag} {ida}={quoteattr(oid)} {effa}="{"Permit" if effect == "P" else "Deny"}">{body}</{tag}>'


def _obs(obs):
    out = ''
    for kind, tag in (('O', 'ObligationExpressions'), ('A', 'AdviceExpressions')):
        xs = [x for k, x in obs if k == kind]
        if xs:
            out += f'<{tag}>' + ''.join(xs) + f'</{tag}>'
    return out


def rule(rid, effect, tgt='', cond='', obs=()):
    c = f'<Condition>{cond}</Condition>' if cond else ''
    return f'<Rule RuleId={quoteattr(rid)} Effect="{"Permit" if effect == "P" else "Deny"}">{tgt}{c}{_obs(obs)}</Rule>'


def policy(pid, alg, rules, tgt='<Target/>', obs=(), ordered=False):
    return (f'<Policy PolicyId={quoteattr(pid)} Version="1.0" RuleCombiningAlgId="{alg_urn(alg, "rule", ordered)}">'
            f'{tgt}{"".join(rules)}{_obs(obs)}</Policy>')


def pset(pid, alg, children, tgt='<Target/>', obs=(), ordered=False):
    return (f'<PolicySet PolicySetId={quoteattr(pid)} Version="1.0" '
            f'PolicyCombiningAlgId="{alg_urn(alg, "policy", ordered)}">{tgt}{"".join(children)}{_obs(obs)}</PolicySet>')


def doc(xml):
    """Add the XML declaration and the XACML 3.0 namespace to the root element."""
    i = xml.index(' ')
    return f'<?xml version="1.0" encoding="UTF-8"?>\n{xml[:i]} xmlns="{NS3}"{xml[i:]}\n'


# ------------------------------------------------------------------ compiled tree -> XACML 3.0
def export_tree(tree):
    """Standard XACML 3.0 text of a compiled tree (algorithms taken from node.alg, so a
    switch made in memory is exported).  Equality tests are typed by their attribute, which
    repairs the anyURI / string mixtures of the FACPL files without changing any value."""
    atoms = tree.atoms

    def a_match(a):
        k = a.keys[0]
        fn = (k.dtype + '-equal') if a.fn in XC.EQUALITY else a.fn
        return f'<Match MatchId={quoteattr(fn_urn(fn))}>{val(a.consts[0], k.dtype)}{des(k, a.mbp[0])}</Match>'

    def tgt(f):
        if f == XC.TRUE:
            return '<Target/>'
        out = []
        for c in (f[2] if f[0] == 'and' else (f,)):
            allofs = []
            for d in (c[2] if c[0] == 'or' else (c,)):
                terms = d[2] if d[0] == 'and' else (d,)
                if any(t[0] != 'A' or atoms[t[1]].kind != 'match' for t in terms) or \
                        any(x[1] == 'seq_x2' for x in (f, c, d) if x[0] in ('and', 'or')):
                    raise NotExportable('target is not an AnyOf / AllOf / Match form')
                allofs.append([a_match(atoms[t[1]]) for t in terms])
            out.append(allofs)
        return target(*out)

    def expr(f):
        if f[0] == 'A':
            a = atoms[f[1]]
            k = a.keys[0]
            if a.kind == 'match':
                fn = (k.dtype + '-equal') if a.fn in XC.EQUALITY else a.fn
                return apply('any-of', f'<Function FunctionId={quoteattr(fn_urn(fn))}/>', val(a.consts[0], k.dtype),
                             des(k, a.mbp[0]))
            if a.kind == 'cmp1':
                one, c = apply(k.dtype + '-one-and-only', des(k, a.mbp[0])), val(a.consts[0], k.dtype)
                return apply(a.fn, c, one) if a.const_first else apply(a.fn, one, c)
            if a.kind == 'is_in':
                return is_in(k, a.consts[0], a.mbp[0])
            if a.kind == 'member':
                return apply(k.dtype + '-at-least-one-member-of',
                             apply(k.dtype + '-bag', *[val(c, k.dtype) for c in a.consts]), des(k, a.mbp[0]))
            if a.kind == 'bool1':
                return apply('boolean-one-and-only', des(k, a.mbp[0]))
            return apply('any-of-any', f'<Function FunctionId={quoteattr(fn_urn(a.fn))}/>',
                         des(a.keys[0], a.mbp[0]), des(a.keys[1], a.mbp[1]))
        if f[0] == 'not':
            return c_not(expr(f[1]))
        if f[0] == 'T':
            raise NotExportable('constant inside a condition')
        return apply(f[0], *[expr(p) for p in f[2]])

    def obs(n):
        return [ob(o.kind, o.oid, o.effect, *[(aid, x[1] if x[0] == 'c' else x) for aid, x in o.assigns])
                for o in n.obs]

    def node(nid):
        n = tree.nodes[nid]
        if isinstance(n, C.RuleNode):
            return rule(nid, n.effect, tgt(n.target) if n.target != XC.TRUE else '',
                        expr(n.condition) if n.condition is not None else '', obs(n))
        kids = [node(c) for c in n.children]
        make = pset if n.kind == 'PolicySet' else policy
        return make(nid, n.alg, kids, tgt(n.target), obs(n), n.ordered and n.alg not in ('FA', 'OOA'))

    return doc(node(tree.root))


# ------------------------------------------------------------------ random policies and requests
def random_policy(rng, depth=2, width=3, n_keys=3, values=('a', 'b', 'c'), set_algs=SET_ALGS,
                  rule_algs=RULE_ALGS, p_ob=0.35, p_cond=0.5, p_mbp=0.2, p_target=0.6):
    """(xml text, keys).  A random PolicySet / Policy / Rule tree over a few string keys."""
    keys = [key('srae'[i % 4], f'k{i}') for i in range(n_keys)]
    count = [0]

    def nid(prefix):
        count[0] += 1
        return f'{prefix}{count[0]}'

    def m():
        return match(rng.choice(keys), rng.choice(values), rng.random() < p_mbp)

    def tgt(p=p_target):
        if rng.random() >= p:
            return None
        return target(*[[[m() for _ in range(rng.choice((1, 1, 2)))] for _ in range(rng.choice((1, 1, 2)))]
                        for _ in range(rng.choice((1, 1, 2)))])

    def cond(d=2):
        r = rng.random()
        if d == 0 or r < 0.45:
            k, v, mbp = rng.choice(keys), rng.choice(values), rng.random() < p_mbp
            return is_in(k, v, mbp) if rng.random() < 0.7 else eq1(k, v, mbp)
        if r < 0.6:
            return c_not(cond(d - 1))
        return (c_and if r < 0.8 else c_or)(*[cond(d - 1) for _ in range(2)])

    def obs():
        out = []
        while rng.random() < p_ob and len(out) < 2:
            assigns = [('note', rng.choice(('x', 'y')))]
            r = rng.random()
            if r < 0.5:
                k = rng.choice(keys)
                form = ('1', k, False) if r < 0.15 else ('d', k, r < 0.3)
                assigns.append(('who', form))
            out.append(ob(rng.choice('OOA'), nid('ob'), rng.choice('PD'), *assigns))
        return out

    def mk_rule():
        return rule(nid('r'), rng.choice('PD'), tgt() or '', cond() if rng.random() < p_cond else '', obs())

    def mk_policy():
        alg = rng.choice(rule_algs)
        return policy(nid('p'), alg, [mk_rule() for _ in range(rng.randint(1, width))], tgt() or '<Target/>',
                      obs(), alg in ('DO', 'PO') and rng.random() < 0.25)

    def mk_set(d):
        alg = rng.choice(set_algs)
        kids = [mk_set(d - 1) if (d > 1 and rng.random() < 0.4) else mk_policy() for _ in range(rng.randint(1, width))]
        return pset(nid('s'), alg, kids, tgt() or '<Target/>', obs(), alg in ('DO', 'PO') and rng.random() < 0.25)

    return doc(mk_set(depth) if depth > 0 else mk_policy()), keys


def random_requests(rng, keys, n, values=('a', 'b', 'c', 'z')):
    out = []
    for _ in range(n):
        bags = {}
        for k in keys:
            r = rng.random()
            if r < 0.25:
                continue
            bags[k] = tuple(rng.sample(values, 1 if r < 0.8 else 2))
        out.append(C.Request(bags))
    return out
