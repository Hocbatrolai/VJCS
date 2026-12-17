import sys; sys.dont_write_bytecode = True
r"""AWS IAM -> U1 tree  DUP[ DO[ statement ... ] ]  with closure-bag headers, and workload W4.

Mapping (Corollary 6.1 of U1, now executable)
  statement Allow / Deny        rule Permit / Deny
  Action, Resource              target: memberships in the prefix-closure bags of the action
                                (case-folded) and of the resource; a pattern that is not
                                `exact` or `prefix*` adds its literal prefix as a necessary
                                membership and one residual glob key ["g", ...]
  NotAction, NotResource        the negated disjunction (no header constraint follows)
  Condition                     rule condition: a Kleene formula over elementwise keys
                                ["e", op, key, values] whose bag holds '1' / '0' per request
                                value.  With a1 = ('1' in bag), a0 = ('0' in bag):
                                    op, ForAnyValue:op            a1
                                    negated op, ForAllValues:neg  not a1      (true on an empty bag)
                                    ForAllValues:op               not a0      (true on an empty bag)
                                    ForAnyValue:negated op        a0
                                    ...IfExists                   X or (not a1 and not a0)
                                    Null true / false             not present / present
                                so the vacuous truth of ForAllValues, IfExists and Null are
                                consequences of the bag algebra, not special cases.
  identity (attached policies)  DUP[ DO[ policies ] ]; an explicit Deny is a D below the DUP,
                                the default deny is NA below it.
  boundary / SCP layers         DO[ DUP[DO[layer 1]], DUP[DO[layer 2]], ... ]

Layouts: 'doc' keeps policies and statements in document order; 'trie' splits every statement
by the service of its actions (a statement is a disjunction over its actions) and sorts the
pieces by service, so the k-ary index over the DO vertex becomes a prefix trie on the action.
"""
import random
from collections import Counter, defaultdict

import u2_common as K
from u2_common import P, D, TRUE

KA = K.dkey('px', 'action', 1)
KR = K.dkey('px', 'resource', 0)
KP = K.dkey('hpx', 'principal')
FREE = ('action', 'resource', 'principal')
NEG = {'StringNotEquals': 'StringEquals', 'StringNotEqualsIgnoreCase': 'StringEqualsIgnoreCase',
       'StringNotLike': 'StringLike', 'NumericNotEquals': 'NumericEquals', 'DateNotEquals': 'DateEquals',
       'NotIpAddress': 'IpAddress', 'ArnNotEquals': 'ArnEquals', 'ArnNotLike': 'ArnLike'}
POLICY_DIR = K.EXT / 'IAMTrail' / 'policies'


def _list(x):
    if x is None:
        return []
    if isinstance(x, bool):
        return ['true' if x else 'false']
    if isinstance(x, (str, int, float)):
        return [str(x)]
    return [z for y in x for z in _list(y)]


def stmts(doc):
    if 'PolicyVersion' in doc:
        doc = doc['PolicyVersion'].get('Document', {})
    st = doc.get('Statement', [])
    return [st] if isinstance(st, dict) else list(st)


def split_op(name):
    quant, _, base = name.rpartition(':')
    ifx = base.endswith('IfExists')
    return quant, (base[:-8] if ifx else base), ifx


# ------------------------------------------------------------------ compiler
def pattern_formula(tb, key, base, fold, patterns):
    """Disjunction of patterns over one raw attribute, as memberships in its closure bag."""
    pure, parts = [], []
    for p in patterns:
        q = p.lower() if fold else p
        if K.is_plain(q):
            pure.append('=' + K.plain_text(q))
            continue
        head = q.rstrip('*')
        if '${' not in q and '*' not in head and '?' not in head:
            if not head:
                return TRUE                                  # the pattern `*`
            pure.append('^' + head)
            continue
        lit = K.literal_prefix(q)
        parts.append(K.AND([tb.member(key, ['^' + lit]) if lit else TRUE,
                            tb.eq(K.dkey('g', base, fold, q), '1')]))
    return K.OR(([tb.member(key, pure)] if pure else []) + parts)


def clause_formula(tb, opname, key, values):
    quant, base, ifx = split_op(opname)
    key, vals = key.lower(), _list(values)
    if base == 'Null':
        present = tb.eq(K.dkey('e', 'Any', key, []), '1')
        return K.OR([K.NOT(present) if v.lower() == 'true' else present for v in vals])
    neg, pos = base in NEG, NEG.get(base, base)
    ek = K.dkey('e', pos, key, vals)
    a1, a0 = tb.eq(ek, '1'), tb.eq(ek, '0')
    if quant == 'ForAllValues':
        x = K.NOT(a1) if neg else K.NOT(a0)
    elif quant == 'ForAnyValue':
        x = a0 if neg else a1
    elif quant:
        raise ValueError('unknown set operator ' + quant)
    else:
        x = K.NOT(a1) if neg else a1
    if ifx:
        x = K.OR([x, K.AND([K.NOT(a1), K.NOT(a0)])])
    return x


def stmt_rule(tb, nid, st):
    parts = []
    if 'NotAction' in st:
        parts.append(K.NOT(pattern_formula(tb, KA, 'action', 1, _list(st['NotAction']))))
    else:
        parts.append(pattern_formula(tb, KA, 'action', 1, _list(st.get('Action'))))
    if 'NotResource' in st:
        parts.append(K.NOT(pattern_formula(tb, KR, 'resource', 0, _list(st['NotResource']))))
    elif 'Resource' in st:
        parts.append(pattern_formula(tb, KR, 'resource', 0, _list(st['Resource'])))
    cond = K.AND([clause_formula(tb, op, key, vals) for op, kv in (st.get('Condition') or {}).items()
                  for key, vals in kv.items()])
    return tb.rule(nid, P if st.get('Effect') == 'Allow' else D, K.AND(parts), cond)


def service_of(pattern):
    q = pattern.lower()
    i = q.find(':')
    w = min([j for j in (q.find('*'), q.find('?'), q.find('$')) if j >= 0], default=len(q))
    return q[:i + 1] if 0 <= i < w else ''


def shred(st):
    """A statement as one statement per action service (its Action list is a disjunction)."""
    if 'Action' not in st:
        return [('', st)]
    groups = defaultdict(list)
    for p in _list(st['Action']):
        groups[service_of(p)].append(p)
    return [(svc, dict(st, Action=ps)) for svc, ps in sorted(groups.items())]


def identity_vertex(tb, nid, docs, layout='doc', target=TRUE):
    """The DO vertex over every statement of the documents attached to one identity."""
    if layout == 'doc':
        kids = []
        for i, doc in enumerate(docs):
            rules = [stmt_rule(tb, f'{nid}.{i}.{j}', st) for j, st in enumerate(stmts(doc))]
            kids.append(tb.policy(f'{nid}.{i}', 'DO', rules, kind='Policy'))
        return tb.policy(nid, 'DO', kids, target)
    if layout != 'trie':
        raise ValueError(layout)
    items = [(svc, i, j, n, part) for i, doc in enumerate(docs) for j, st in enumerate(stmts(doc))
             for n, (svc, part) in enumerate(shred(st))]
    items.sort(key=lambda x: x[:4])
    rules = [stmt_rule(tb, f'{nid}.{n}', it[4]) for n, it in enumerate(items)]
    return tb.policy(nid, 'DO', rules, target, kind='Policy')


def identity_tree(name, docs, layout='doc'):
    tb = K.TB(name)
    tb.policy('n0', 'DUP', [identity_vertex(tb, 'n0.0', docs, layout)])
    return tb.tree('n0')


def typed_tree(name, docs, layout='doc'):
    """No collapse at the root: the value P / D / NA is Allow / explicit Deny / implicit Deny."""
    tb = K.TB(name)
    identity_vertex(tb, 'n0', docs, layout)
    return tb.tree('n0')


def layered_tree(name, layers, layout='doc'):
    """Identity policies with permissions boundary / SCP layers: every layer must allow."""
    tb = K.TB(name)
    kids = [tb.policy(f'n0.{i}', 'DUP', [identity_vertex(tb, f'n0.{i}.0', docs, layout)]) for i, docs in enumerate(layers)]
    tb.policy('n0', 'DO', kids)
    return tb.tree('n0')


def store_tree(name, identities, layout='doc', lift_stop=True):
    """One account: DUP over the identities (principal, documents), ordered by hashed name.
    lift_stop: the action constraints of an identity stay in its own header and are not merged
    into the split pages above it (fewer bytes, slightly more pages; ablation in the results)."""
    tb = K.TB(name)
    kids = []
    for n, (who, docs) in enumerate(sorted(identities, key=lambda x: K.hx(x[0]))):
        kids.append(identity_vertex(tb, f'n0.{n}', docs, layout, tb.member(KP, ['=' + K.hx(who)])))
        tb.nodes[kids[-1]].lift_stop = lift_stop
    tb.policy('n0', 'DUP', kids)
    return tb.tree('n0')


def engine(tree, k=16, mode='ii', hcap=64, **kw):
    xi = [key for key in (KA, KR, KP) if key in set(tree.keys)]
    return K.Engine2(tree, xi, k, mode, hcap=hcap, free=FREE, **kw)


def ctx_of(req):
    d = {k.lower(): _list(v) for k, v in req.get('context', {}).items()}
    d['action'] = [req['action']]
    d['resource'] = [req.get('resource', '*')]
    if req.get('principal'):
        d['principal'] = [req['principal']]
    return K.Ctx(d)


IAM = {P: 'Allow', D: 'Deny'}


# ------------------------------------------------------------------ corpus
SNAPSHOT_ZIP = K.C.DATA / 'aws_iam_mamip_sample' / 'MAMIP_policies_snapshot.zip'


def _parse_policy(raw):
    doc = K.json.loads(raw.decode('utf-8'))
    if isinstance(doc.get('PolicyVersion', {}).get('Document'), str):
        doc['PolicyVersion']['Document'] = K.json.loads(doc['PolicyVersion']['Document'])
    return doc


def load_corpus(source='snapshot'):
    """({name: document}, [unparsable file names]) of the AWS managed policies.
    'snapshot': the MAMIP / IAMTrail snapshot of the sealed data sets (the corpus U0 measured:
    1,729 policies, 10,145 statements), read in memory; 'head': the checkout of the IAMTrail
    clone in 01_external_data (one day of AWS changes newer)."""
    docs, bad = {}, []
    if source == 'snapshot':
        import zipfile
        with zipfile.ZipFile(SNAPSHOT_ZIP) as z:
            items = [(i.filename.rsplit('/', 1)[1], z.read(i)) for i in z.infolist()
                     if i.filename.startswith('IAMTrail-main/policies/') and not i.is_dir()]
    else:
        items = [(p.name, p.read_bytes()) for p in sorted(POLICY_DIR.iterdir()) if p.is_file()]
    for name, raw in sorted(items):
        try:
            docs[name] = _parse_policy(raw)
        except (ValueError, AttributeError):
            bad.append(name)
    return docs, bad


def corpus_stats(docs):
    """The counters of the U0 probe p2 (same definitions), recomputed on the checkout."""
    st, wild, ops, bases, quants = Counter(), Counter(), Counter(), Counter(), Counter()
    per = []
    for doc in docs.values():
        ss = stmts(doc)
        per.append(len(ss))
        st['policies'] += 1
        for s in ss:
            st['statements'] += 1
            st['statements_' + str(s.get('Effect'))] += 1
            for f in ('NotAction', 'NotResource', 'NotPrincipal', 'Principal'):
                st['with_' + f] += f in s
            for a in _list(s.get('Action', s.get('NotAction'))):
                st['actions'] += 1
                wild['*' if a == '*' else 'service:*' if a.endswith(':*') else
                     'prefix*' if ('*' in a and a.rstrip('*') + '*' == a) else
                     'infix*' if ('*' in a or '?' in a) else 'exact'] += 1
            rs = _list(s.get('Resource', s.get('NotResource')))
            st['resources'] += len(rs)
            st['resource_star'] += sum(r == '*' for r in rs)
            st['resources_with_variable'] += sum('${' in r for r in rs)
            if s.get('Condition'):
                st['statements_with_condition'] += 1
                for op, kv in s['Condition'].items():
                    quant, base, ifx = split_op(op)
                    ops[op] += 1
                    bases[base] += 1
                    st['ops_IfExists'] += ifx
                    if quant:
                        quants[quant] += 1
    return {'counts': dict(st), 'action_patterns': dict(wild), 'condition_operators': dict(ops.most_common()),
            'condition_operator_bases': dict(bases.most_common()), 'set_operator_prefixes': dict(quants),
            'statements_per_policy': K.quantiles(per)}


def load_registry():
    """{service: [action names]} from IAMTrail's action registry (real AWS action names)."""
    reg = defaultdict(list)
    for v in K.load(K.EXT / 'IAMTrail' / 'data' / 'action-registry.json')['entries'].values():
        a = v.get('first_action') or ''
        if ':' in a:
            reg[a.split(':', 1)[0].lower()].append(a)
    return {s: sorted(v) for s, v in sorted(reg.items())}


# ------------------------------------------------------------------ workload W4
OTHER = ['other-value', 'true', 'false', '0', 'us-east-1', 'arn:aws:iam::123456789012:role/other', '10.0.0.1']
FILL = ['x1', 'prod', '123456789012', 'team-a/data', 'us-east-1', '']
GENERIC = ['arn:aws:s3:::other-bucket/key', 'arn:aws:ec2:us-east-1:123456789012:instance/i-0abc', '*',
           'arn:aws:iam::123456789012:role/app', 'arn:aws:logs:us-east-1:123456789012:log-group:/aws/lambda/f']


class W4:
    """Requests for one identity: an action and a resource drawn from a statement of its own
    policies (probability p_cov) or from the registry of real action names, and a context
    over the condition keys those policies mention -- present or absent, matching or not,
    single or multi-valued -- so that every operator family and the absent-key cases occur."""

    def __init__(self, registry, seed=K.SEED):
        self.reg, self.rng = registry, random.Random(seed)
        self.all_actions = [a for v in registry.values() for a in v]
        self._cand = {}

    def _fill(self, pattern, venv, fills):
        rng, out = self.rng, ''
        for p in K.var_parts(pattern):
            if p[0] == 'V':
                out += venv.get(p[1], 'unset')
            elif p[2]:
                out += ''.join(rng.choice(fills) if ch == '*' else 'q' if ch == '?' else ch for ch in p[1])
            else:
                out += p[1]
        return out

    def action(self, pattern):
        if '*' not in pattern and '?' not in pattern:
            return pattern.upper() if self.rng.random() < 0.05 else pattern
        c = self._cand.get(pattern)
        if c is None:
            svc = service_of(pattern).rstrip(':')
            rx = K.glob_regex(pattern.lower(), K.Ctx({}), True)
            pool = self.reg.get(svc, []) if svc else self.all_actions
            c = self._cand[pattern] = [a for a in pool if rx.fullmatch(a)]
        return self.rng.choice(c) if c else self._fill(pattern, {}, ['Xy'])

    def request(self, sts, keyinfo, varkeys, p_cov=0.75, principal=None):
        rng = self.rng
        st = rng.choice(sts) if (sts and rng.random() < p_cov) else None
        mine = {k.lower() for kv in ((st or {}).get('Condition') or {}).values() for k in kv}
        ctx, venv = {}, {}
        for vk in varkeys:
            if rng.random() < 0.85:
                venv[vk] = ctx[vk] = 'u-' + vk.rsplit(':', 1)[-1].rsplit('/', 1)[-1]
        for key, infos in keyinfo.items():
            if key in ctx or rng.random() < (0.25 if key in mine else 0.5):
                continue
            quant, vals = rng.choice(infos)
            m = rng.choice([1, 1, 2, 3]) if quant else 1
            vs = []
            for _ in range(m):
                if vals and rng.random() < (0.75 if key in mine else 0.5):
                    vs.append(self._fill(rng.choice(vals), venv, ['x', 'prod', '']))
                else:
                    vs.append(rng.choice(OTHER))
            ctx[key] = vs
        if st is not None and 'Action' in st:
            act = self.action(rng.choice(_list(st['Action'])))
        else:
            act = rng.choice(self.all_actions)
        if st is not None and 'Resource' in st and rng.random() < 0.8:
            res = self._fill(rng.choice(_list(st['Resource'])), venv, FILL)
        else:
            res = rng.choice(GENERIC)
        req = {'action': act, 'resource': res, 'context': ctx}
        if principal:
            req['principal'] = principal
        return req

    def requests(self, docs, n, p_cov=0.75, principal=None):
        sts = [s for doc in docs for s in stmts(doc)]
        keyinfo, varkeys = defaultdict(list), set()
        for s in sts:
            for r in _list(s.get('Resource', s.get('NotResource'))):
                varkeys.update(K.var_keys(r))
            for op, kv in (s.get('Condition') or {}).items():
                for key, vals in kv.items():
                    vals = _list(vals)
                    keyinfo[key.lower()].append((split_op(op)[0], vals))
                    for v in vals:
                        varkeys.update(K.var_keys(v))
        return [self.request(sts, keyinfo, sorted(varkeys), p_cov, principal) for _ in range(n)]


def deny_kind(e, run):
    """How a Deny certificate was obtained: 'explicit' when the cut holds an opened Deny rule
    of value D (a one-statement witness), 'default' otherwise (every Allow branch is refuted)."""
    cut = run.cut
    for pid in cut.opened:
        pg = e.pages[pid]
        if pg.kind == 'r' and pg.effect == D and cut.info(pid)[2] == {D}:
            return 'explicit'
    return 'default'
