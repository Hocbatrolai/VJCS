import sys; sys.dont_write_bytecode = True
r"""Cedar -> U1 tree  DUP[ DO[ policy ... ] ]  (forbid overrides permit, default deny).

  permit / forbid        rule Permit / Deny
  scope                  target: memberships in closure bags of the request
                           principal == E      E in ["cid", principal]      (the identifier)
                           principal in E      E in ["anc", principal]      (E, or an ancestor)
                           principal is T      T in ["ctype", principal]
                           action in [A, B]    {A, B} meets ["anc", action]
                         (`in` is the order "is a descendant of"; its down-set is the
                         ancestor closure, the same construction as the prefix closure of IAM)
  when e / unless e      rule condition: T(e) / F(e), two-valued formulas with
                           T(a && b) = T(a) and T(b)        F(a && b) = F(a) or (T(a) and F(b))
                           T(a || b) = T(a) or (F(a) and T(b))   F(a || b) = F(a) and F(b)
                           T(!a) = F(a), F(!a) = T(a)
                           T(if c then a else b) = (T(c) and T(a)) or (F(c) and T(b)), F alike
                         so that a sub-expression that errors makes the policy neither
                         satisfied nor refuted -- Cedar skips it, the rule is NotApplicable.
  leaves                 any other sub-expression is one derived key ["cl", text] with the bag
                         {'T'} / {'F'} / {'E'} (error or not a Boolean).  A leaf is evaluated by
                         the expression evaluator of u2_cedar_oracle: the Boolean structure,
                         error propagation, scopes and the combination of policies are
                         independent of the reference interpreter, leaf evaluation is shared.
"""
import random
from pathlib import Path

import u2_common as K
import u2_cedar_oracle as CO
from u2_common import P, D, TRUE, FALSE

FREE = ('id:principal', 'id:action', 'id:resource', 'context')
ROOT = K.EXT / 'cedar-examples'
CASES = {   # name: (folder, policies, entities, schema, links)
    'document_cloud': ('cedar-example-use-cases/document_cloud', 'policies.cedar', 'entities.json', 'policies.cedarschema', None),
    'github_example': ('cedar-example-use-cases/github_example', 'policies.cedar', 'entities.json', 'policies.cedarschema', None),
    'hotel_chains_static': ('cedar-example-use-cases/hotel_chains/static', 'policies.cedar', 'entities.json', 'policies.cedarschema', None),
    'hotel_chains_templated': ('cedar-example-use-cases/hotel_chains/templated', 'policies.cedar', 'entities.json', 'policies.cedarschema', 'linked'),
    'sales_orgs_static': ('cedar-example-use-cases/sales_orgs/static', 'policies.cedar', 'entities.json', 'policies.cedarschema', None),
    'sales_orgs_templated': ('cedar-example-use-cases/sales_orgs/templated', 'policies.cedar', 'entities.json', 'policies.cedarschema', 'linked'),
    'streaming_service': ('cedar-example-use-cases/streaming_service', 'policies.cedar', 'entities.json', 'policies.cedarschema', None),
    'tags_n_roles': ('cedar-example-use-cases/tags_n_roles', 'policies.cedar', 'entities.json', 'policies.cedarschema', None),
    'tax_preparer': ('cedar-example-use-cases/tax_preparer', 'policies.cedar', 'entities.json', 'policies.cedarschema', 'linked'),
    'gitapp': ('cedar-policy-language-in-action/GitApp', 'gitapp.cedar', 'gitapp.cedarentities.json', 'gitapp.cedarschema', None),
    'photoapp': ('cedar-policy-language-in-action/PhotoApp', 'photoapp.cedar', 'photoapp.cedarentities.json', 'photoapp.cedarschema', None),
}


class CedarCtx:
    """Raw request context of the Cedar front-end: the request and the entity store."""
    __slots__ = ('store', 'req')

    def __init__(self, store, req):
        self.store, self.req = store, req


_LEAF = {}


def _leaf(text):
    e = _LEAF.get(text)
    if e is None:
        e = _LEAF[text] = CO.parse_expr(text)
    return e


def _f_cl(spec, ctx):
    try:
        v = CO.evaluate(_leaf(spec[1]), ctx.req, ctx.store)
    except CO.CedarError:
        return ['E']
    return ['T' if v is True else 'F' if v is False else 'E']


def _f_anc(spec, ctx):
    u = getattr(ctx.req, spec[1])
    return sorted(CO.ent_str(x) for x in {u} | ctx.store.ancestors(u))


K.FUNCS.update(cid=lambda spec, ctx: [CO.ent_str(getattr(ctx.req, spec[1]))],
               ctype=lambda spec, ctx: [getattr(ctx.req, spec[1]).type], anc=_f_anc, cl=_f_cl)


def _path(e):
    if e[0] == 'var':
        return e[1]
    if e[0] == 'attr':
        p = _path(e[1])
        return p + '.' + e[2] if p else None
    return None


def children(e):
    k = e[0]
    if k in ('and', 'or'):
        return (e[1], e[2])
    if k in ('not', 'neg', 'has', 'like', 'attr'):
        return (e[1],)
    if k == 'if':
        return e[1:4]
    if k == 'bin':
        return (e[2], e[3])
    if k == 'is':
        return (e[1],) if e[3] is None else (e[1], e[3])
    if k == 'call':
        return (e[1],) + tuple(e[3])
    if k == 'ext':
        return tuple(e[2])
    if k == 'set':
        return tuple(e[1])
    if k == 'rec':
        return tuple(x for _, x in e[1])
    return ()


def leaf_bases(e, out):
    """Entity records an expression reads: 'principal', 'resource', 'resource.owner' (the
    entity an attribute points to) ...; identifiers and the context come with the request."""
    k = e[0]
    if k == 'var':
        out.add('context' if e[1] == 'context' else 'id:' + e[1])
    reads = e[2] if (k == 'bin' and e[1] == 'in') else e[1] if (
        k in ('attr', 'has') or (k == 'is' and e[3] is not None) or (k == 'call' and e[2] in ('hasTag', 'getTag'))) else None
    if reads is not None:
        p = _path(reads)
        if p:
            out.add('context' if p.split('.')[0] == 'context' else p)
    for x in children(e):
        leaf_bases(x, out)
    return out


K.BASES['cid'] = K.BASES['ctype'] = lambda spec: ('id:' + spec[1],)
K.BASES['anc'] = lambda spec: ('id:action',) if spec[1] == 'action' else (spec[1],)
K.BASES['cl'] = lambda spec: tuple(sorted(leaf_bases(_leaf(spec[1]), set())))


# ------------------------------------------------------------------ compiler
def scope_formula(tb, var, sc):
    if sc[0] == 'any':
        return TRUE
    if sc[0] == 'eq':
        return tb.member(K.dkey('cid', var), [CO.ent_str(sc[1])])
    if sc[0] == 'in':
        return tb.member(K.dkey('anc', var), [CO.ent_str(x) for x in sc[1]])
    parts = [tb.member(K.dkey('ctype', var), [sc[1]])]
    if sc[2] is not None:
        parts.append(tb.member(K.dkey('anc', var), [CO.ent_str(sc[2])]))
    return K.AND(parts)


def tf(tb, e):
    """(T(e), F(e)): formulas that hold iff e evaluates to true / to false (never both)."""
    k = e[0]
    if k == 'lit' and isinstance(e[1], bool):
        return (TRUE, FALSE) if e[1] else (FALSE, TRUE)
    if k in ('and', 'or'):
        ta, fa = tf(tb, e[1])
        t2, f2 = tf(tb, e[2])
        if k == 'and':
            return K.AND([ta, t2]), K.OR([fa, K.AND([ta, f2])])
        return K.OR([ta, K.AND([fa, t2])]), K.AND([fa, f2])
    if k == 'not':
        t, f = tf(tb, e[1])
        return f, t
    if k == 'if':
        tc, fc = tf(tb, e[1])
        ta, fa = tf(tb, e[2])
        t2, f2 = tf(tb, e[3])
        return K.OR([K.AND([tc, ta]), K.AND([fc, t2])]), K.OR([K.AND([tc, fa]), K.AND([fc, f2])])
    key = K.dkey('cl', CO.unparse(e))
    return tb.eq(key, 'T'), tb.eq(key, 'F')


def policy_rule(tb, nid, p):
    target = K.AND([scope_formula(tb, v, getattr(p, v)) for v in ('principal', 'action', 'resource')])
    cond = K.AND([tf(tb, e)[0 if kind == 'when' else 1] for kind, e in p.conds])
    return tb.rule(nid, P if p.effect == 'permit' else D, target, cond, xml_id=p.pid)


def policy_tree(name, policies):
    tb = K.TB(name)
    rules = [policy_rule(tb, f'n0.0.{i}', p) for i, p in enumerate(policies)]
    tb.policy('n0', 'DUP', [tb.policy('n0.0', 'DO', rules, kind='Policy')])
    return tb.tree('n0')


def engine(tree, k=16, mode='ii', **kw):
    xi = [key for key in tree.keys if K.spec_of(key)[0] != 'cl' and K.bases(K.spec_of(key))[0] in FREE]
    return K.Engine2(tree, xi, k, mode, free=FREE, **kw)


# ------------------------------------------------------------------ the shipped use cases
class Case:
    def __init__(self, name):
        folder, pol, ent, schema, links = CASES[name]
        self.name, self.dir = name, ROOT / folder
        self.schema_text = (self.dir / schema).read_text(encoding='utf-8') if schema else ''
        self.links = K.load(self.dir / links) if links else []
        self.source = (self.dir / pol).read_text(encoding='utf-8')
        self.policies = CO.parse_policies(self.source, self.links)
        self.store = CO.Store(K.load(self.dir / ent), self.schema_text)
        self.samples = []                       # (file, expected decision, Request)
        for exp in ('ALLOW', 'DENY'):
            for f in sorted((self.dir / exp).glob('*.json')):
                self.samples.append((f.name, 'Allow' if exp == 'ALLOW' else 'Deny',
                                     CO.Request.from_json(K.load(f), self.store.ext_attrs)))

    def grid(self, n, seed=K.SEED):
        """Requests over the entities of the case: every principal, action and resource of the
        types the shipped requests use, with the shipped contexts and the empty context."""
        rng = random.Random(seed)
        ptypes = {r.principal.type for _, _, r in self.samples}
        rtypes = {r.resource.type for _, _, r in self.samples}
        ents = sorted(self.store.attrs, key=CO.ent_str)
        prins = [u for u in ents if u.type in ptypes] or [r.principal for _, _, r in self.samples]
        ress = [u for u in ents if u.type in rtypes] or [r.resource for _, _, r in self.samples]
        acts = {r.action for _, _, r in self.samples}
        atype = next(iter(acts)).type
        for p in self.policies:
            if p.action[0] in ('eq', 'in'):
                acts.update([p.action[1]] if p.action[0] == 'eq' else p.action[1])
        acts = sorted({a for a in acts | {u for u in ents if u.type == atype}}, key=CO.ent_str)
        acts.append(CO.Ent(atype, 'u2-action-outside-every-policy'))      # an action no policy names
        ctxs, seen = [{}], {CO.ckey({})}
        for _, _, r in self.samples:
            if CO.ckey(r.context) not in seen:
                seen.add(CO.ckey(r.context))
                ctxs.append(r.context)
        total = len(prins) * len(acts) * len(ress) * len(ctxs)
        if total <= n:
            return [CO.Request(p, a, r, c) for p in prins for a in acts for r in ress for c in ctxs]
        return [CO.Request(rng.choice(prins), rng.choice(acts), rng.choice(ress), rng.choice(ctxs)) for _ in range(n)]
