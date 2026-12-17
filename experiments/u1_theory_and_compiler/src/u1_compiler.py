import sys; sys.dont_write_bytecode = True
r"""U1 compiler: XACML 3.0 / 2.0 policy files -> authenticated k-ary page index.

Adds to the Milestone 1 compiler (imported READ-ONLY from the sealed kit; no sealed file is
written, the K-Market wrapper goes to ../work):

  * deny-unless-permit and permit-unless-deny, which closes the ten algorithm families;
  * the `ordered` flag of every Policy / PolicySet (ordered-* identifiers, first-applicable,
    only-one-applicable), needed once obligations are collected;
  * ObligationExpressions and AdviceExpressions on rules, policies and policy sets, with
    constant, designator / selector and T-one-and-only assignment expressions;
  * the FACPL bag-lift profile (facpl=True): T-equal(bag, value) and T-subset(values, bag)
    as membership tests, enough for the five FACPL e-health policy sets;
  * the index: fan-out k (k = 2 is the paper's layout), headers split into own and lifted
    constraints (Lemma 5) under three modes
        'naive'  Milestone 1 rule, a violated lifted constraint forces the unit (unsound
                 for DUP / PUD; kept to reproduce U0 and the trap),
        'i'      conservative fix: no lifted constraint on a vertex that is not NA-strict,
        'ii'     lifted constraints everywhere, each with its lifted mask (default);
    and two hasOb bits per header.

It also holds the reference semantics on the tree (node_values, ref_obligations), written
independently of the page-level evaluator of u1_algebra, and the request workloads.
"""
import hashlib
import math
import random
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
U1 = HERE.parent
PROJECT = U1.parent
SEALED = PROJECT.parent / 'Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027'
KIT = SEALED / 'CLAUDE_PRO_KIT' / '22_VJCS_Q1_UPGRADE'
M1 = KIT / '04_milestone1_theory_and_python'
DATA = KIT / '02_datasets'
WORK = U1 / 'work'
assert SEALED not in WORK.parents and SEALED != WORK
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
sys.path.append(str(M1))

import xacml_hierarchical_compiler as XC  # noqa: E402  (sealed, read-only)
import compositional_evaluator as CE  # noqa: E402  (sealed, read-only)
import workload_models as WM  # noqa: E402  (sealed, read-only)
import u1_algebra as A  # noqa: E402
from u1_algebra import NA, P, D, T, F, U, ALGS  # noqa: E402

RuleNode, CompileError, Request = XC.RuleNode, XC.CompileError, CE.Request
SEED, N_MAIN, MAIN_P = 20261211, 1000, 0.10

# ------------------------------------------------------------------ algorithms
_URN3 = 'urn:oasis:names:tc:xacml:3.0:{}-combining-algorithm:{}'
ALG_URNS = dict(XC.ALGORITHMS)          # a copy: the sealed module's table is left as it is
for _lvl in ('rule', 'policy'):
    ALG_URNS[_URN3.format(_lvl, 'deny-unless-permit')] = 'DUP'
    ALG_URNS[_URN3.format(_lvl, 'permit-unless-deny')] = 'PUD'


def is_ordered(alg, urn):
    """Does the standard fix the evaluation order of the children?"""
    return alg in ('FA', 'OOA') or 'ordered-' in urn


@dataclass(frozen=True)
class ObExpr:
    """One ObligationExpression ('O') or AdviceExpression ('A').  assigns holds
    (AttributeId, ('c', text) | ('d', AttrKey, MustBePresent) | ('1', AttrKey, MustBePresent)):
    a constant, a bag-valued designator or selector, or T-one-and-only of one."""
    kind: str
    oid: str
    effect: str
    assigns: tuple

    def keys(self):
        return [x[1] for _, x in self.assigns if x[0] != 'c']

    def total(self):
        """Can no assignment expression evaluate to Indeterminate?"""
        return all(x[0] == 'c' or (x[0] == 'd' and not x[2]) for _, x in self.assigns)


class U1Builder(XC._Builder):
    def __init__(self, name, facpl=False):
        super().__init__(name)
        self.facpl = facpl
        self.ob_keys = set()

    def obligations(self, e):
        out = []
        for blk in self.kids(e, 'ObligationExpressions', 'AdviceExpressions'):
            for x in self.kids(blk):
                kind = 'O' if self.local(x) == 'ObligationExpression' else 'A'
                oid = x.attrib['ObligationId' if kind == 'O' else 'AdviceId']
                eff = {'Permit': P, 'Deny': D}[x.attrib['FulfillOn' if kind == 'O' else 'AppliesTo']]
                assigns = []
                for a in self.kids(x, 'AttributeAssignmentExpression'):
                    ch = self.kids(a)
                    if len(ch) != 1:
                        raise CompileError('an assignment expression holds one expression')
                    c = ch[0]
                    if self.local(c) == 'AttributeValue':
                        val = ('c', ' '.join((c.text or '').split()))
                    elif self.is_designator(c):
                        val = ('d',) + self.designator(c, '3.0')
                    else:
                        one = self.one_and_only_arg(c)
                        if not one:
                            raise CompileError('unsupported assignment expression')
                        val = ('1',) + one
                    if val[0] != 'c':
                        self.ob_keys.add(val[1])
                    assigns.append((a.attrib['AttributeId'], val))
                out.append(ObExpr(kind, oid, eff, tuple(assigns)))
        return tuple(out)

    def rule(self, e, nid, version):
        super().rule(e, nid, version)
        self.nodes[nid].obs = self.obligations(e)
        return nid

    def policy(self, e, nid, version):
        loc = self.local(e)
        if loc in ('PolicySetIdReference', 'PolicyIdReference'):
            raise CompileError('policy references are not supported')
        urn = e.attrib['PolicyCombiningAlgId' if loc == 'PolicySet' else 'RuleCombiningAlgId']
        if urn not in ALG_URNS:
            raise CompileError(f'unsupported combining algorithm {urn}')
        alg = ALG_URNS[urn]
        if alg == 'OOA' and loc != 'PolicySet':
            raise CompileError('only-one-applicable combines policies only')
        t = self.kids(e, 'Target')
        ignored = bool(self.kids(e, 'Condition'))
        if ignored:
            self.diagnostics.append(f'{nid}: non-standard <Condition> under <{loc}> ignored')
        if self.kids(e, 'VariableDefinition', 'CombinerParameters', 'RuleCombinerParameters',
                     'PolicyCombinerParameters', 'PolicySetCombinerParameters'):
            raise CompileError('variable definitions and combiner parameters are not supported')
        tags = ('Rule',) if loc == 'Policy' else ('Policy', 'PolicySet', 'PolicySetIdReference', 'PolicyIdReference')
        children = []
        for i, c in enumerate(self.kids(e, *tags)):
            cid = f'{nid}.{i}'
            children.append(self.rule(c, cid, version) if self.local(c) == 'Rule' else self.policy(c, cid, version))
        xml_id = e.attrib.get('PolicySetId' if loc == 'PolicySet' else 'PolicyId', nid)
        node = XC.PolicyNode(nid, xml_id, loc, alg, urn, self.target(t[0] if t else None, version),
                             children, version, ignored)
        node.ordered = is_ordered(alg, urn)
        node.obs = self.obligations(e)
        self.nodes[nid] = node
        return nid

    def _is_in(self, val, des, version):
        v, _ = self.value(val)
        key, mbp = self.designator(des, version)
        self.add_const(key, v)
        return self.atom('is_in', '', (v,), (key,), (mbp,), True, f'{v!s} in {key.label()}')

    def primitive(self, fn, args, version):
        if self.facpl and len(args) == 2:
            des = [a for a in args if self.is_designator(a)]
            val = [a for a in args if self.local(a) == 'AttributeValue']
            if fn in XC.EQUALITY and len(des) == 1 and len(val) == 1:
                return self._is_in(val[0], des[0], version)        # T-equal(bag, value): value in bag
            if fn.endswith('-subset') and self.is_designator(args[1]):
                src = args[0]                                      # T-subset(values, bag): all in bag
                vals = [src] if self.local(src) == 'AttributeValue' else self.kids(src, 'AttributeValue')
                return XC.f_and('k3', [self._is_in(v, args[1], version) for v in vals])
        return super().primitive(fn, args, version)


def compile_files(paths, name=None, combine_urn=None, facpl=False):
    """Compile one policy file, or several under a wrapper PolicySet (combine_urn)."""
    paths = [Path(p) for p in paths]
    b = U1Builder(name or paths[0].stem, facpl)
    roots = []
    for p in paths:
        root = XC.load_xml(p)
        ns, loc = XC._split(root.tag)
        version = '3.0' if ns == XC.NS3 else '2.0' if ns == XC.NS2 else None
        if version is None or loc not in ('Policy', 'PolicySet'):
            raise CompileError(f'{p}: not an XACML Policy or PolicySet')
        roots.append((root, version))
    if len(roots) == 1 and combine_urn is None:
        rid = b.policy(roots[0][0], 'n0', roots[0][1])
    else:
        children = [b.policy(r, f'n0.{i}', v) for i, (r, v) in enumerate(roots)]
        node = XC.PolicyNode('n0', 'wrapper', 'PolicySet', ALG_URNS[combine_urn], combine_urn, XC.TRUE,
                             children, '3.0')
        node.ordered, node.obs = is_ordered(node.alg, combine_urn), ()
        b.nodes['n0'] = node
        rid = 'n0'
    keys = sorted({k for a in b.atoms for k in a.keys})
    thresholds, horn = XC._threshold_chains(b.atoms)
    tree = XC.PolicyTree(b.name, [str(p) for p in paths], rid, b.nodes, b.atoms, keys,
                         {k: sorted(v, key=lambda x: (str(type(x)), str(x))) for k, v in b.key_consts.items()},
                         thresholds, horn, {}, b.diagnostics)
    tree.sha256 = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    tree.stats = XC.tree_stats(tree)
    tree.ob_keys = sorted(b.ob_keys - set(keys))      # keys that only obligation expressions mention
    tree.obligation_total = all(o.total() for n in b.nodes.values() for o in n.obs)
    return tree


def compile_xml(text, name, work=None, facpl=False):
    """Compile a policy given as XML text (synthetic cases and reduction gadgets)."""
    work = Path(work or WORK)
    work.mkdir(parents=True, exist_ok=True)
    path = work / f'{name}.xml'
    path.write_text(text, encoding='utf-8')
    return compile_files([path], name=name, facpl=facpl), path


# ------------------------------------------------------------------ catalogue and workloads
SETS11 = ['kmarket-hier', 'fedora-rule3', 'conference3', 'conference3-fa-wdeny', 'pluto3', 'hl7',
          'itrust3', 'itrust3-5', 'itrust3-10', 'continue-a', 'gpms']
EXTRA = {   # name: (file, FACPL profile, request attributes xi as (category suffix, id suffix))
    'conference3-dup': ('xacml_policies_xpa/conference3-dup.xml', False, [('action', 'action-id')]),
    'conference3-pud': ('xacml_policies_xpa/conference3-pud.xml', False, [('action', 'action-id')]),
    'itrust3-20': ('xacml_policies_xpa/itrust3-20.xml', False, [('access-subject', 'subject-id'), ('action', 'action-id')]),
    'epsos': ('xacml_policies_facpl/epSOS_policySet.xml', True, [('subject', 'role'), ('action', 'action-id')]),
    'alice-consent': ('xacml_policies_facpl/AliceConsent.xml', True, [('subject', 'role'), ('action', 'id')]),
    'alice-eprescription': ('xacml_policies_facpl/AliceEPrescription.xml', True, [('subject', 'role'), ('action', 'id')]),
    'alice-edispensation': ('xacml_policies_facpl/AliceEDispensation.xml', True, [('subject', 'role'), ('action', 'id')]),
    'patient-consent': ('xacml_policies_facpl/patientConsent.xml', True, [('subject', 'role'), ('action', 'id')]),
}
FACPL5 = ['epsos', 'alice-consent', 'alice-eprescription', 'alice-edispensation', 'patient-consent']


def load_set(name):
    """(tree, policy file, xi keys) of a catalogue set."""
    WORK.mkdir(parents=True, exist_ok=True)
    if name in EXTRA:
        rel, facpl, rules = EXTRA[name]
        path = DATA / rel
        tree = compile_files([path], name=name, facpl=facpl)
    else:
        spec = XC.POLICY_SETS[name]
        files = [DATA / f for f in spec['files']]
        if 'wrapper' in spec:
            path = WORK / f'{name}.xml'
            XC.kmarket_wrapper_xml(files, path, spec['wrapper'])
            tree = compile_files([path], name=name)
        else:
            path = files[0]
            tree = compile_files(files, name=name)
        rules = WM.XI_RULES[name]
    xi = set()
    for k in tree.keys:
        cat = k.category.rsplit(':', 1)[-1].rsplit('/', 1)[-1]
        for c, aid in rules:
            if cat == c and not k.selector and (k.attr_id == aid or k.attr_id.endswith(('/' + aid, ':' + aid, '.' + aid))):
                xi.add(k)
    if len(xi) < len(rules):
        raise ValueError(f'{name}: request attributes not found ({len(xi)} of {len(rules)})')
    return tree, path, frozenset(xi)


def _steps(k):
    p = k.attr_id
    return tuple(p[2:-7].split('/')) if (k.selector and p.startswith('//') and p.endswith('/text()')) else None


def selector_overlaps(tree):
    """{A: [B, ...]}: selector keys A whose XPath //x/text() also selects the nodes of a longer
    path B = //.../x/text() of the same category.  In the bag model bag(A) then contains bag(B)."""
    sel = [k for k in list(tree.keys) + list(getattr(tree, 'ob_keys', ())) if _steps(k)]
    out = {}
    for a in sel:
        sa = _steps(a)
        bs = [b for b in sel if b != a and b.category == a.category and b.dtype == a.dtype
              and len(_steps(b)) > len(sa) and _steps(b)[-len(sa):] == sa]
        if bs:
            out[a] = bs
    return out


def requests(tree, xi, n, seed=SEED, p_miss=MAIN_P, extra=True):
    """The Milestone 1 main workload (same random stream as M1 and U0).  Keys that only
    obligation expressions mention are filled from a separate stream, so the first n requests
    restricted to tree.keys are exactly those of U0.  Overlapping selector paths are made
    consistent: the bag of the shorter path includes the bags of the longer ones."""
    reqs = WM.make_requests(tree, max(n, N_MAIN), p_miss, p_miss / 2, 'zipf', seed, xi)[:n]
    if extra and tree.ob_keys:
        rng = random.Random(seed * 31 + 7)
        over = selector_overlaps(tree)
        assert not any(a in tree.keys for a in over), 'overlapping selector paths among policy keys'
        for r in reqs:
            for k in tree.ob_keys:
                if rng.random() >= p_miss:
                    r.bags[k] = (f'v{rng.randrange(3)}:{k.label()}'[:60],)
            for a, bs in over.items():
                more = tuple(v for b in bs for v in r.bags.get(b, ()))
                if more:
                    r.bags[a] = r.bags.get(a, ()) + more
    return reqs


def wire_request(tree, req):
    """The request as it is written to XML: values that a shorter selector path inherits from
    a longer one are not written twice."""
    over = selector_overlaps(tree)
    if not over:
        return req
    bags = dict(req.bags)
    for a, bs in over.items():
        own = list(bags.get(a, ()))
        for b in bs:
            for v in req.bags.get(b, ()):
                if v in own:
                    own.remove(v)
        if own:
            bags[a] = tuple(own)
        else:
            bags.pop(a, None)
    return Request(bags)


# ------------------------------------------------------------------ reference semantics (tree level)
def assign(ob, req, d13=False):
    """Attribute assignments of one expression on a request: a sorted tuple of (id, text), or
    None when an assignment expression is Indeterminate.  d13=True is the Balana 1.2.29
    behaviour: the failing assignment is dropped and the expression is still returned."""
    out = []
    for aid, x in ob.assigns:
        if x[0] == 'c':
            out.append((aid, x[1]))
            continue
        b = req.bag(x[1])
        if (x[0] == 'd' and x[2] and not b) or (x[0] == '1' and len(b) != 1):
            if d13:
                continue
            return None
        out.extend((aid, A.text(v)) for v in b)
    return tuple(sorted(out))


def node_values(tree, sem, req, f5=True, az=False):
    """({nid: value}, {nid: target value}) under the standard, every child evaluated.  f5 is
    the Obligation-Indeterminate rule of Section 7.18: a vertex of value P or D whose own
    matching expression has an Indeterminate assignment takes the value I{P} or I{D}.
    az=True adds the type rule observed on AuthzForce 21.0.1 (AZ-TYPE): an Indeterminate{P}
    or Indeterminate{D} returned by the combining algorithm of a Policy or PolicySet whose
    target matches leaves that vertex as Indeterminate{DP}; the standard (Table 6, Appendix
    C) keeps the type.  With an Indeterminate target AuthzForce follows Table 7."""
    cache, vals, tvals = {}, {}, {}

    def aval(aid):
        if aid not in cache:
            cache[aid] = sem.atom(aid, req)
        return cache[aid]

    def val(nid):
        n = tree.nodes[nid]
        tv = CE.feval(n.target, aval)
        if isinstance(n, RuleNode):
            cv = CE.feval(n.condition, aval) if (tv == T and n.condition is not None) else None
            v = A.rule_value(tv, cv, n.effect)
        else:
            alg = ALGS[n.alg]
            acc = alg.unit
            for c in n.children:
                ctv, cv_ = val(c)
                s = ('N' if ctv == F else 'E' if ctv == U else '1:' + cv_) if n.alg == 'OOA' else alg.gamma(cv_)
                acc = alg.op(acc, s)
            c0 = alg.final(acc)
            if az and tv == T and c0 in (A.IP, A.ID):
                c0 = A.IDP
            if f5 and c0 in (P, D) and any(o.effect == c0 and assign(o, req) is None for o in n.obs):
                c0 = A.PSI[c0]
            v = A.table7(tv, c0)
        if f5 and isinstance(n, RuleNode) and v in (P, D) and \
                any(o.effect == v and assign(o, req) is None for o in n.obs):
            v = A.PSI[v]
        vals[nid], tvals[nid] = v, tv
        return tv, v

    val(tree.root)
    return vals, tvals


def decide(tree, sem, req, f5=True):
    return node_values(tree, sem, req, f5)[0][tree.root]


def _state(tree, n, c, vals, tvals):
    if n.alg == 'OOA':
        return 'N' if tvals[c] == F else 'E' if tvals[c] == U else '1:' + vals[c]
    return ALGS[n.alg].gamma(vals[c])


def ref_obligations(tree, vals, tvals, req, mode='first', d13=False):
    """Obligation and advice instances of the decision d = vals[root] in (P, D).
    'first': document-order evaluation that stops at the first absorbing child (Appendix C
    pseudo-code; what Balana returns).  'all': every child of value d at an unordered vertex,
    'first' at an ordered one.  'fc' (first carrier; what AuthzForce 21.0.1 returns): as
    'first', except that a Policy combined by DO, PO, DUP or PUD whose decision is its
    overriding effect takes the first RULE of value d that has an expression for d."""
    d = vals[tree.root]
    if d not in (P, D):
        return []

    def rec(nid):
        n = tree.nodes[nid]
        out = [(o.kind, o.oid, assign(o, req, d13)) for o in n.obs if o.effect == d]
        if isinstance(n, RuleNode):
            return out
        alg = ALGS[n.alg]
        first = mode != 'all' or n.ordered
        if mode == 'fc' and n.kind == 'Policy' and n.alg in A.FC_ALGS and alg.walk_abs(alg.gamma(d)):
            for c in n.children:
                if vals[c] == d and any(o.effect == d for o in tree.nodes[c].obs):
                    return out + rec(c)
            return out
        for c in n.children:
            if vals[c] == d:
                out += rec(c)
            if first and alg.walk_abs(_state(tree, n, c, vals, tvals)):
                break
        return out

    return sorted(rec(tree.root))


def achievable_obligations(tree, vals, tvals, req, cap=64):
    """Obligation multisets reachable by SOME evaluation order the standard allows (an
    unordered algorithm may stop at any absorbing child).  A set of sorted tuples, or None
    when it grows past cap.  More than one element = a free choice of witness (threat A5)."""
    d = vals[tree.root]

    def rec(nid):
        n = tree.nodes[nid]
        base = tuple((o.kind, o.oid, assign(o, req)) for o in n.obs if o.effect == d)
        if isinstance(n, RuleNode):
            return {base}
        alg = ALGS[n.alg]
        absorbing = [c for c in n.children if alg.walk_abs(_state(tree, n, c, vals, tvals))]
        if absorbing:
            acc = set()
            for c in (absorbing[:1] if n.ordered else absorbing):
                sub = rec(c) if vals[c] == d else {()}
                if sub is None:
                    return None
                acc |= sub
            res = {tuple(sorted(base + s)) for s in acc}
        else:
            res = {base}
            for c in n.children:
                if vals[c] != d:
                    continue
                sub = rec(c)
                if sub is None:
                    return None
                res = {tuple(sorted(a + b)) for a in res for b in sub}
                if len(res) > cap:
                    return None
        return res if len(res) <= cap else None

    return rec(tree.root) if d in (P, D) else {()}


# ------------------------------------------------------------------ index and engine
class XNode:
    __slots__ = ('xid', 'kind', 'ref', 'slots', 'parent', 'members')

    def __init__(self, xid, kind, ref, parent, members):
        self.xid, self.kind, self.ref, self.parent, self.members = xid, kind, ref, parent, members
        self.slots = []


def build_index(tree, k=2):
    """Index vertices in document (pre-)order.  k = 2: the balanced binary split tree of the
    paper; k > 2: the children of a vertex are cut into k consecutive ranges per split page."""
    nodes, order = {}, []

    def make(nid, parent):
        n = tree.nodes[nid]
        rule = isinstance(n, RuleNode)
        xn = nodes[nid] = XNode(nid, 'r' if rule else 'p', nid, parent, (nid,) if rule else tuple(n.children))
        order.append(nid)
        if not rule:
            xn.slots = make_range(n, 0, len(n.children), nid)
        return nid

    def make_range(n, lo, hi, parent):
        m = hi - lo
        if m == 0:
            return []
        if k == 2:
            if m <= 2:
                return [make(n.children[i], parent) for i in range(lo, hi)]
            mid = lo + (m + 1) // 2
            return [make_split(n, lo, mid, parent), make_split(n, mid, hi, parent)]
        if m <= k:
            return [make(n.children[i], parent) for i in range(lo, hi)]
        b = [lo + (m * i) // k for i in range(k + 1)]
        return [make_split(n, b[i], b[i + 1], parent) for i in range(k)]

    def make_split(n, lo, hi, parent):
        if hi - lo == 1:
            return make(n.children[lo], parent)
        xid = f's:{n.nid}:{lo}-{hi}'
        xn = nodes[xid] = XNode(xid, 's', n.nid, parent, tuple(n.children[lo:hi]))
        order.append(xid)
        xn.slots = make_range(n, lo, hi, xid)
        return xid

    root = make(tree.root, None)
    return nodes, order, root


def key_id(k):
    return f"{k.category}|{k.attr_id}|{k.dtype}|{'S' if k.selector else 'D'}"


class Engine:
    """Pages, hashes and headers of one policy tree under one index configuration."""

    def __init__(self, tree, xi=(), k=2, mode='ii', ob=True, epoch=b'u1-epoch-0'):
        if mode not in ('naive', 'i', 'ii'):
            raise ValueError(mode)
        self.tree, self.k, self.mode, self.epoch = tree, k, mode, epoch
        self.ob = ob          # False: pages without obligation expressions (the Milestone 1 model)
        self.keys = sorted(set(tree.keys) | (set(getattr(tree, 'ob_keys', ())) if ob else set()))
        self.kidx = {key: i for i, key in enumerate(self.keys)}
        self.kid = [key_id(key) for key in self.keys]
        self.xi = frozenset(xi)
        self.xi_idx = sorted(self.kidx[key] for key in self.xi)
        self.nodes, self.order, self.rootx = build_index(tree, k)
        self._own, self._lift = {}, {}
        self.atoms, self.pages, self.raw, self.pid, self.xid = {}, {}, {}, {}, {}
        self.parent, self.users, self.sinfo, self.bits = {}, {}, {}, {}
        self._cut0 = A.Cut(self.pages, None)
        for xid in reversed(self.order):
            self._page(xid)
        self.root_hdr = self._header(self.rootx, None)
        self.root = A.Slot(self.root_hdr)
        for pid, pg in self.pages.items():
            for s in pg.slots:
                self.parent[s.child] = pid
            for key in pg.keys:
                self.users.setdefault(key, []).append(pid)
        kinds = [n.kind for n in self.nodes.values()]
        self.totals = {'leaves': kinds.count('r'), 'nodes': len(kinds) - kinds.count('r'),
                       'support': len(self.keys)}
        self.totals['pages'] = len(kinds) + len(self.keys)
        self.free = [i for i in range(len(self.keys)) if i not in set(self.xi_idx)]
        self.max_page = max(pg.size for pg in self.pages.values())
        self.depth = {}
        for xid in self.order:
            par = self.nodes[xid].parent
            self.depth[self.pid[xid]] = 0 if par is None else self.depth[self.pid[par]] + 1

    # -------------------------------------------------- constraints (Lemma 5)
    def own(self, nid):
        r = self._own.get(nid)
        if r is None:
            r = self._own[nid] = XC.target_constraints(self.tree.nodes[nid].target, self.tree.atoms)
        return r

    def liftc(self, nid):
        """Merged child constraints: a violation makes every child contribute the unit."""
        r = self._lift.get(nid)
        if r is None:
            n = self.tree.nodes[nid]
            r = () if (isinstance(n, RuleNode) or not n.children) else \
                XC._merge_children([self.cc(n.alg, c) for c in n.children])
            self._lift[nid] = r
        return r

    def cc(self, palg, cid):
        """Constraints whose violation forces child cid to contribute the unit of palg."""
        o = self.own(cid)
        c = self.tree.nodes[cid]
        if palg == 'OOA' or isinstance(c, RuleNode):
            return o
        if A.NA_STRICT[c.alg] or self.mode == 'naive':
            return o + tuple(x for x in self.liftc(cid) if x not in o)
        return o

    def _cons_json(self, cons):
        return [[self.kidx[key], sorted((A.enc(v) for v in vals), key=str)] for key, vals in cons]

    def _header(self, xid, palg):
        xn = self.nodes[xid]
        unit = NA if palg is None else ALGS[palg].unit
        h = {'h': self.pid[xid], 'k': xn.kind, 'm': sorted(A.contribution(self.sinfo[xid], palg, xn.kind)),
             'ob': list(self.bits[xid])}
        if xn.kind == 's':
            own = XC._merge_children([self.cc(palg, c) for c in xn.members])
            lift = ()
        else:
            own = self.own(xn.ref)
            lift = tuple(x for x in self.liftc(xn.ref) if x not in own) if xn.kind == 'p' else ()
            if lift:
                node = self.tree.nodes[xn.ref]
                if self.mode == 'ii':
                    c0 = ALGS[node.alg].final(ALGS[node.alg].unit)
                    tvs = self.sinfo[xid][0]
                    vT = self._cut0._f5(self.pages[self.pid[xid]], frozenset({c0}))
                    vset = (vT if T in tvs else frozenset()) | \
                        (frozenset(A.PSI[v] for v in vT) if U in tvs else frozenset()) | \
                        (frozenset({NA}) if F in tvs else frozenset())
                    h['lm'] = sorted(A.contribution((tvs, vT, vset), palg, 'p'))
                elif palg != 'OOA' and (self.mode == 'naive' or A.NA_STRICT[node.alg]):
                    h['lm'] = [unit]
                else:
                    lift = ()
        if own:
            h['own'] = self._cons_json(own)
        if lift:
            h['lift'] = self._cons_json(lift)
        return h

    # -------------------------------------------------- pages
    def _fj(self, f):
        if f is None:
            return None
        tag = f[0]
        if tag == 'T':
            return True
        if tag == 'A':
            a = self.tree.atoms[f[1]]
            return ['a', a.kind, a.fn, [A.enc(c) for c in a.consts], [self.kidx[key] for key in a.keys],
                    [int(m) for m in a.mbp], int(a.const_first)]
        if tag == 'not':
            return ['not', self._fj(f[1])]
        return [tag] + [self._fj(p) for p in f[2]]

    def _obj(self, obs):
        return [[o.kind, o.oid, o.effect,
                 [[aid, list(x) if x[0] == 'c' else [x[0], self.kidx[x[1]], int(x[2])]] for aid, x in o.assigns]]
                for o in obs]

    def _page(self, xid):
        xn = self.nodes[xid]
        body = {'kind': xn.kind, 'salt': hashlib.sha256(self.epoch + xid.encode()).hexdigest()[:32]}
        node = self.tree.nodes[xn.ref]
        own_bits = [0, 0]
        if xn.kind == 'r':
            body['effect'] = node.effect
            if node.condition is not None:
                body['cond'] = self._fj(node.condition)
        else:
            body['alg'] = node.alg
            body['slots'] = [self._header(s, node.alg) for s in xn.slots]
            for s in xn.slots:
                own_bits = [own_bits[0] | self.bits[s][0], own_bits[1] | self.bits[s][1]]
        if xn.kind != 's':
            if node.target != XC.TRUE:
                body['target'] = self._fj(node.target)
            if node.obs and self.ob:
                body['ob'] = self._obj(node.obs)
                for o in node.obs:
                    own_bits[A.OB_BIT[o.effect]] = 1
            if xn.kind == 'p' and node.ordered:
                body['ord'] = 1
            if xn.kind == 'p' and node.kind == 'Policy':
                body['rc'] = 1               # rule-combining vertex (first-carrier semantics)
        data = A.canonical(body)
        pg = A.parse_page(data, self.atoms)
        self.pages[pg.pid], self.raw[pg.pid] = pg, data
        self.pid[xid], self.xid[pg.pid] = pg.pid, xid
        self.bits[xid] = tuple(own_bits)
        self.sinfo[xid] = self._cut0.page_info(pg)

    # -------------------------------------------------- manifests, cuts, requests
    def manifest(self, ob_mode=None):
        """What the policy owner signs.  ob_mode pins the witness semantics of obligations."""
        m = {'root': self.root_hdr, 'keys': self.kid, 'xi': self.xi_idx}
        if ob_mode is not None:
            m['ob_mode'] = ob_mode
        return m

    def cut(self, req):
        c = A.Cut(self.pages, self.root, self.mode == 'naive', self.parent, self.users)
        for i in self.xi_idx:
            c.known[i] = req.bag(self.keys[i])
        return c

    def bag(self, req, i):
        return req.bag(self.keys[i])

    def view(self, req, key_indices=()):
        """The request view a checker needs: xi and the listed support keys."""
        return {self.kid[i]: req.bag(self.keys[i]) for i in set(self.xi_idx) | set(key_indices)}

    def certificate(self, cut, req, decision, read, ob_mode=None, obligations=None):
        cert = {'decision': decision,
                'pages': [self.raw[p] for p in sorted(cut.opened, key=lambda p: (self.depth[p], p))],   # fixed order
                'support': {self.kid[i]: A.support_page(self.kid[i], req.bag(self.keys[i])) for i in read},
                'ob_mode': ob_mode, 'obligations': [list(o) for o in (obligations or [])]}
        return cert

    def cert_bytes(self, cut, req, read):
        """(policy page bytes, whole certificate bytes) with the accounting of Milestone 1:
        a Merkle path of 32-byte hashes per support page, one root hash and one signature."""
        pol = sum(self.pages[p].size for p in cut.opened)
        sup = sum(len(A.support_page(self.kid[i], req.bag(self.keys[i]))) for i in read)
        depth = math.ceil(math.log2(max(2, len(self.keys))))
        return pol, pol + sup + 32 * depth * len(read) + 32 + 64

    def padded_bytes(self, n_pages):
        """Theorem 2 profile: page count padded to a power of two, pages to the largest page."""
        return (2 ** math.ceil(math.log2(max(n_pages, 1)))) * self.max_page
