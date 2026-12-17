import sys; sys.dont_write_bytecode = True
r"""U1 / CP4 -- one command that re-checks every claim of milestone U1.

  T01  the ten folds against the pseudo-code of XACML 3.0 Appendix C; monoid laws; Tables 4, 7
  T02  Lemma 2 and Lemma 5 on real and random policies; the trap (naive headers certify a
       wrong decision; repairs (i) and (ii) do not); the U0 trap counts
  T03  Lemma 3: header invariants of every slot of every benchmark index
  T04  Proposition 6: collapse identities, the counterexample, IAM / Cedar, zero-page PUD root
  T05  Theorem 1 and Proposition 8 on random cuts: soundness, E(C) within V(C), monotonicity,
       provers, inclusion-minimal greedy deletion
  T06  Theorem 4: no bag-free cut with E(C) != V(C); key-read-once implies bag-free
  T07  Theorem 3: the three reductions against brute force, and the tree programme of (c)
  T08  Proposition 9: the lower bound never exceeds the optimum
  T09  Theorem 7: obligations fixed by a cut hold on every completion (first / fc / all);
       provers and certificates; every forged or hidden obligation claim is rejected
  T10  engine profiles: the Balana port against the sealed Milestone 1 function, and both
       engines (live JVMs) on the fixed cases that isolate AZ-FC, AZ-TYPE, D4-O and D8
  T11  the U0 numbers: page counts of 44 configurations and the trap counts
  T12  result files of E1, E2, E3, E10 and the golden vectors (regenerated and compared)
  T13  hygiene: bytecode switch in every script, no __pycache__, the seal of the sealed tree

Output: results/u1_test_report.json
Run:    python -I -B -X utf8 test_u1_all.py [quick] [T05,T07,...]
"""
import itertools
import json
import random
import subprocess
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / 'src'))
import u1_algebra as A  # noqa: E402
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
import u1_xml as X  # noqa: E402
import u1_engines as G  # noqa: E402
import u1_reductions as R  # noqa: E402
import u1_cases as K  # noqa: E402
from u1_algebra import NA, P, D, IP, ID, IDP, T, F, U, ALGS, V6  # noqa: E402

CE = C.CE
ARGS = [a for a in sys.argv[1:]]
QUICK = 'quick' in ARGS
ONLY = [a for a in ARGS if a.startswith('T')]
ONLY = set(ONLY[0].split(',')) if ONLY else None
RESULTS = HERE / 'results'
U0 = HERE.parent / '00_u0_strategic_architecture'
W = C.WORK / 'test'
MODES = ('first', 'fc', 'all')
TESTS = []


def test(tid, title):
    def deco(fn):
        TESTS.append((tid, title, fn))
        return fn
    return deco


class Check:
    def __init__(self):
        self.n, self.fail, self.notes = Counter(), [], {}

    def ok(self, cond, what, detail=None):
        self.n[what] += 1
        if not cond:
            self.n['FAILED ' + what] += 1
            if len(self.fail) < 6:
                self.fail.append([what, str(detail)[:400]])
        return cond

    def count(self, what, k=1):
        self.n[what] += k


# ------------------------------------------------------------------ T01
def comb(name, kids):
    """Combined value by the fold; kids are values, or (target, value) pairs for OOA."""
    alg = ALGS[name]
    acc = alg.unit
    for x in kids:
        s = ('N' if x[0] == F else 'E' if x[0] == U else '1:' + x[1]) if name == 'OOA' else alg.gamma(x)
        acc = alg.op(acc, s)
    return alg.final(acc)


def c2_deny_overrides(vs):
    if D in vs:
        return D
    if IDP in vs:
        return IDP
    if ID in vs and (IP in vs or P in vs):
        return IDP
    if ID in vs:
        return ID
    if P in vs:
        return P
    if IP in vs:
        return IP
    return NA


def c4_permit_overrides(vs):
    if P in vs:
        return P
    if IDP in vs:
        return IDP
    if IP in vs and (ID in vs or D in vs):
        return IDP
    if IP in vs:
        return IP
    if D in vs:
        return D
    if ID in vs:
        return ID
    return NA


def c8_first_applicable(vs):
    for v in vs:
        if v != NA:
            return v
    return NA


def c9_only_one_applicable(kids):
    sel = None
    for t, v in kids:
        if t == U:
            return IDP
        if t == T:
            if sel is not None:
                return IDP
            sel = v
    return NA if sel is None else sel


def c10_rule_deny_overrides(vs):
    """Legacy rule combining; an Indeterminate rule of effect Deny is the value ID."""
    error = potential = permit = False
    for v in vs:
        if v == D:
            return 'D'
        if v == P:
            permit = True
        elif v in (IP, ID, IDP):
            error = True
            potential |= v in (ID, IDP)
    return 'I' if potential else 'P' if permit else 'I' if error else 'NA'


def c12_rule_permit_overrides(vs):
    error = potential = deny = False
    for v in vs:
        if v == P:
            return 'P'
        if v == D:
            deny = True
        elif v in (IP, ID, IDP):
            error = True
            potential |= v in (IP, IDP)
    return 'I' if potential else 'D' if deny else 'I' if error else 'NA'


def c10_policy_deny_overrides(vs):
    permit = False
    for v in vs:
        if v == D or v in (IP, ID, IDP):
            return 'D'
        permit |= v == P
    return 'P' if permit else 'NA'


def c12_policy_permit_overrides(vs):
    error = deny = False
    for v in vs:
        if v == P:
            return 'P'
        deny |= v == D
        error |= v in (IP, ID, IDP)
    return 'D' if deny else 'I' if error else 'NA'


@test('T01', 'ten folds = Appendix C; monoid laws; Tables 4 and 7')
def t01(c):
    six = {'DO': c2_deny_overrides, 'PO': c4_permit_overrides, 'FA': c8_first_applicable,
           'DUP': lambda vs: P if P in vs else D, 'PUD': lambda vs: D if D in vs else P}
    four = {'LDO_R': c10_rule_deny_overrides, 'LPO_R': c12_rule_permit_overrides,
            'LDO_P': c10_policy_deny_overrides, 'LPO_P': c12_policy_permit_overrides}
    for n in range(5):
        for seq in itertools.product(V6, repeat=n):
            for name, ref in six.items():
                c.ok(comb(name, seq) == ref(seq), 'six-valued fold = Appendix C', (name, seq))
            for name, ref in four.items():
                c.ok(A.PHI[comb(name, seq)] == ref(seq), 'legacy fold = Appendix C (decision)', (name, seq))
    pairs = [(F, NA)] + [(T, v) for v in V6] + [(U, v) for v in (NA, IP, ID, IDP)]
    for n in range(4):
        for seq in itertools.product(pairs, repeat=n):
            c.ok(comb('OOA', seq) == c9_only_one_applicable(seq), 'only-one-applicable fold = C.9', seq)
    for name, alg in ALGS.items():
        st = [alg.unit] + (['N', 'E'] + ['1:' + v for v in V6] if name == 'OOA' else [alg.gamma(v) for v in V6])
        st = list(dict.fromkeys(st))
        grew = True
        while grew:
            grew = False
            for a, b in itertools.product(list(st), repeat=2):
                if alg.op(a, b) not in st:
                    st.append(alg.op(a, b))
                    grew = True
        for a in st:
            c.ok(alg.op(alg.unit, a) == a and alg.op(a, alg.unit) == a, 'unit law', (name, a))
            if alg.absorbing(a):
                c.ok(all(alg.op(a, b) == a for b in st), 'absorbing state', (name, a))
            for b in st:
                for d in st:
                    c.ok(alg.op(alg.op(a, b), d) == alg.op(a, alg.op(b, d)), 'associativity', (name, a, b, d))
        if name != 'OOA':
            c.ok(alg.gamma(NA) == alg.unit, 'gamma(NA) is the unit (F2)', name)
    c.ok({n for n, s in A.NA_STRICT.items() if not s} == {'DUP', 'PUD'}, 'NA-strict families: all but DUP, PUD')
    for tv in (T, F, U):
        for e in (P, D):
            for cv in (None, T, F, U):
                want = NA if tv == F else A.PSI[e] if tv == U else (e if cv in (None, T) else NA if cv == F else A.PSI[e])
                c.ok(A.rule_value(tv, cv, e) == want, 'Table 4')
        for v in V6:
            c.ok(A.table7(tv, v) == (NA if tv == F else v if tv == T else A.PSI[v]), 'Tables 6-7')


# ------------------------------------------------------------------ shared corpus of random policies
VALS = ('a', 'b', 'c', 'z')
_CORPUS = []


def corpus():
    """Random policies with their engines: (index, tree, sem, dom, requests, engines)."""
    if _CORPUS:
        return _CORPUS
    rng = random.Random(20261212)
    for it in range(24 if QUICK else 160):
        xml, keys = X.random_policy(rng, depth=rng.choice((1, 2, 2)), width=3, n_keys=3)
        tree, _ = C.compile_xml(xml, f'test_rand_{it}', W)
        sem = CE.Semantics(tree)
        dom = {k: list(VALS) for k in list(tree.keys) + list(tree.ob_keys)}
        reqs = X.random_requests(rng, keys, 6)
        engines = {(k, m): C.Engine(tree, (), k, m) for k, m in ((2, 'naive'), (2, 'i'), (2, 'ii'), (4, 'ii'), (16, 'ii'))}
        _CORPUS.append((it, tree, sem, dom, reqs, engines, random.Random(1000 + it)))
    return _CORPUS


def random_cut(e, rng):
    opened, todo = set(), [e.root]
    p = rng.choice((0.3, 0.6, 0.9))
    while todo:
        s = todo.pop()
        if rng.random() < p:
            opened.add(s.child)
            todo += e.pages[s.child].slots
    q = rng.choice((0.2, 0.5, 0.8))
    return opened, [i for i in e.free if rng.random() < q]


def violated(e, req, cons):
    for k, vals in cons:
        b = e.bag(req, k)
        if b and vals.isdisjoint(b):
            return True
    return False


# ------------------------------------------------------------------ T02
def lemma5_on(c, e, tree, sem, reqs):
    for r in reqs:
        vals, tv = C.node_values(tree, sem, r)
        for holder, palg, pnode in [(None, None, None)] + [(pg, pg.alg, tree.nodes[e.nodes[e.xid[pid]].ref])
                                                           for pid, pg in e.pages.items() if pg.kind != 'r']:
            for s in ([e.root] if holder is None else holder.slots):
                xn = e.nodes[e.xid[s.child]]
                unit = NA if palg is None else ALGS[palg].unit
                if xn.kind == 's':
                    acc = ALGS[palg].unit
                    for m in xn.members:
                        acc = ALGS[palg].op(acc, C._state(tree, pnode, m, vals, tv))
                    actual = acc
                else:
                    actual = vals[xn.ref] if palg is None else C._state(tree, pnode, xn.ref, vals, tv)
                c.ok(actual in s.mask, 'Lemma 3(a): static mask holds the contribution', (xn.xid, actual, sorted(s.mask)))
                if violated(e, r, s.own):
                    c.ok(actual == unit, 'Lemma 2: own constraint violated -> unit', (xn.xid, actual))
                elif s.lift and violated(e, r, s.lift):
                    n = tree.nodes[xn.ref]
                    c.ok(all(C._state(tree, n, ch, vals, tv) == ALGS[n.alg].unit for ch in n.children),
                         'Lemma 5(1): lifted constraint violated -> every child contributes the unit', xn.xid)
                    c.ok(actual in s.lmask, 'Lemma 5(5): contribution lies in the lifted mask',
                         (xn.xid, actual, sorted(s.lmask)))
                    if not A.NA_STRICT[n.alg]:
                        c.count('lifted violations at a DUP or PUD vertex')


def trap_counts(name, n_req):
    tree, path, xi = C.load_set(name)
    e0 = C.Engine(tree, xi, 2, 'naive', ob=False)
    lifted = [nid for nid, n in tree.nodes.items() if not isinstance(n, C.RuleNode)
              and set(e0.liftc(nid)) - set(e0.own(nid))]
    node = min(lifted, key=lambda x: (x.count('.'), x))
    reqs = C.requests(tree, xi, n_req, extra=False)
    out = {'switched': node}
    for alg in ('DUP', 'PUD'):
        tree.nodes[node].alg = alg
        sem = CE.Semantics(tree)
        eng = {m: C.Engine(tree, xi, 2, m, ob=False) for m in ('naive', 'i', 'ii')}
        wrong = Counter()
        for r in reqs:
            d = C.decide(tree, sem, r, False)
            for m, e in eng.items():
                wrong[m] += S.prove(e, r, 'S0')[0] != d
        out[alg] = dict(wrong)
    return out


@test('T02', 'Lemma 2, Lemma 5 and the trap')
def t02(c):
    import export_golden_vectors as GV
    xml, role, req = GV.trap_policy()
    tree, _ = C.compile_xml(xml, 'test_trap', W)
    sem = CE.Semantics(tree)
    c.ok(C.decide(tree, sem, req) == D, 'trap: the standard denies')
    claim = {'decision': NA, 'pages': [], 'support': {}, 'ob_mode': None, 'obligations': []}
    for mode, accepts in (('naive', True), ('i', False), ('ii', False)):
        e = C.Engine(tree, (role,), 2, mode)
        ok, _ = A.verify(claim, e.manifest(), e.view(req))
        c.ok(ok == accepts, f'trap: checker on the claim NotApplicable, headers {mode}', ok)
        d = S.prove(e, req, 'S1')[0]
        c.ok((d == D) == (mode != 'naive'), f'trap: prover decision under {mode}', d)
    c.ok(C.Engine(tree, (role,), 2, 'ii').cut(req).values() == {D}, 'trap: repair (ii) decides Deny from the manifest alone')
    for it, tree, sem, dom, reqs, engines, rng in corpus():
        for key in ((2, 'i'), (2, 'ii'), (4, 'ii'), (16, 'ii')):
            lemma5_on(c, engines[key], tree, sem, reqs)
    for name in (['kmarket-hier'] if QUICK else ['kmarket-hier', 'hl7', 'itrust3', 'continue-a', 'gpms']):
        tree, path, xi = C.load_set(name)
        sem = CE.Semantics(tree)
        reqs = C.requests(tree, xi, 100 if QUICK else 250)
        for k in (2, 16):
            lemma5_on(c, C.Engine(tree, xi, k, 'ii'), tree, sem, reqs)
    u0 = json.loads((U0 / 'evidence' / 'p3_xacml_trap.json').read_text(encoding='utf-8'))
    for name in (['kmarket-hier'] if QUICK else ['kmarket-hier', 'hl7', 'itrust3', 'gpms', 'continue-a']):
        got = trap_counts(name, u0[name]['requests'])
        c.ok(got['switched'] == u0[name]['switched_node'], 'trap: same vertex switched as U0', name)
        for alg in ('DUP', 'PUD'):
            c.ok(got[alg]['naive'] == u0[name][alg]['naive_wrong'], f'trap: naive wrong count = U0 ({alg})',
                 (name, got[alg], u0[name][alg]))
            c.ok(got[alg]['i'] == 0 and got[alg]['ii'] == 0, 'trap: repairs (i) and (ii) make no wrong decision', (name, got[alg]))
        c.notes[f'trap {name}'] = {a: got[a] for a in ('DUP', 'PUD')} | {'requests': u0[name]['requests']}


# ------------------------------------------------------------------ T03
@test('T03', 'Lemma 3: header invariants')
def t03(c):
    def scan(e):
        for holder in [None] + [pg for pg in e.pages.values() if pg.kind != 'r']:
            for s in ([e.root] if holder is None else holder.slots):
                unit = NA if holder is None else ALGS[holder.alg].unit
                c.count('slots')
                if s.own:
                    c.ok(unit in s.mask, 'own constraints -> the unit is in the mask')
                if s.lift:
                    c.ok(s.lmask <= s.mask, 'lifted mask is inside the mask', (sorted(s.lmask), sorted(s.mask)))
                    c.ok(len(s.lmask) > 0, 'lifted mask is not empty')
    names = C.SETS11 + ['conference3-dup', 'conference3-pud'] + C.FACPL5
    for name in (names[:4] if QUICK else names):
        tree, path, xi = C.load_set(name)
        for k in (2, 4, 8, 16):
            for mode in ('i', 'ii'):
                scan(C.Engine(tree, xi, k, mode))
    for it, tree, sem, dom, reqs, engines, rng in corpus():
        for key in ((2, 'i'), (2, 'ii'), (4, 'ii'), (16, 'ii')):
            scan(engines[key])


# ------------------------------------------------------------------ T04
@test('T04', 'Proposition 6: collapse')
def t04(c):
    import export_golden_vectors as GV
    kp = lambda v: P if v == P else D  # noqa: E731
    kd = lambda v: D if v == D else P  # noqa: E731
    for n in range(6):
        for seq in itertools.product(V6, repeat=n):
            c.ok(comb('DUP', seq) == kp(comb('PO', seq)), 'DUP = kappa_P after PO')
            c.ok(comb('PUD', seq) == kd(comb('DO', seq)), 'PUD = kappa_D after DO')
    for n in range(7):
        for seq in itertools.product((NA, P, D), repeat=n):
            want = D if D in seq else P if P in seq else D
            c.ok(comb('DUP', [comb('DO', seq)]) == want, 'IAM / Cedar = DUP over DO')
    cx = GV.prop6_counterexample()
    c.ok(cx['PO']['V'] == [NA], 'counterexample: PO vertex certified without its target key', cx['PO']['V'])
    c.ok(cx['DUP']['V'] == [D, ID, NA], 'counterexample: DUP vertex is not', cx['DUP']['V'])
    tree, path, xi = C.load_set('conference3-pud')
    sem = CE.Semantics(tree)
    e = C.Engine(tree, xi, 16, 'ii')
    c.ok(len(e.root.mask) == 1 and e.root.mask <= {P, D}, 'conference3-pud: the static root mask is one decision', sorted(e.root.mask))
    for r in C.requests(tree, xi, 100 if QUICK else 500):
        d, _, run, _ = S.prove(e, r, 'S1')
        c.ok({d} == e.root.mask and d == C.decide(tree, sem, r) and run.pages == 0,
             'conference3-pud: certified from the manifest with zero pages', (d, run.pages))
    c.notes['conference3-pud root mask'] = sorted(e.root.mask)


# ------------------------------------------------------------------ T05, T06, T09 (one pass over the corpus)
_PASS = {}


def corpus_pass():
    if _PASS:
        return _PASS
    c5, c6, c9 = Check(), Check(), Check()
    for it, tree, sem, dom, reqs, engines, rng in corpus():
        for r in reqs:
            vals, tv = C.node_values(tree, sem, r)
            d = vals[tree.root]
            refs = {m: C.ref_obligations(tree, vals, tv, r, m) for m in MODES}
            for (k, m), e in engines.items():
                for _ in range(6):
                    o, q = random_cut(e, rng)
                    cut = S.make_cut(e, r, o, q)
                    V = cut.values()
                    if m == 'naive':
                        c5.count('random cuts, naive headers')
                        c5.count('naive headers: standard value outside V(C)', d not in V)
                        continue
                    c5.ok(d in V, 'Theorem 1: the standard value lies in V(C)', (it, k, m, d, sorted(V)))
                    o2, q2 = random_cut(e, rng)
                    big = S.make_cut(e, r, o | o2, sorted(set(q) | set(q2)))
                    c5.ok(big.values() <= V, 'Proposition 8: V shrinks when the cut grows', (it, k, m))
                    if (k, m) != (2, 'ii'):
                        continue
                    status, E, occ = S.exact_set(e, r, o, q, dom)
                    if status != 'exact':
                        c6.count('cuts skipped (completions above the cap)')
                        continue
                    c5.ok(d in E and E <= V, 'Theorem 1: standard value in E(C), E(C) within V(C)', (it, sorted(E), sorted(V)))
                    kro, bf, eq = S.key_read_once(occ), S.bag_free(e, occ, dom), E == V
                    c6.count('cuts with E(C) enumerated')
                    c6.count('key-read-once cuts', kro)
                    c6.count('bag-free cuts', bf)
                    c6.count('cuts with E(C) = V(C)', eq)
                    c6.ok(bf or not kro, 'key-read-once implies bag-free', (it, sorted(o), q))
                    if bf:
                        c6.ok(eq, 'Theorem 4: bag-free cut has E(C) = V(C)', (it, r.signature(), sorted(o), q, sorted(E), sorted(V)))
                    if len(V) == 1 and d in (P, D):
                        ks = [i for i in e.free if i not in q]
                        for mode in MODES:
                            for bits in (True, False):
                                got, hint = cut.obligations(d, mode, bits)
                                if hint is not None:
                                    c9.count('deciding cuts on which the obligations are not yet fixed')
                                    continue
                                c9.ok(got == refs[mode], 'Theorem 7: fixed obligations = reference on the request',
                                      (it, mode, bits, got, refs[mode]))
                                bagsets = [[(), ('a',), ('b',), ('c', 'z'), ('a', 'b')] for _ in ks]
                                for assign in itertools.islice(itertools.product(*bagsets), 60):
                                    bags = dict(r.bags)
                                    for i, b in zip(ks, assign):
                                        if b:
                                            bags[e.keys[i]] = b
                                        else:
                                            bags.pop(e.keys[i], None)
                                    r2 = C.Request(bags)
                                    v2, tv2 = C.node_values(tree, sem, r2)
                                    c9.ok(v2[tree.root] == d and C.ref_obligations(tree, v2, tv2, r2, mode) == got,
                                          'Theorem 7: fixed obligations hold on every completion', (it, mode, bits))
                if m == 'naive':
                    continue
                for strat in ('S0', 'S1', 'S1D', 'S2'):
                    dd, _, run, _ = S.prove(e, r, strat)
                    c5.ok(dd == d, 'provers return the standard decision', (it, k, m, strat, dd, d))
                    if strat == 'S1' and (k, m) == (2, 'ii'):
                        o3, q3 = S.shrink(e, r, run.cut.opened, run.read, d)
                        good = S.holds(e, r, o3, q3, d)
                        good &= all(not S.holds(e, r, o3, [x for x in q3 if x != i], d) for i in q3)
                        good &= all(not S.holds(e, r, o3 - {pid}, q3, d) for pid in o3
                                    if not any(s.child in o3 for s in e.pages[pid].slots))
                        c5.ok(good, 'Proposition 8: greedy deletion is inclusion-minimal', (it, sorted(o3), q3))
                    for mode in MODES:
                        for bits in (True, False):
                            dd, obs, run, at = S.prove(e, r, strat, mode, bits)
                            want = refs[mode] if d in (P, D) else []
                            c9.ok(dd == d and obs == want, 'provers return the reference obligations',
                                  (it, k, m, strat, mode, bits, obs, want))
                            if not (bits and strat == 'S1'):
                                continue
                            man, pin, view = e.manifest(), e.manifest(mode), e.view(r, run.read)
                            cert = e.certificate(run.cut, r, dd, run.read, mode, obs)
                            c9.ok(A.verify(cert, man, view)[0] and A.verify(cert, pin, view)[0],
                                  'honest certificate accepted (plain and pinned manifest)', (it, k, m, mode))

                            def forged(tag, c2, man=man, view=view):
                                c9.ok(not A.verify(c2, man, view)[0], 'forgery rejected: ' + tag, (it, k, m, mode))

                            forged('spurious obligation', dict(cert, obligations=[list(x) for x in obs] + [['O', 'zz', []]]))
                            if obs:
                                forged('obligations stripped', dict(cert, obligations=[]))
                                forged('one obligation dropped', dict(cert, obligations=[list(x) for x in obs[1:]]))
                            for m2 in MODES:
                                if d in (P, D) and refs[m2] != obs:
                                    forged('set of another semantics', dict(cert, obligations=[list(x) for x in refs[m2]]))
                            forged('decision-only against a pinned manifest', dict(cert, ob_mode=None, obligations=[]), pin)
                            forged('other semantics against a pinned manifest',
                                   dict(cert, ob_mode=[x for x in MODES if x != mode][0]), pin)
                            if run.pages > at:
                                opened = {x for kind, x in run.trace[:at] if kind == 'N'}
                                read = [x for kind, x in run.trace[:at] if kind == 'S']
                                cut2 = S.make_cut(e, r, opened, read)
                                v2 = e.view(r, read)
                                forged('witness page withheld', e.certificate(cut2, r, d, read, mode, obs), view=v2)
                                forged('witness page withheld, empty claim', e.certificate(cut2, r, d, read, mode, []), view=v2)
    _PASS.update({'T05': c5, 'T06': c6, 'T09': c9})
    return _PASS


def _adopt(c, src):
    c.n, c.fail, c.notes = src.n, src.fail, src.notes


@test('T05', 'Theorem 1 and Proposition 8 on random cuts')
def t05(c):
    _adopt(c, corpus_pass()['T05'])
    c.ok(c.n['random cuts, naive headers'] > 0, 'naive headers were exercised')


@test('T06', 'Theorem 4: bag-free exactness')
def t06(c):
    _adopt(c, corpus_pass()['T06'])
    c.ok(c.n['bag-free cuts'] > c.n['key-read-once cuts'], 'bag-free covers more cuts than key-read-once')
    # the unbounded loss: a tautological condition
    for n in (3, 5):
        ks = [X.key('s', f'g{i}') for i in range(n)]
        cond = X.c_and(*[X.c_or(X.is_in(k, 't'), X.c_not(X.is_in(k, 't'))) for k in ks])
        tree, _ = C.compile_xml(X.doc(X.policy('taut', 'FA', [X.rule('p', 'P', cond=cond), X.rule('d', 'D')])),
                                f'test_taut_{n}', W)
        e = C.Engine(tree, (), 2, 'ii')
        req = C.Request({})
        root = e.root.child
        two = {root, e.pages[root].slots[0].child}
        status, E, occ = S.exact_set(e, req, two, (), {k: ['t'] for k in tree.keys})
        c.ok(status == 'exact' and E == {P}, 'tautology: exactly decided with two pages and no key', sorted(E))
        c.ok(S.optimal_cut(e, req)[0] == n + 2, 'tautology: the abstract optimum needs every key', S.optimal_cut(e, req)[0])
        c.ok(not S.bag_free(e, occ, {k: ['t'] for k in tree.keys}), 'tautology: the cut is not bag-free')


# ------------------------------------------------------------------ T07
def brute_min_pages(e, req, read):
    """Fewest opened pages over all parent-closed page sets, for a fixed key set."""
    best = None
    closed, frontier = {frozenset()}, [frozenset()]
    while frontier:
        nxt = []
        for o in frontier:
            for s in [e.root] + [x for pid in o for x in e.pages[pid].slots]:
                o2 = o | {s.child}
                if o2 not in closed:
                    closed.add(o2)
                    nxt.append(o2)
        frontier = nxt
    for o in closed:
        if len(S.make_cut(e, req, o, read).values()) == 1 and (best is None or len(o) < best):
            best = len(o)
    return best


@test('T07', 'Theorem 3: reductions against brute force; the tree programme')
def t07(c):
    rng = random.Random(7)
    for it in range(12 if QUICK else 60):                       # (a) CNF-SAT -> co-EXACT-STOP
        n = rng.randint(2, 4)
        cls = [[rng.choice((1, -1)) * v for v in rng.sample(range(1, n + 1), rng.randint(1, min(3, n)))]
               for _ in range(rng.randint(2, 7))]
        sat = R.brute_sat(cls, n)
        for form in (False, True):
            xml, ks = R.cnf_gadget(cls, n, form)
            tree, _ = C.compile_xml(xml, f'test_cnf_{it}_{int(form)}', W)
            e = C.Engine(tree, (), 16)
            req = C.Request({})
            status, E, _ = S.exact_set(e, req, set(e.pages), (), {k: ['t'] for k in tree.keys})
            V = S.make_cut(e, req, set(e.pages), ()).values()
            c.ok(status == 'exact' and (E == {D}) == (not sat), '(a) E(C) = {Deny} iff the CNF is unsatisfiable', (cls, sorted(E)))
            c.ok(E <= V, '(a) E(C) within V(C)')
            c.count('(a) unsatisfiable instances that the abstract test leaves undecided', E == {D} and V != {D})
    for it in range(8 if QUICK else 40):                        # (b) VERTEX COVER -> MIN-CERT
        n = rng.randint(3, 7)
        alle = list(itertools.combinations(range(n), 2))
        edges = rng.sample(alle, rng.randint(2, min(9, len(alle))))
        tau = R.min_vertex_cover(edges, n)
        for k in (2, 16):
            xml, ks, req = R.vc_gadget(edges, n)
            tree, _ = C.compile_xml(xml, f'test_vc_{it}', W)
            e = C.Engine(tree, (), k)
            pages, opened, read = S.optimal_cut(e, req)
            base = S.min_index_pages(e, req, e.free)[0]
            c.ok(pages == base + tau and S.holds(e, req, opened, read, P),
                 f'(b) optimum = index pages + vertex cover number (k = {k})', (edges, tau, pages, base))
        xml, ks, req = R.vc_gadget(edges, n, in_target=True)
        tree, _ = C.compile_xml(xml, f'test_vct_{it}', W)
        e = C.Engine(tree, (), 16)
        pages, opened, read = S.optimal_cut(e, req)
        c.ok(pages == 1 + tau and S.holds(e, req, opened, read, P),
             '(b) tests in the Target, flat layout: optimum = 1 + vertex cover number', (edges, tau, pages))
    done = Counter()
    for it in range(10 if QUICK else 44):                       # (b*) QSAT_2 -> SEMANTIC-MIN-CERT
        n, m = rng.choice(((1, 1), (2, 1), (1, 2), (2, 2), (3, 1)))
        terms = [[rng.choice((1, -1)) * v for v in rng.sample(range(1, n + m + 1), rng.randint(1, min(3, n + m)))]
                 for _ in range(rng.randint(1, 5))]
        truth = R.brute_qsat2(terms, n, m)
        g = R.qsat_gadget(terms, n, m)
        if g is None:
            c.ok(not truth, '(b*) no consistent term -> the formula is false')
            continue
        xml, (pk, nk, yk), req, bound = g
        tree, _ = C.compile_xml(xml, f'test_qsat_{it}', W)
        e = C.Engine(tree, (), 16)
        c.ok(C.decide(tree, CE.Semantics(tree), req) == P, '(b*) the gadget request is permitted')
        total, opened, read, tried = R.semantic_min_cert(e, req, P, bound, {k: ['t', 'c'] for k in tree.keys})
        c.ok((total is not None) == truth, '(b*) a semantic certificate within n + 2 pages iff the formula is true',
             (terms, n, m, truth, total))
        if total is not None:
            c.ok(total == bound, '(b*) no semantic certificate below n + 2 pages', (total, bound))
        done[truth] += 1
    c.notes['qsat instances'] = {'true': done[True], 'false': done[False]}
    for it, tree, sem, dom, reqs, engines, rng2 in corpus()[: (8 if QUICK else 50)]:   # (c) the tree programme
        e = engines[(2, 'ii')]
        if len(e.pages) > 11:
            continue
        for r in reqs[:3]:
            for size in range(len(e.free) + 1):
                for q in itertools.combinations(e.free, size):
                    got = S.min_index_pages(e, r, q)
                    c.ok((None if got is None else got[0]) == brute_min_pages(e, r, q),
                         '(c) tree programme = brute force over page sets', (it, q))


# ------------------------------------------------------------------ T08
@test('T08', 'Proposition 9: lower bound')
def t08(c):
    for it, tree, sem, dom, reqs, engines, rng in corpus()[: (8 if QUICK else 60)]:
        e = engines[(2, 'ii')]
        for r in reqs[:3]:
            d = C.decide(tree, sem, r)
            lbp, lbs = S.lower_bound(e, sem, r, d, dom)
            pages, opened, read = S.optimal_cut(e, r)
            c.ok(len(opened) >= lbp and len(read) >= lbs, 'both parts of the bound hold on the optimal cut',
                 (it, lbp, lbs, len(opened), len(read)))
    e2 = json.loads((RESULTS / 'u1_e2_select_fanout_and_optimality.json').read_text(encoding='utf-8'))
    for name, ks in e2['sets'].items():
        for k, row in ks.items():
            m = row['mean_pages']
            c.ok(m['LB'] <= m['OPT'] + 1e-9 <= m['CERT*'] + 2e-9 and m['CERT*'] <= min(m['S1'], m['S1D']) + 1e-9,
                 'E2: LB <= OPT <= CERT* <= min(S1, S1D) in every configuration', (name, k, m))


# ------------------------------------------------------------------ T09
@test('T09', 'Theorem 7: obligation-complete certificates')
def t09(c):
    _adopt(c, corpus_pass()['T09'])
    c.ok(c.n['Theorem 7: fixed obligations hold on every completion'] > 0, 'completions were enumerated')
    rejected = sum(v for k, v in c.n.items() if k.startswith('forgery rejected'))
    failed = sum(v for k, v in c.n.items() if k.startswith('FAILED forgery rejected'))
    c.notes['forgeries'] = {'attempted': rejected, 'accepted': failed}


# ------------------------------------------------------------------ T10
@test('T10', 'engine profiles (sealed Milestone 1 function; live engines on fixed cases)')
def t10(c):
    rng = random.Random(4)
    for it in range(20 if QUICK else 120):
        legacy = it % 3 == 0
        if legacy:
            xml, keys = X.random_policy(rng)
        else:
            xml, keys = X.random_policy(rng, set_algs=('DO', 'PO', 'FA', 'OOA', 'DO', 'PO'), rule_algs=('DO', 'PO', 'FA'),
                                        p_mbp=0.4)
        tree, _ = C.compile_xml(xml, f'test_bal_{it}', W)
        if any(getattr(n, 'alg', None) in ('DUP', 'PUD') for n in tree.nodes.values()):
            continue
        sem = CE.Semantics(tree)
        for r in X.random_requests(rng, keys, 12):
            v = CE.exact_balana(tree, sem, r)
            v = 'I' if v == CE.I0 else v
            c.ok(G.balana_eval(tree, sem, r, True)[0] == v, 'Balana port (M1 mirror) = sealed exact_balana', (it, v))
            c.count('requests on which the D8 correction changes the extended type', G.balana_eval(tree, sem, r)[0] != v)
            c.ok(G.phi(G.balana_eval(tree, sem, r)[0]) == G.phi(v), 'the D8 correction never changes the decision class')
    cases = K.cases()
    names = [n for n in cases if n.startswith(('b4_', 'b8_', 'fc_', 'az_'))]
    if QUICK:
        names = names[::5]
    seen = {}
    for nm in names:
        xml, reqs = cases[nm]
        tree, path = C.compile_xml(xml, 'test_case_' + nm, W)
        sem = CE.Semantics(tree)
        lines = [G.xml_of(r) for r in reqs]
        for kind, profile in (('balana', G.balana_eval), ('authzforce', G.authzforce_profile)):
            rows = G.run_engine(kind, path, lines, 'test')
            for i, (r, g) in enumerate(zip(reqs, rows)):
                pd, po = profile(tree, sem, r)
                c.ok(g['dec'] == pd, f'{kind}: decision = profile', (nm, g['dec'], pd))
                if g['dec'] in (P, D):
                    c.ok(g['items'] == po, f'{kind}: obligations = profile', (nm, g['items'], po))
                seen[(nm, i, kind)] = (g['dec'], [x[1] for x in g['items']])
    c.notes['fixed cases run on both engines'] = len(names)

    def expect(nm, i, kind, dec, has=(), lacks=()):
        if (nm, i, kind) not in seen:
            c.ok(QUICK, f'fixed case was run: {nm}')
            return
        d, ids = seen[(nm, i, kind)]
        c.ok(d == dec and all(x in ids for x in has) and not any(x in ids for x in lacks),
             f'observation on {kind}: {nm}', (d, ids))

    expect('fc_po_second_carries', 0, 'authzforce', P, has=['ob-R2'], lacks=['ob-R3'])        # AZ-FC
    expect('fc_po_second_carries', 0, 'balana', P, lacks=['ob-R2', 'ob-R3'])
    expect('fc_fa_second_carries', 0, 'authzforce', P, lacks=['ob-R2'])
    expect('fc_policy_level_has_no_carrier_rule', 0, 'authzforce', P, lacks=['ob-RB'])
    expect('b4_do_indeterminate_then_deny', 0, 'balana', D, has=['ob-ps'], lacks=['ob-PD', 'adv-PD'])   # D4-O
    expect('b4_do_indeterminate_then_deny', 0, 'authzforce', D, has=['ob-ps', 'ob-PD', 'adv-PD'])
    expect('b4_do_deny_then_indeterminate', 0, 'balana', D, has=['ob-ps', 'ob-PD', 'adv-PD'])
    expect('b8_do_p_id', 0, 'balana', ID)                                                     # D8, DO only
    expect('b8_po_d_ip', 0, 'balana', IDP)
    expect('az_po_policy_fa_last', 0, 'authzforce', 'I')                                      # AZ-TYPE
    expect('az_po_policy_fa_last', 0, 'balana', D)
    expect('az_po_inner_indeterminate_and_target_u_last', 0, 'authzforce', D)


# ------------------------------------------------------------------ T11
@test('T11', 'U0 numbers reproduced')
def t11(c):
    e2 = json.loads((RESULTS / 'u1_e2_select_fanout_and_optimality.json').read_text(encoding='utf-8'))['sets']
    pairs = (('b0', 'B0'), ('s0', 'S0'), ('s1', 'S1'), ('s2', 'S2'), ('optabs', 'OPT'))
    configs, gp = 0, None
    for f in ('p1b_select_and_fanout_groupA.json', 'p1b_select_and_fanout_groupB.json'):
        u0 = json.loads((U0 / 'evidence' / f).read_text(encoding='utf-8'))['sets']
        for name, ks in u0.items():
            if name == 'gpms':          # the one set whose pages carry obligation expressions: see below
                gp = ks
                continue
            for k in ('2', '4', '8', '16'):
                if name not in e2 or k not in ks or k not in e2[name]:
                    continue
                configs += 1
                for a, b in pairs:
                    if a in ks[k]['mean_pages']:
                        c.ok(abs(ks[k]['mean_pages'][a] - e2[name][k]['mean_pages'][b]) < 0.0011,
                             'E2 mean pages = U0 evidence', (name, k, a, ks[k]['mean_pages'][a], e2[name][k]['mean_pages'][b]))
    # GPMS: U0 measured pages without obligation expressions.  Recomputed that way, the U0 numbers
    # come back; with the expressions (rule F5 must be discharged) every strategy pays the surcharge.
    tree, path, xi = C.load_set('gpms')
    reqs = C.requests(tree, xi, 60)
    extra = {}
    for k in ((16,) if QUICK else (2, 4, 8, 16)):
        e = C.Engine(tree, xi, k, 'ii', ob=False)
        configs += 1
        got = {'b0': sum(S.run_b0(e, r).pages for r in reqs) / 60}
        for strat, key in (('S0', 's0'), ('S1', 's1'), ('S2', 's2')):
            got[key] = sum(S.prove(e, r, strat)[2].pages for r in reqs) / 60
        for key, v in got.items():
            c.ok(abs(v - gp[str(k)]['mean_pages'][key]) < 0.0006, 'GPMS without obligation expressions = U0 evidence',
                 (k, key, v, gp[str(k)]['mean_pages'][key]))
        extra[k] = {b: round(e2['gpms'][str(k)]['mean_pages'][b] - gp[str(k)]['mean_pages'][a], 3) for a, b in pairs}
        c.ok(all(0 < x <= 0.401 for x in extra[k].values()), 'GPMS: rule F5 costs between 0 and 0.4 page per request', extra[k])
    c.notes['GPMS surcharge of rule F5 (pages per request, E2 minus U0)'] = extra
    c.notes['configurations compared with U0'] = configs
    c.ok(configs >= (41 if QUICK else 44), 'all 44 configurations of U0 compared', configs)
    tree, path, xi = C.load_set('kmarket-hier')                 # and one configuration recomputed here
    reqs = C.requests(tree, xi, 500)
    u0 = json.loads((U0 / 'evidence' / 'p1b_select_and_fanout_groupA.json').read_text(encoding='utf-8'))['sets']['kmarket-hier']
    for k in (2, 16):
        e = C.Engine(tree, xi, k, 'ii')
        for strat, key in (('S0', 's0'), ('S1', 's1'), ('S2', 's2')):
            mean = sum(S.prove(e, r, strat)[2].pages for r in reqs) / len(reqs)
            c.ok(abs(mean - u0[str(k)]['mean_pages'][key]) < 0.0006, f'K-Market k = {k}: {strat} recomputed = U0', mean)


# ------------------------------------------------------------------ T12
@test('T12', 'result files and golden vectors')
def t12(c):
    e1 = json.loads((RESULTS / 'u1_e1_engine_and_obligation_parity.json').read_text(encoding='utf-8'))
    tot = e1['summary']
    for kind in ('balana', 'authzforce'):
        c.ok(tot[f'{kind}_decision_mismatches'] == 0 and tot[f'{kind}_obligation_mismatches'] == 0,
             f'E1: {kind} matches its profile on every request', {k: v for k, v in tot.items() if 'mismatch' in k})
        c.ok(tot[f'{kind}_decision_ok'] == tot[f'{kind}_requests'] > 20000, f'E1: {kind} request count', tot[f'{kind}_requests'])
    ch = tot['cert_hier']
    c.ok(ch['decision_ok'] == ch['obligation_ok'] == ch['certificate_accepted'] == ch['runs'] > 0, 'E1: Cert-Hier runs all correct', ch)
    c.ok(not tot['mismatch_examples'], 'E1: no mismatch example recorded', tot['mismatch_examples'][:2])
    c.ok(not e1['meta']['quick'], 'E1: the stored file comes from a full run')
    c.ok(tot['balana_sealed_exact_balana_agrees'] == tot['balana_sealed_exact_balana_compared'], 'E1: port = sealed M1 function')
    c.notes['E1 summary'] = {k: v for k, v in tot.items() if k != 'mismatch_examples'}
    e10 = json.loads((RESULTS / 'u1_e10_obligations_and_suppression.json').read_text(encoding='utf-8'))['summary']
    c.ok(e10['unexpected'] == 0 and e10['invalid_rejected'] == e10['invalid_claims'] > 0, 'E10: every invalid claim rejected', e10)
    c.ok(e10['honest_accepted'][0] == e10['honest_accepted'][1], 'E10: every honest certificate accepted')
    e3 = json.loads((RESULTS / 'u1_e3_complexity_stress.json').read_text(encoding='utf-8'))
    c.ok(all((r['semantic_certificate_within_K'] is not None) == r['formula_true'] for r in e3['qsat2']), 'E3: QSAT rows consistent')
    vc = [r for r in e3['vertex_cover'] if 'tau' in r and 'index_pages_needed' in r]
    c.ok(len(vc) >= 10 and all(r['OPT_abs'] == r['index_pages_needed'] + r['tau'] for r in vc),
         'E3: optimum = index pages + vertex cover number on every stored row', len(vc))
    c.ok(all(r['E'] == ['D'] and r['V_all_pages_open_no_key_read'] != ['D'] for r in e3['exact_stop']),
         'E3: exactly decided, abstractly undecided, on every unsatisfiable instance')
    c.ok(all(r['pages_exact_oracle'] == 2 and r['cert_hier_S1_pages'] == r['atoms'] + 2 and r['OPT_abs'] in (None, r['atoms'] + 2)
             for r in e3['linear_loss']), 'E3: the loss grows with n (2 pages against n + 2)')
    import export_golden_vectors as GV
    text = (RESULTS / 'u1_golden_vectors.json').read_text(encoding='utf-8')
    c.ok(GV.dumps(GV.build()) == text, 'golden vectors: regenerated file is identical')
    gv = json.loads(text)
    for name, row in gv['folds'].items():
        for seq, want in row['combined']:
            kids = [tuple(x) for x in seq] if name == 'OOA' else seq
            c.ok(comb(name, kids) == want, 'golden vectors: combined values')
    for entry in gv['certificates']:
        cert = dict(entry['certificate'])
        cert['pages'] = [p.encode('utf-8') for p in cert['pages']]
        cert['support'] = {k: v.encode('utf-8') for k, v in cert['support'].items()}
        view = {k: tuple(A.dec(v) for v in vs) for k, vs in entry['request_view'].items()}
        c.ok(A.verify(cert, entry['manifest'], view)[0], 'golden vectors: stored certificates verify from the file alone')
        c.ok(all(not f['accepted'] for f in entry['forged']), 'golden vectors: stored forgeries are rejected')


# ------------------------------------------------------------------ T13
@test('T13', 'hygiene and seal')
def t13(c):
    project = HERE.parent
    for p in sorted(HERE.rglob('*.py')):
        if 'work' in p.relative_to(HERE).parts:
            continue
        first = p.read_text(encoding='utf-8').split('\n', 1)[0]
        c.ok(first.startswith('import sys; sys.dont_write_bytecode = True'), 'script starts with the bytecode switch', p.name)
    caches = [str(p) for p in project.rglob('__pycache__')]
    c.ok(not caches, 'no __pycache__ under the journal project tree', caches[:3])
    banned = ('delve', 'underscore', 'pivotal', 'paramount', 'realm', 'tapestry', 'testament', 'crucial', 'vital',
              'comprehensive', 'meticulous', 'seamless', 'harness', 'leverage', 'utilize', 'utilise', 'facilitate',
              'foster', 'bolster', 'augment', 'synergy', 'holistic', 'multifaceted', 'intricate', 'nuanced',
              'shed light', 'pave the way', 'moreover', 'furthermore', 'additionally')
    theory = (HERE / 'U1_FORMAL_THEORY_AND_PROOFS.md').read_text(encoding='utf-8').lower()
    hits = [w for w in banned if w in theory]
    c.ok(not hits, 'theory file is free of the banned vocabulary', hits)
    proc = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', 'p0_seal_snapshot.py', 'compare',
                           '../evidence/seal_baseline_manifest.tsv'], cwd=U0 / 'probes', capture_output=True,
                          text=True, encoding='utf-8', errors='replace')
    lines = [ln.strip() for ln in proc.stdout.splitlines() if not ln.startswith('  existing')]
    tree_line = next((ln for ln in lines if ln.startswith('sealed tree:')), '')
    cache_line = next((ln for ln in lines if ln.startswith('__pycache__')), '')
    verdict = next((ln for ln in lines if 'SEAL_CHECK' in ln), proc.stderr[-300:])
    c.ok(verdict == 'SEAL_CHECK PASS', 'seal probe verdict', verdict)
    c.ok('files now=6505 base=6505 added=0 removed=0 changed=0' in tree_line, 'sealed tree: 6,505 of 6,505 files unchanged', tree_line)
    c.ok('created/modified since baseline=0' in cache_line, 'no __pycache__ created or modified since the baseline', cache_line)
    c.notes['seal'] = [tree_line, cache_line, verdict]


# ------------------------------------------------------------------ driver
def main():
    t0 = time.time()
    W.mkdir(parents=True, exist_ok=True)
    report, all_ok = [], True
    for tid, title, fn in TESTS:
        if ONLY and tid not in ONLY:
            continue
        c, t1 = Check(), time.time()
        try:
            fn(c)
            err = None
        except Exception as ex:                                    # a crash is a failure of the test
            import traceback
            err = traceback.format_exc()[-1500:]
            c.fail.append(['exception', repr(ex)])
        failed = sum(v for k, v in c.n.items() if k.startswith('FAILED ')) + (1 if err else 0)
        checks = sum(v for k, v in c.n.items() if not k.startswith('FAILED '))
        all_ok &= failed == 0
        row = {'id': tid, 'title': title, 'status': 'PASS' if failed == 0 else 'FAIL', 'checks': checks,
               'failed': failed, 'seconds': round(time.time() - t1, 1), 'counts': dict(c.n), 'notes': c.notes,
               'failures': c.fail}
        if err:
            row['traceback'] = err
        report.append(row)
        print(f"{tid} {row['status']:4s} {checks:>9,d} checks  {row['seconds']:>7.1f} s  {title}", flush=True)
        for what, detail in c.fail:
            print(f'      FAILED {what}: {detail}', flush=True)
        if err:
            print(err, flush=True)
    total = sum(r['checks'] for r in report)
    summary = {'all_pass': all_ok, 'tests': len(report), 'passed': sum(r['status'] == 'PASS' for r in report),
               'checks': total, 'quick': QUICK, 'seconds': round(time.time() - t0, 1)}
    if not ONLY:
        (RESULTS / 'u1_test_report.json').write_text(json.dumps({'summary': summary, 'tests': report}, indent=1,
                                                                ensure_ascii=False), encoding='utf-8')
    print(f"\n{'ALL PASS' if all_ok else 'FAILURES'}: {summary['passed']}/{summary['tests']} tests, {total:,d} checks, "
          f"{summary['seconds']} s")
    return 0 if all_ok else 1


if __name__ == '__main__':
    sys.exit(main())
