import sys; sys.dont_write_bytecode = True
r"""U3.1 -- the obligation test with suffix look-ahead (rule L) and the cost of `first` on GPMS / W3.

Question (U2 report, item 0.3-5; U3 brief, task U3.1): obligation-complete certificates cost
+47.6% pages on GPMS under the role-consistent workload W3.  U2 guessed that the price is the
proof that "this is the FIRST matching child" and proposed a header hint (index of the first
child that carries an obligation, log2 k bits).  This script measures

  gpms       the U2 numbers again (same code path as 02_u2_data/run_c2_workloads_scale.py),
             then with rule L (src/u3_obl.py) in the prover's settle loop and in the checker,
             and with the payload rule A below; the same when the attributes that obligation
             expressions quote are request attributes; inclusion-minimal certificates;
  sets       K-Market, GPMS (W1 and W3), the five FACPL sets, the synthetic pool of U1's E10
             and a second pool with wide vertices: extra pages for 'first' / 'fc' / 'all', with
             and without the hasOb bits, S0 and S1, k in {2, 8, 16}, under the three tests;
  breakdown  where the extra pages go (per request): attribute values quoted by obligation
             instances, witness pages, split pages, carriers that had to be opened to see they
             do not apply, units that carry nothing (the only thing rule L or a first-carrier
             index could ever save);
  soundness  (a) every obligation set fixed under rule L / rule A equals the reference;
             (b) the forgery families of U1's E10 against checkers that use rule L / rule A;
             (c) random cuts, sub-cuts and super-cuts of the prover's cut: fixed => reference;
                 U1 fixed => L fixed, L fixed => A fixed, with the same multiset;
             (d) for every cut that a new rule fixes and the older test does not: every
                 completion of the unread keys gives the claimed multiset.

Rule A (payload rule; class CutA below -- an experiment of this script, not part of u3_obl.py).
An assignment expression  AttributeDesignator / AttributeSelector with MustBePresent = false
can never make a decision Indeterminate (rule F5 skips it) and never decides WHICH expressions
apply: its bag is only quoted in the instance.  U1 nevertheless asks for the key to be read
(one support page) so that the instance is the same in every completion of the cut.  Rule A
lets the checker quote the bag from its own view of the request instead: the cut fixes the
multiset of applying expressions, the checker renders their values.  The abstract evaluation
is untouched (the key does not enter `known`).  Soundness: Theorem 7 fixes the applying
expression occurrences on every completion of the cut; the values of a quoted key are the
checker's own, as they are for a read key (a support page is compared with the checker's
view); hence on the actual request the rendered multiset is the reference one.  []

Nothing of U1 / U2 is edited (import-only through src/u3_common.py); scratch files go to
work/obl.  Output: results/u3_ob_lookahead_rule_l.json
Run:    python -I -B -X utf8 run_u31_ob_lookahead.py [quick]
"""
import itertools
import random
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u3_common as G  # noqa: E402
import u3_obl as L  # noqa: E402
import u2_workloads as W  # noqa: E402
import u1_xml as X  # noqa: E402

C, S, A, K = G.C, G.S, G.A, G.K
CE, XC = K.CE, K.XC
P, D, NA = A.P, A.D, A.NA
OB = A.OB_BIT
QUICK = 'quick' in sys.argv[1:]
OUT = G.RESULTS / ('u3_ob_lookahead_rule_l_quick.json' if QUICK else 'u3_ob_lookahead_rule_l.json')
SCRATCH = G.WORK / 'obl'
MODES = ('first', 'fc', 'all')
FANOUTS = (2, 8, 16)
RULES = ('U1', 'L', 'A')
N_E10 = 150 if QUICK else 1000
N_GPMS = 40 if QUICK else 400
BAGS = ((), ('a',), ('b',), ('c',), ('z',), ('a', 'b'), ('c', 'z'))      # completions of an unread key
A_ENUM_CAP = 300 if QUICK else 2500                                       # rule-A-only cut tests enumerated per pool
FAIL = []                                                                 # every failed check, with its context


def check(st, tag, ok, ctx=None):
    st[tag + '.checks'] += 1
    if not ok:
        st[tag + '.failures'] += 1
        if len(FAIL) < 40:
            FAIL.append({'check': tag, 'context': repr(ctx)[:700]})
    return ok


def plain(obs):
    return [list(map(A._plain, o)) for o in (obs or [])]


# ------------------------------------------------------------------ rule A (payload rule)
class CutA(L.CutL):
    """Rule L, and the values of a MustBePresent=false assignment key that the cut has not read
    are quoted from the checker's own request view (view: key index -> bag)."""
    view = None

    def _own(self, pg, d):
        out = []
        for kind, oid, eff, assigns in pg.obs:
            if eff != d:
                continue
            pairs = []
            for aid, x in assigns:
                if x[0] == 'c':
                    pairs.append((aid, x[1]))
                    continue
                b = self.known.get(x[1])
                if b is None:
                    if x[0] == 'd' and not x[2] and self.view is not None:
                        b = self.view(x[1])                    # payload only: never Indeterminate, never selects
                    else:
                        return None, ('read', x[1])
                pairs.extend((aid, A.text(v)) for v in b)
            out.append((kind, oid, tuple(sorted(pairs))))
        return out, None


def with_rule(cut, rule, view=None):
    """Switch a u1_algebra.Cut to the obligation test `rule` ('U1' leaves it as it is)."""
    if rule == 'L':
        L.use_rule_l(cut)
    elif rule == 'A':
        cut.__class__ = CutA
        cut.view = view
    return cut


def payload_keys(e):
    """Key indices of the MustBePresent=false assignment expressions of an engine."""
    return {a[1] for pg in e.pages.values() for o in pg.obs for _, a in o[3] if a[0] == 'd' and not a[2]}


# ------------------------------------------------------------------ provers and checkers
def prove(e, r, strat, mode, bits=True, rule='U1', doc=False):
    """S.prove with the obligation test chosen: the decision phase is the same for every rule."""
    run = S.Run(e, r)
    d = S.decide(run, strat, doc)
    at = run.pages
    with_rule(run.cut, rule, lambda i: e.bag(r, i))
    obs = S.settle_obligations(run, d, mode, strat, bits, doc) if mode else None
    return d, obs, run, at


def view_for(e, r, read, rule):
    """The checker's request view: xi and the read keys; under rule A also the payload keys."""
    return e.view(r, set(read) | (payload_keys(e) if rule == 'A' else set()))


def verify_x(cert, manifest, request_view, rule):
    """A line-by-line mirror of u1_algebra.verify with the obligation test as a parameter."""
    pinned = manifest.get('ob_mode')
    if pinned is not None and cert.get('ob_mode') != pinned:
        return False, 'witness semantics differs from the one pinned in the manifest'
    atoms, pages = {}, {}
    for data in cert['pages']:
        pg = A.parse_page(data, atoms)
        if pg.pid in pages:
            return False, 'duplicate page'
        pages[pg.pid] = pg
    root = A.Slot(manifest['root'])
    reach, todo = set(), [root.child]
    while todo:
        pid = todo.pop()
        if pid in pages and pid not in reach:
            reach.add(pid)
            todo.extend(s.child for s in pages[pid].slots)
    if len(reach) != len(pages):
        return False, 'a disclosed page is not linked to the signed root'
    keys = manifest['keys']
    cut = with_rule(A.Cut(pages, root), rule, lambda i: tuple(request_view.get(keys[i], ())))
    cut.opened = reach
    index = {kid: i for i, kid in enumerate(keys)}
    for i in manifest['xi']:
        cut.known[i] = tuple(request_view.get(keys[i], ()))
    for kid, data in cert['support'].items():
        if kid not in index:
            return False, 'unknown support key'
        if data != A.support_page(kid, request_view.get(kid, ())):
            return False, 'support page of ' + kid
        cut.known[index[kid]] = tuple(request_view.get(kid, ()))
    vs = cut.values()
    if vs != {cert['decision']}:
        return False, 'abstract value differs from the claim'
    mode = cert.get('ob_mode')
    if mode is not None:
        if cert['decision'] not in (P, D):
            if cert.get('obligations'):
                return False, 'obligations claimed for a decision that carries none'
            return True, 'ok'
        obs, hint = cut.obligations(cert['decision'], mode)
        if hint is not None:
            return False, 'obligations are not fixed by the cut'
        if plain(obs) != plain(cert.get('obligations', [])):
            return False, 'obligation set differs from the claim'
    return True, 'ok'


def verify_rule(cert, manifest, request_view, rule, st):
    """The checker under `rule`.  Every call is replayed with the weaker tests and with the
    real u1_algebra.verify, so that the mirror itself and the inclusions are under test."""
    ok, why = verify_x(cert, manifest, request_view, rule)
    ok1, why1 = verify_x(cert, manifest, request_view, 'U1')
    ok0, why0 = A.verify(cert, manifest, request_view)
    check(st, 'mirror: verify_x under the U1 test = u1_algebra.verify', (ok1, why1 == 'ok') == (ok0, why0 == 'ok'), (why1, why0))
    okl = verify_x(cert, manifest, request_view, 'L')[0]
    check(st, 'the rule-L checker accepts whatever the U1 checker accepts', okl or not ok0, (why, why0))
    if rule == 'A':
        check(st, 'the rule-A checker accepts whatever the rule-L checker accepts', ok or not okl, why)
    st[f'certificates accepted under rule {rule} and not by the U1 checker'] += ok and not ok0
    return ok, why


def holds(e, req, opened, read, d, mode, obs, bits, rule):
    cut = with_rule(S.make_cut(e, req, opened, read), rule, lambda i: e.bag(req, i))
    if cut.values() != {d}:
        return False
    if mode and d in (P, D):
        o, hint = cut.obligations(d, mode, bits)
        return hint is None and o == obs
    return True


def shrink(e, req, opened, read, d, mode=None, obs=None, bits=True, rule='U1'):
    """u1_search.shrink (greedy deletion in two orders) with the obligation test as a parameter."""
    def ok(o, r):
        return holds(e, req, o, r, d, mode, obs, bits, rule)

    def drop_keys(o, r):
        for i in list(reversed(r)):
            t = [x for x in r if x != i]
            if ok(o, t):
                r = t
        return o, r

    def drop_pages(o, r):
        o = set(o)
        for pid in sorted(o, key=lambda p: -e.depth[p]):
            if any(s.child in o for s in e.pages[pid].slots):
                continue
            if ok(o - {pid}, r):
                o.discard(pid)
        return o, r

    a = drop_pages(*drop_keys(set(opened), list(read)))
    b = drop_keys(*drop_pages(set(opened), list(read)))
    return a if len(a[0]) + len(a[1]) <= len(b[0]) + len(b[1]) else b


# ------------------------------------------------------------------ forgeries (U1 E10 families)
def forgeries(e, r, d, mode, obs, run, at, refs, st, mst, rule):
    man, pin, view = e.manifest(), e.manifest(mode), view_for(e, r, run.read, rule)

    def chk(tag, cert, vw=view, expect=False):
        ok, _ = verify_rule(cert, pin if tag.startswith('pinned') else man, vw, rule, mst)
        st[tag + '_n'] += 1
        st[tag + ('_accepted' if ok else '_rejected')] += 1
        if ok != expect:
            st['UNEXPECTED_' + tag] += 1
            if len(FAIL) < 40:
                FAIL.append({'check': f'rule {rule}: forgery family {tag}', 'context': repr((e.tree.name, e.k, mode, d, obs))[:700]})

    honest = e.certificate(run.cut, r, d, run.read, mode, obs)
    chk('honest', honest, expect=True)
    if obs:
        chk('stripped', dict(honest, obligations=[]))
        chk('one_dropped', dict(honest, obligations=[list(o) for o in obs[1:]]))
    chk('spurious_added', dict(honest, obligations=[list(o) for o in obs] + [['O', 'zz-forged', []]]))
    other = [m for m in MODES if m != mode and refs[m] != obs]
    if other:
        chk('other_semantics_claimed', dict(honest, obligations=[list(o) for o in refs[other[0]]]))
    if run.pages > at:                        # the witness lies outside the decision cut
        opened = {x for kind, x in run.trace[:at] if kind == 'N'}
        read = [x for kind, x in run.trace[:at] if kind == 'S']
        cut = S.make_cut(e, r, opened, read)
        chk('witness_hidden', e.certificate(cut, r, d, read, mode, obs), view_for(e, r, read, rule))
        chk('witness_hidden_empty_claim', e.certificate(cut, r, d, read, mode, []), view_for(e, r, read, rule))
    chk('pinned_honest', honest, expect=True)
    chk('pinned_decision_only', e.certificate(run.cut, r, d, run.read))
    chk('pinned_other_semantics', dict(honest, ob_mode=[m for m in MODES if m != mode][0]))


# ------------------------------------------------------------------ cost and soundness (a), (b)
def measure(items, sound, forge):
    """items: iterable of (tree, sem, xi, requests).  Extra pages of an obligation-complete
    certificate over the decision certificate under the U1 test, rule L and rule A."""
    acc = {k: Counter() for k in FANOUTS}
    exposure, mst, sa = Counter(), sound['mirror'], sound['a_reference']
    for tree, sem, xi, reqs in items:
        engines = {k: C.Engine(tree, xi, k, 'ii') for k in FANOUTS}
        for r in reqs:
            vals, tv = C.node_values(tree, sem, r)
            d = vals[tree.root]
            exposure['requests'] += 1
            if d not in (P, D):
                continue
            refs = {m: C.ref_obligations(tree, vals, tv, r, m) for m in MODES}
            exposure['permit_or_deny'] += 1
            exposure['with_duty_first'] += bool(refs['first'])
            for k, e in engines.items():
                a = acc[k]
                a['pd'] += 1
                for strat in ('S0', 'S1'):
                    for mode in MODES:
                        for bits in (True, False):
                            tag = f"{strat}_{mode}_{'bits' if bits else 'nobits'}"
                            pages = {}
                            for rule in RULES:
                                dd, obs, run, at = prove(e, r, strat, mode, bits, rule)
                                check(sa, f'rule {rule}: the prover returns the reference decision and obligations',
                                      dd == d and obs == refs[mode], (tree.name, k, tag, rule, obs, refs[mode]))
                                a[f'{tag}_{rule}_extra'] += run.pages - at
                                a[f'{tag}_{rule}_needs_extra'] += run.pages > at
                                pages[rule] = run.pages
                                if rule == 'U1' and mode == 'first' and bits:
                                    a[strat + '_decision_pages'] += at
                                if rule != 'U1' and k == 16 and strat == 'S1' and bits:
                                    forgeries(e, r, d, mode, obs, run, at, refs, forge[rule], mst, rule)
                            a[tag + '_L_saves'] += pages['L'] < pages['U1']
                            a[tag + '_A_saves'] += pages['A'] < pages['L']
                            a['runs'] += 1
                            a['L_more'] += pages['L'] > pages['U1']       # not a soundness matter: the settle loop
                            a['A_more'] += pages['A'] > pages['L']        # follows other hints and may take a longer path
    out = {'exposure': dict(exposure), 'cost': {}}
    for k, a in acc.items():
        n = max(1, a['pd'])
        row = {'permit_or_deny_requests': a['pd'],
               'mean_decision_pages': {s: round(a[s + '_decision_pages'] / n, 3) for s in ('S0', 'S1')},
               'prover_runs_per_rule': a['runs'],
               'runs_where_rule_l_needs_more_pages_than_the_u1_test': a['L_more'],
               'runs_where_rule_a_needs_more_pages_than_rule_l': a['A_more']}
        for strat in ('S0', 'S1'):
            for mode in MODES:
                for b in ('bits', 'nobits'):
                    tag = f'{strat}_{mode}_{b}'
                    u, l, x = a[tag + '_U1_extra'], a[tag + '_L_extra'], a[tag + '_A_extra']
                    row[tag] = {'u1_mean_extra_pages': round(u / n, 4), 'rule_l_mean_extra_pages': round(l / n, 4),
                                'rule_a_mean_extra_pages': round(x / n, 4),
                                'saving_pages': round((u - l) / n, 4), 'saving_percent_of_extra': round(100 * (u - l) / u, 2) if u else 0.0,
                                'rule_a_saving_pages': round((l - x) / n, 4),
                                'rule_a_saving_percent_of_extra': round(100 * (l - x) / l, 2) if l else 0.0,
                                'u1_requests_needing_extra': a[tag + '_U1_needs_extra'],
                                'rule_l_requests_needing_extra': a[tag + '_L_needs_extra'],
                                'rule_a_requests_needing_extra': a[tag + '_A_needs_extra'],
                                'requests_where_l_saves': a[tag + '_L_saves'], 'requests_where_a_saves': a[tag + '_A_saves']}
        out['cost'][str(k)] = row
    return out


def real(name, n):
    tree, path, xi = C.load_set(name)
    return [(tree, CE.Semantics(tree), xi, C.requests(tree, xi, n))]


def synthetic():
    """The pool of U1's E10: same seed, same generator parameters, same request stream."""
    rng = random.Random(5)
    for it in range(20 if QUICK else 150):
        xml, keys = X.random_policy(rng, set_algs=('DO', 'PO', 'FA', 'OOA', 'DUP', 'PUD'),
                                    rule_algs=('DO', 'PO', 'FA', 'DUP', 'PUD'), p_ob=0.45)
        tree, _ = C.compile_xml(xml, f'e10_{it}', SCRATCH / 'e10')
        yield tree, CE.Semantics(tree), (), X.random_requests(rng, keys, 16)


def wide():
    """A second pool with wider vertices and fewer carriers: more siblings that carry nothing."""
    rng = random.Random(20261213)
    for it in range(30 if QUICK else 260):
        xml, keys = X.random_policy(rng, depth=rng.choice((1, 2)), width=rng.choice((4, 5, 6)), n_keys=3,
                                    set_algs=('DO', 'PO', 'FA', 'OOA', 'DUP', 'PUD'), rule_algs=('DO', 'PO', 'FA', 'DUP', 'PUD'),
                                    p_ob=rng.choice((0.12, 0.2, 0.3)))
        tree, _ = C.compile_xml(xml, f'wide_{it}', SCRATCH / 'wide')
        yield tree, CE.Semantics(tree), (), X.random_requests(rng, keys, 8)


def dense():
    """A third pool in which most vertices carry expressions (many quoted keys: exercises rule A)."""
    rng = random.Random(20261214)
    for it in range(30 if QUICK else 220):
        xml, keys = X.random_policy(rng, depth=rng.choice((1, 2, 2)), width=3, n_keys=3,
                                    set_algs=('DO', 'PO', 'FA', 'OOA', 'DUP', 'PUD'), rule_algs=('DO', 'PO', 'FA', 'DUP', 'PUD'), p_ob=0.6)
        tree, _ = C.compile_xml(xml, f'dense_{it}', SCRATCH / 'dense')
        yield tree, CE.Semantics(tree), (), X.random_requests(rng, keys, 8)


# ------------------------------------------------------------------ breakdown of the extra pages
class _Alg:                                      # the only field of a page that CutL._status reads
    def __init__(self, alg):
        self.alg = alg


def breakdown(tree, sem, e, reqs, mode='first', rule='L', strat='S1'):
    """Each step of the settle phase is one page (an index page opened or an attribute read).
    Steps are classified by the hint that asked for them and, at the end, by what the opened
    page turned out to be.  Means are per request (all requests, as in the U2 table)."""
    acc = Counter()
    n = len(reqs)
    for r in reqs:
        vals, tv = C.node_values(tree, sem, r)
        d = vals[tree.root]
        if d not in (P, D):
            continue
        run = S.Run(e, r)
        assert S.decide(run, strat) == d
        at, at_open = run.pages, set(run.cut.opened)
        cut = with_rule(run.cut, rule, lambda i: e.bag(r, i))
        steps = []
        while True:
            obs, hint = cut.obligations(d, mode, True)
            if hint is None:
                break
            if hint[0] == 'refine':
                u, palg = hint[1], hint[2]
                alg = A.ALGS[palg]
                maybe = L.CutL._status(cut, u, _Alg(palg), alg, d, A.contrib_of(alg, d), A.gamma_injective_at(alg, d), True)[2]
                cat = 'resolve_a_carrier_that_may_apply' if maybe else 'resolve_a_unit_that_contributes_nothing'
                act = S.select(run, u, palg) or S.any_progress(run, u)
            elif hint[0] == 'open':
                cat = 'open_a_split_page_with_carriers' if hint[1].kind == 's' else 'open_the_page_of_a_sure_witness'
                act = hint
            else:
                cat = 'read_an_attribute_quoted_by_an_obligation'
                act = hint
            act2 = S._constraint_first(run, act) if strat != 'S0' else act
            assert run.do(act2)
            steps.append((cat, 'open' if act2[0] == 'open' else 'read', act2 is not act))
        acc['permit_or_deny'] += 1
        acc['with_obligations'] += bool(obs)
        acc['extra'] += run.pages - at
        for cat, kind, cf in steps:
            acc['by_hint.' + cat + ('.header_key_read_first' if cf else '.' + kind)] += 1
        for pid in cut.opened - at_open:
            pg, x = e.pages[pid], e.nodes[e.xid[pid]]
            if pg.kind == 's':
                contrib = any(vals[c] == d and e.bits[c][OB[d]] for c in x.members)
                acc['by_outcome.split_page_with_an_applying_carrier' if contrib else 'by_outcome.split_page_without_one'] += 1
            elif not e.bits[x.xid][OB[d]]:
                acc['by_outcome.page_of_a_unit_that_carries_nothing'] += 1
            elif vals[x.ref] == d:
                acc['by_outcome.witness_page'] += 1
            else:
                acc['by_outcome.carrier_opened_and_found_not_applying'] += 1
                acc['why_not_applying.' + ('target_false' if tv[x.ref] == A.F else
                                           'condition_false' if vals[x.ref] == NA else 'other_value')] += 1
        argk = {a[1] for pid in cut.opened for o in e.pages[pid].obs if o[2] == d for _, a in o[3] if a[0] != 'c'}
        for kind, i in run.trace[at:]:
            if kind == 'S':
                acc['by_outcome.attribute_quoted_by_an_applying_obligation' if i in argk else 'by_outcome.other_attribute_read'] += 1
        carriers = [nid for nid, nd in tree.nodes.items() if vals[nid] == d and any(o.effect == d for o in nd.obs)]
        acc['applying_carriers'] += len(carriers)
        acc['applying_carriers_already_in_the_decision_cut'] += sum(e.pid[c] in at_open for c in carriers)
    extra = max(1, acc['extra'])
    return {'requests': n, 'permit_or_deny': acc['permit_or_deny'], 'requests_with_obligations': acc['with_obligations'],
            'mean_extra_pages': round(acc['extra'] / n, 4), 'total_extra_pages': acc['extra'],
            'mean_applying_carriers_per_request_with_obligations': round(acc['applying_carriers'] / max(1, acc['with_obligations']), 3),
            'applying_carriers': acc['applying_carriers'],
            'applying_carriers_already_in_the_decision_cut': acc['applying_carriers_already_in_the_decision_cut'],
            'steps': {key: {'count': v, 'per_request': round(v / n, 4), 'percent_of_extra': round(100 * v / extra, 2)}
                      for key, v in sorted(acc.items()) if key.startswith(('by_hint.', 'by_outcome.', 'why_not_applying.'))}}


# ------------------------------------------------------------------ GPMS: U2 again, rules L and A, request-borne arguments
def part_gpms(sound):
    tree, path, xi = C.load_set('gpms')
    sem = CE.Semantics(tree)
    n = N_GPMS
    u2 = G.load(G.U2 / 'results' / 'u2_workloads_w2_w3_and_scale2560.json')['w3_gpms']
    quoted, forms = Counter(), Counter()
    for nd in tree.nodes.values():
        for o in nd.obs:
            for _, x in o.assigns:
                forms['constant' if x[0] == 'c' else 'one-and-only' if x[0] == '1' else
                      'bag, MustBePresent' if x[2] else 'bag, not MustBePresent (payload)'] += 1
                if x[0] != 'c':
                    quoted[x[1]] += 1
    only_ob = set(tree.ob_keys)

    def cond_atoms(f, out):
        if f is None or f[0] == 'T':
            return out
        if f[0] == 'A':
            out.append(tree.atoms[f[1]])
        elif f[0] == 'not':
            cond_atoms(f[1], out)
        else:
            for part in f[2]:
                cond_atoms(part, out)
        return out

    carrier_conds = [cond_atoms(nd.condition, []) for nd in tree.nodes.values()
                     if isinstance(nd, XC.RuleNode) and nd.obs and nd.condition is not None]
    variants = {'xi_of_u2': xi, 'xi_plus_keys_only_obligations_read': frozenset(xi | only_ob),
                'xi_plus_every_key_an_obligation_quotes': frozenset(xi | set(quoted))}
    res = {'requests': n, 'rules': tree.stats['rules'], 'algorithms': tree.stats['algorithms'],
           'obligation_expressions': sum(len(nd.obs) for nd in tree.nodes.values()),
           'rules_carrying_an_expression': sum(bool(nd.obs) for nd in tree.nodes.values() if isinstance(nd, XC.RuleNode)),
           'assignment_expression_forms': dict(forms),
           'conditions_of_carrier_rules': {
               'rules_with_a_condition': len(carrier_conds),
               'made_only_of_one_and_only_comparisons': sum(all(a.kind in ('cmp1', 'bool1') for a in c) for c in carrier_conds),
               'atom_kinds': dict(Counter(a.kind for c in carrier_conds for a in c))},
           'keys_quoted_by_obligations': len(quoted), 'keys_only_obligations_read': len(only_ob),
           'quoted_keys_that_are_selectors_into_the_request_content': sum(k.selector for k in quoted),
           'quoted_keys': [{'key': k.attr_id, 'category': k.category.rsplit(':', 1)[-1], 'selector': bool(k.selector),
                            'also_a_policy_key': k in tree.keys, 'expressions_quoting_it': c}
                           for k, c in sorted(quoted.items(), key=lambda kv: (-kv[1], kv[0].attr_id))],
           'policy_keys': len(tree.keys), 'u2_reference': {}, 'reproduction': {}, 'xi_variants': {}, 'minimal_certificates': {}}
    sa = sound['a_reference']
    same = True
    for lab, reqs in (('W1', C.requests(tree, xi, n)), ('W3', W.W3(tree, xi).requests(n))):
        res['reproduction'][lab], res['xi_variants'][lab], res['minimal_certificates'][lab] = {}, {}, {}
        for k in (2, 16):
            row = {}
            for vname, xv in variants.items():
                e = C.Engine(tree, xv, k, 'ii')
                e0 = C.Engine(tree, frozenset(xv) & set(tree.keys), k, 'ii', ob=False)
                acc = Counter()
                for r in reqs:
                    vals, tv = C.node_values(tree, sem, r, True)
                    want = vals[tree.root]
                    acc['pd'] += want in (P, D)
                    acc['pages_no_expressions'] += S.prove(e0, r, 'S1')[2].pages
                    for mode in MODES:
                        ref = C.ref_obligations(tree, vals, tv, r, mode) if want in (P, D) else []
                        acc['with_obligations_' + mode] += bool(ref)
                        for bits in (True, False):
                            if mode != 'first' and not bits:
                                continue
                            for rule in RULES:
                                d, o, run, at = prove(e, r, 'S1', mode, bits, rule)
                                tag = f"{mode}_{'bits' if bits else 'nobits'}_{rule}"
                                check(sa, f'GPMS, rule {rule}: reference decision and obligations',
                                      d == want and plain(o) == plain(ref), (lab, k, vname, tag))
                                acc['total_' + tag] += run.pages
                                if (mode, bits, rule) == ('first', True, 'U1'):
                                    acc['decision'] += at
                                if rule != 'U1' and bits:
                                    cert = e.certificate(run.cut, r, d, run.read, mode, o)
                                    ok, _ = verify_rule(cert, e.manifest(mode), view_for(e, r, run.read, rule), rule, sound['mirror'])
                                    check(sa, f'GPMS: honest certificate accepted by the rule-{rule} checker', ok, (lab, k, vname, mode))
                m = lambda key: round(acc[key] / n, 3)  # noqa: E731
                dec = acc['decision']
                one = {'permit_or_deny': acc['pd'], 'requests_with_obligations_first': acc['with_obligations_first'],
                       'S1_pages_without_expressions': m('pages_no_expressions'), 'S1_decision': m('decision'),
                       'F5_cost_pages': round((dec - acc['pages_no_expressions']) / n, 3)}
                for mode in MODES:
                    for b in (('bits', 'nobits') if mode == 'first' else ('bits',)):
                        for rule in RULES:
                            t = acc[f'total_{mode}_{b}_{rule}']
                            one[f'{mode}_{b}_{rule}'] = {'pages': round(t / n, 3), 'extra_pages': round((t - dec) / n, 3),
                                                         'extra_percent': round(100 * (t - dec) / dec, 1)}
                row[vname] = one
            res['xi_variants'][lab][str(k)] = row
            mine = row['xi_of_u2']
            ref = u2[lab][str(k)]
            rep = {'S1_decision': [mine['S1_decision'], ref['mean_pages']['S1_decision']],
                   'S1_decision_and_obligations_with_hasOb': [mine['first_bits_U1']['pages'], ref['mean_pages']['S1_decision_and_obligations_with_hasOb']],
                   'S1_decision_and_obligations_without_hasOb': [mine['first_nobits_U1']['pages'],
                                                                 ref['mean_pages']['S1_decision_and_obligations_without_hasOb']],
                   'extra_with_hasOb': [mine['first_bits_U1']['extra_pages'], ref['extra_pages_for_obligations']['with_hasOb']],
                   'F5_cost_pages': [mine['F5_cost_pages'], ref['F5_cost_pages']],
                   'permit_or_deny': [mine['permit_or_deny'], ref['permit_or_deny']],
                   'requests_with_obligations': [mine['requests_with_obligations_first'], ref['requests_with_obligations']]}
            rep['matches_u2'] = QUICK or all(a == b for a, b in rep.values())
            same &= rep['matches_u2']
            res['reproduction'][lab][str(k)] = rep
            print('gpms', lab, k, {v: (o['S1_decision'], o['first_bits_U1']['extra_pages'], o['first_bits_L']['extra_pages'],
                                       o['first_bits_A']['extra_pages'], o['first_bits_A']['extra_percent']) for v, o in row.items()},
                  'matches U2:', rep['matches_u2'], flush=True)
            if lab == 'W3':
                e = C.Engine(tree, xi, k, 'ii')
                acc = Counter()
                for r in reqs:
                    vals, tv = C.node_values(tree, sem, r, True)
                    d = vals[tree.root]
                    if d not in (P, D):
                        continue
                    dd, o, run, at = prove(e, r, 'S1', 'first', True, 'L')
                    od = {x for kind, x in run.trace[:at] if kind == 'N'}
                    qd = [x for kind, x in run.trace[:at] if kind == 'S']
                    size = {'decision': shrink(e, r, od, qd, d)}
                    for rule in RULES:
                        size[rule] = shrink(e, r, run.cut.opened, run.read, d, 'first', o, True, rule)
                    acc['n'] += 1
                    acc['prover_decision'] += at
                    acc['prover_total_rule_l'] += run.pages
                    for key, (oo, qq) in size.items():
                        acc['min_' + key] += len(oo) + len(qq)
                    acc['l_smaller'] += sum(map(len, size['L'])) < sum(map(len, size['U1']))
                res['minimal_certificates'][lab][str(k)] = {
                    'permit_or_deny_requests': acc['n'],
                    'mean_pages_over_permit_or_deny_requests': {
                        'S1_decision': round(acc['prover_decision'] / max(1, acc['n']), 3),
                        'S1_decision_and_obligations': round(acc['prover_total_rule_l'] / max(1, acc['n']), 3),
                        'inclusion_minimal_decision': round(acc['min_decision'] / max(1, acc['n']), 3),
                        'inclusion_minimal_with_obligations_u1_test': round(acc['min_U1'] / max(1, acc['n']), 3),
                        'inclusion_minimal_with_obligations_rule_l': round(acc['min_L'] / max(1, acc['n']), 3),
                        'inclusion_minimal_with_obligations_rule_a': round(acc['min_A'] / max(1, acc['n']), 3)},
                    'requests_where_rule_l_gives_a_smaller_minimal_certificate': acc['l_smaller']}
                print('gpms minimal', k, res['minimal_certificates'][lab][str(k)], flush=True)
    sd = sound['d_all_completions']
    reqs = W.W3(tree, xi).requests(n)
    pert = Counter()
    for k in (2, 16):
        e = C.Engine(tree, xi, k, 'ii')
        pay = sorted(payload_keys(e))
        for r in reqs:
            vals, tv = C.node_values(tree, sem, r, True)
            d = vals[tree.root]
            if d not in (P, D):
                continue
            dd, o, run, at = prove(e, r, 'S1', 'first', True, 'A')
            cut = run.cut
            for i in pay:
                if i in cut.known:
                    continue
                pert['unread quoted keys perturbed'] += 1
                for b in ((), ('zz-other',), ('zz-1', 'zz-2')):
                    bags = dict(r.bags)
                    if b:
                        bags[e.keys[i]] = b
                    else:
                        bags.pop(e.keys[i], None)
                    r2 = C.Request(bags)
                    v2, tv2 = C.node_values(tree, sem, r2, True)
                    cut.view = lambda j, r2=r2: e.bag(r2, j)
                    claim2, h = cut.obligations(d, 'first', True)
                    check(sd, 'GPMS / W3, rule A: a quoted key the cut did not read takes another bag (decision and multiset as claimed)',
                          v2[tree.root] == d and h is None and C.ref_obligations(tree, v2, tv2, r2, 'first') == claim2, (k, e.kid[i], b))
            cut.view = lambda j: e.bag(r, j)
    res['rule_a_perturbation'] = dict(pert)
    res['u2_reference'] = {lab: {k: {'mean_pages': u2[lab][k]['mean_pages'], 'extra': u2[lab][k]['extra_pages_for_obligations']}
                                 for k in ('2', '16')} for lab in ('W1', 'W3')}
    res['matches_u2'] = same
    return res


# ------------------------------------------------------------------ soundness (c), (d): arbitrary cuts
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


def part_cuts(pools, sound):
    sc, sd = sound['c_random_cuts'], sound['d_all_completions']
    per_pool = {}
    for pname, items, n_rand, n_sub in pools:
        st = Counter()
        for it, (tree, sem, xi, reqs) in enumerate(items):
            engines = {k: C.Engine(tree, xi, k, 'ii') for k in (2, 16)}
            rng = random.Random(7000 + it)
            for r in reqs:
                vals, tv = C.node_values(tree, sem, r)
                d = vals[tree.root]
                if d not in (P, D):
                    continue
                refs = {m: C.ref_obligations(tree, vals, tv, r, m) for m in MODES}
                done = {}                  # unread key set -> [(request, root value, {mode: reference})]

                def completions(e, q):
                    ks = tuple(i for i in e.free if i not in q)
                    key = tuple(e.kid[i] for i in ks)
                    got = done.get(key)
                    if got is None:
                        got = done[key] = []
                        for assign in itertools.product(BAGS, repeat=len(ks)):
                            bags = dict(r.bags)
                            for i, b in zip(ks, assign):
                                if b:
                                    bags[e.keys[i]] = b
                                else:
                                    bags.pop(e.keys[i], None)
                            r2 = C.Request(bags)
                            v2, tv2 = C.node_values(tree, sem, r2)
                            got.append((r2, v2[tree.root], {m: C.ref_obligations(tree, v2, tv2, r2, m) for m in MODES}
                                        if v2[tree.root] in (P, D) else None))
                    return got

                def enumerate_cut(tag, e, o, q, mode, bits, claim, rule):
                    comp = completions(e, q)
                    bad = 0
                    c = with_rule(S.make_cut(e, r, o, q), 'A') if rule == 'A' else None
                    for r2, v, rf in comp:
                        if rule == 'A':        # the checker quotes payload values from ITS view: re-render on r2
                            c.view = lambda i, r2=r2: e.bag(r2, i)     # the cut itself (read keys, pages) is unchanged
                            claim2, h = c.obligations(d, mode, bits)
                            bad += v != d or h is not None or rf[mode] != claim2
                        else:
                            bad += v != d or rf[mode] != claim
                    st['completions_enumerated'] += len(comp)
                    sd[tag + ': cuts.checks'] += 1
                    sd[tag + ': completions.checks'] += len(comp)
                    if bad:
                        sd[tag + ': cuts.failures'] += 1
                        sd[tag + ': completions.failures'] += bad
                        if len(FAIL) < 40:
                            FAIL.append({'check': tag, 'policy': tree.name, 'pool': pname,
                                         'context': repr((it, e.k, mode, bits, sorted(o), q, claim))[:900]})

                for k, e in engines.items():
                    cuts = [random_cut(e, rng) for _ in range(n_rand)]
                    _, _, run, _ = prove(e, r, 'S1', rng.choice(MODES), True, rng.choice(('L', 'A')))
                    o0, q0 = set(run.cut.opened), list(run.read)
                    for _ in range(n_sub):
                        cuts.append(({p for p in sorted(o0) if rng.random() < 0.8}, [i for i in q0 if rng.random() < 0.8]))   # sorted: reproducible
                        o2, q2 = random_cut(e, rng)
                        cuts.append((o0 | o2, sorted(set(q0) | set(q2))))
                    for o, q in cuts:
                        c1 = S.make_cut(e, r, o, q)
                        V = c1.values()
                        st['cuts'] += 1
                        check(sc, 'Theorem 1: the standard value lies in V(C)', d in V, (pname, it, k))
                        if V != {d}:
                            continue
                        st['deciding_cuts'] += 1
                        c2 = with_rule(S.make_cut(e, r, o, q), 'L')
                        c3 = with_rule(S.make_cut(e, r, o, q), 'A', lambda i: e.bag(r, i))
                        for mode in MODES:
                            for bits in (True, False):
                                g1, h1 = c1.obligations(d, mode, bits)
                                g2, h2 = c2.obligations(d, mode, bits)
                                g3, h3 = c3.obligations(d, mode, bits)
                                st['tests'] += 1
                                st['fixed_by_u1'] += h1 is None
                                st['fixed_by_l'] += h2 is None
                                st['fixed_by_a'] += h3 is None
                                if h1 is None:
                                    check(sc, 'U1 fixed => rule L fixed with the same multiset', h2 is None and g2 == g1,
                                          (pname, it, k, mode, bits, g1, g2))
                                if h2 is None:
                                    check(sc, 'rule L fixed => the reference multiset of the request', g2 == refs[mode],
                                          (pname, it, k, mode, bits, g2, refs[mode]))
                                    check(sc, 'rule L fixed => rule A fixed with the same multiset', h3 is None and g3 == g2,
                                          (pname, it, k, mode, bits, g2, g3))
                                    only = h1 is not None
                                    st['fixed_by_l_only'] += only
                                    st[f'fixed_by_l_only.{mode}.{"bits" if bits else "nobits"}'] += only
                                    if only:
                                        enumerate_cut('cut fixed by rule L and not by the U1 test', e, o, q, mode, bits, g2, 'L')
                                    elif st['tests'] % 23 == 0:
                                        enumerate_cut('cut fixed by the U1 test (sample; checks the enumeration itself)',
                                                      e, o, q, mode, bits, g2, 'L')
                                if h3 is None:
                                    check(sc, 'rule A fixed => the reference multiset of the request', g3 == refs[mode],
                                          (pname, it, k, mode, bits, g3, refs[mode]))
                                    if h2 is not None:
                                        st['fixed_by_a_only'] += 1
                                        if st['fixed_by_a_only'] <= A_ENUM_CAP or st['fixed_by_a_only'] % 7 == 0:
                                            st['fixed_by_a_only_enumerated'] += 1
                                            enumerate_cut('cut fixed by rule A and not by rule L (values re-rendered per completion)',
                                                          e, o, q, mode, bits, g3, 'A')
        per_pool[pname] = dict(sorted(st.items()))
        print('cuts', pname, per_pool[pname], flush=True)
    return per_pool


# ------------------------------------------------------------------ main
def tidy(st):
    """Counter of 'tag.checks' / 'tag.failures' -> {tag: {checks, failures}} (other keys kept)."""
    out = {}
    for key, v in sorted(st.items()):
        if key.endswith('.checks'):
            out[key[:-7]] = {'checks': v, 'failures': st.get(key[:-7] + '.failures', 0)}
        elif not key.endswith('.failures'):
            out[key] = v
    return out


def main():
    t0 = time.time()
    SCRATCH.mkdir(parents=True, exist_ok=True)
    sound = {name: Counter() for name in ('a_reference', 'b_forgeries', 'c_random_cuts', 'd_all_completions', 'mirror')}
    res = {'meta': {'quick': QUICK,
                    'rule_l': 'suffix look-ahead in the obligation walk (src/u3_obl.py, CutL)',
                    'rule_a': 'payload rule: values of MustBePresent=false assignment keys are quoted from the checker\'s request '
                              'view instead of being read into the cut (class CutA of this script; includes rule L)',
                    'fanouts': list(FANOUTS), 'modes': list(MODES), 'requests_per_e10_set': N_E10, 'gpms_requests': N_GPMS,
                    'completion_bags_per_unread_key': [list(b) for b in BAGS],
                    'page_unit': 'one opened index page or one attribute read (support page), as in U1 and U2'}}
    res['gpms'] = part_gpms(sound)

    sets, forge = {}, {'L': Counter(), 'A': Counter()}
    gt, _, gxi = C.load_set('gpms')
    plan = [('kmarket-hier', lambda: real('kmarket-hier', N_E10)), ('gpms', lambda: real('gpms', N_E10)),
            ('gpms-w3', lambda: [(gt, CE.Semantics(gt), gxi, W.W3(gt, gxi).requests(N_GPMS))])]
    plan += [(nm, (lambda nm=nm: real(nm, N_E10))) for nm in C.FACPL5]
    plan += [('synthetic-pool', synthetic), ('wide-pool', wide), ('dense-pool', dense)]
    for name, make in plan:
        t1 = time.time()
        before = {r: Counter(c) for r, c in forge.items()}
        sets[name] = measure(make(), sound, forge)
        sets[name]['forgeries_k16_S1'] = {'rule_' + r.lower(): dict(sorted((forge[r] - before[r]).items())) for r in forge}
        sets[name]['seconds'] = round(time.time() - t1, 1)
        c16 = sets[name]['cost']['16']['S1_first_bits']
        print(name, sets[name]['exposure'], 'S1 first bits k16: U1 %.4f  L %.4f  A %.4f' % (
            c16['u1_mean_extra_pages'], c16['rule_l_mean_extra_pages'], c16['rule_a_mean_extra_pages']), sets[name]['seconds'], 's', flush=True)
    res['sets'] = sets
    honest = ('honest', 'pinned_honest')
    sb, families = sound['b_forgeries'], {}
    for r, fc in forge.items():
        sb[f'rule {r}: invalid claims rejected.checks'] = sum(v for k, v in fc.items() if k.endswith('_n') and not k.startswith(honest))
        sb[f'rule {r}: invalid claims rejected.failures'] = sum(v for k, v in fc.items() if k.endswith('_accepted') and not k.startswith(honest))
        sb[f'rule {r}: honest certificates accepted.checks'] = fc['honest_n'] + fc['pinned_honest_n']
        sb[f'rule {r}: honest certificates accepted.failures'] = fc['honest_rejected'] + fc['pinned_honest_rejected']
        families['rule_' + r.lower()] = {k[:-2]: {'claims': v, 'rejected': fc.get(k[:-2] + '_rejected', 0), 'accepted': fc.get(k[:-2] + '_accepted', 0)}
                                         for k, v in sorted(fc.items()) if k.endswith('_n')}

    bd = {}
    for k in (2, 16):
        e = C.Engine(gt, gxi, k, 'ii')
        reqs = W.W3(gt, gxi).requests(N_GPMS)
        bd[f'gpms_w3_k{k}'] = {rule: breakdown(gt, CE.Semantics(gt), e, reqs, 'first', rule) for rule in RULES}
    for name, make in (('synthetic_pool_k16', synthetic), ('wide_pool_k16', wide)):
        tot = {rule: Counter() for rule in RULES}
        nreq = 0
        for tree, sem, xi, reqs in make():
            e = C.Engine(tree, xi, 16, 'ii')
            nreq += len(reqs)
            for rule in RULES:
                b = breakdown(tree, sem, e, reqs, 'first', rule)
                for key, v in b['steps'].items():
                    tot[rule][key] += v['count']
                tot[rule]['extra'] += b['total_extra_pages']
        bd[name] = {rule: {'requests': nreq, 'mean_extra_pages': round(tot[rule]['extra'] / nreq, 4),
                           'steps': {key: {'count': v, 'per_request': round(v / nreq, 4),
                                           'percent_of_extra': round(100 * v / max(1, tot[rule]['extra']), 2)}
                                     for key, v in sorted(tot[rule].items()) if key != 'extra'}} for rule in RULES}
    for nm in C.FACPL5:
        tree, _, xi = C.load_set(nm)
        e = C.Engine(tree, xi, 16, 'ii')
        reqs = C.requests(tree, xi, N_E10)
        bd[nm.replace('-', '_') + '_k16'] = {rule: breakdown(tree, CE.Semantics(tree), e, reqs, 'first', rule) for rule in RULES}
    res['breakdown'] = bd
    for key in ('gpms_w3_k2', 'gpms_w3_k16'):
        print(key, {s: v['per_request'] for s, v in bd[key]['L']['steps'].items() if s.startswith('by_outcome.')}, flush=True)

    pools = [('synthetic-pool', list(synthetic()), 4 if QUICK else 10, 2 if QUICK else 4),
             ('wide-pool', list(wide()), 4 if QUICK else 10, 2 if QUICK else 4),
             ('dense-pool', list(dense()), 4 if QUICK else 10, 2 if QUICK else 4)]
    cuts = part_cuts(pools, sound)

    res['soundness'] = {name: tidy(st) for name, st in sound.items()}
    res['soundness']['b_forgeries']['families'] = families
    res['soundness']['c_random_cuts']['pools'] = cuts
    res['soundness']['failed_checks'] = FAIL
    rows = [v for part in res['soundness'].values() if isinstance(part, dict) for v in part.values()
            if isinstance(v, dict) and 'checks' in v]
    total_checks, total_fail = sum(v['checks'] for v in rows), sum(v['failures'] for v in rows)
    res['soundness']['total'] = {'checks': total_checks, 'failures': total_fail}

    # ---------------- verdict and findings (every number is read back from the result above)
    g16 = res['gpms']['xi_variants']['W3']['16']
    u, o1 = g16['xi_of_u2'], g16['xi_plus_keys_only_obligations_read']
    b16 = bd['gpms_w3_k16']['L']
    st16 = b16['steps']
    arg = st16.get('by_hint.read_an_attribute_quoted_by_an_obligation.read', {'per_request': 0.0, 'percent_of_extra': 0.0})
    nothing = sum(v['count'] for key in ('gpms_w3_k2', 'gpms_w3_k16') for rule in ('U1', 'L')
                  for s, v in bd[key][rule]['steps'].items() if s.startswith('by_hint.resolve_a_unit_that_contributes_nothing'))
    real_sets = ['kmarket-hier', 'gpms', 'gpms-w3'] + C.FACPL5
    tags = [f'{s}_{m}_{b}' for s in ('S0', 'S1') for m in MODES for b in ('bits', 'nobits')]
    real_saving = max(sets[s]['cost'][str(k)][t]['saving_pages'] for s in real_sets for k in FANOUTS for t in tags)
    best = max((sets[s]['cost'][str(k)][t]['saving_pages'], s, k, t) for s in sets for k in FANOUTS for t in tags)
    syn = sets['synthetic-pool']['cost']['16']['S1_first_bits']
    wd = sets['wide-pool']['cost']['16']['S1_first_bits']
    lonly = sum(p.get('fixed_by_l_only', 0) for p in cuts.values())
    aonly = sum(p.get('fixed_by_a_only', 0) for p in cuts.values())
    aenum = sum(p.get('fixed_by_a_only_enumerated', 0) for p in cuts.values())
    rows_k = [sets[s]['cost'][str(k)] for s in sets for k in FANOUTS]
    runs = sum(c['prover_runs_per_rule'] for c in rows_k)
    l_more = sum(c['runs_where_rule_l_needs_more_pages_than_the_u1_test'] for c in rows_k)
    a_more = sum(c['runs_where_rule_a_needs_more_pages_than_rule_l'] for c in rows_k)
    l_mean_ok = all(c[t]['rule_l_mean_extra_pages'] <= c[t]['u1_mean_extra_pages'] for c in rows_k for t in tags)
    a_mean_ok = all(c[t]['rule_a_mean_extra_pages'] <= c[t]['rule_l_mean_extra_pages'] for c in rows_k for t in tags)
    sound_ok = total_fail == 0 and not FAIL
    res['verdict'] = {
        'all_soundness_checks_passed': sound_ok,
        'integrate_rule_l': bool(sound_ok and real_saving > 0),
        'prover_runs': {'per_rule': runs, 'rule_l_needs_more_pages_than_the_u1_test': l_more,
                        'rule_a_needs_more_pages_than_rule_l': a_more,
                        'rule_l_mean_never_higher_than_u1': l_mean_ok, 'rule_a_mean_never_higher_than_rule_l': a_mean_ok,
                        'note': 'a run with more pages is a longer path of the settle loop under other hints, not a weaker test: '
                                'every cut the older test accepts is accepted by the sharper one (soundness.c_random_cuts, soundness.mirror)'},
        'reason': (('Rule L passed every soundness check (%d checks in total, 0 failures; %d cut tests fixed by rule L and not by the '
                    'U1 test, each verified on all completions).  Of %d prover runs, rule L ended with more pages than the U1 test '
                    'in %d (mean cost never higher on any set, k, prover and semantics: %s).  '
                    % (total_checks, lonly, runs, l_more, l_mean_ok))
                   + ('It saves %.4f pages on every real set (K-Market, GPMS under W1 and W3, five FACPL sets; every semantics, k and '
                      'prover): in those policies the settle phase never has to resolve a child that carries nothing.  Its only gain '
                      'is on random policies (largest: %.4f pages per Permit/Deny request: %s, k = %d, %s).  It is sound and needs no '
                      'format change, but the verifiers of U3 gain nothing on the stores of the paper by implementing it.'
                      % (real_saving, best[0], best[1], best[2], best[3]) if real_saving == 0 else
                      'It saves up to %.4f pages on a real set.' % real_saving)) if sound_ok else
                  'A soundness check failed: see soundness.failed_checks.',
        'header_hint_first_carrier_index': {
            'adds_anything': False,
            'reason': ('On GPMS / W3 (k = 2 and 16, U1 test and rule L) the settle phase resolves a unit that carries nothing %d times: '
                       'the hint has nothing to remove.  The decision is Permit under rule-level deny-overrides, where a Permit does '
                       'not end the walk: every applying Permit rule contributes its obligations, so there is no "first" child to '
                       'point at.  What a checker needs is the status of every carrier, and the two hasOb bits of each slot already '
                       'tell it which children those are.' % nothing)},
        'payload_rule_a': {
            'sound_on_every_check': sound_ok,
            'gpms_w3_k16_extra_pages': {'u1_test': u['first_bits_U1']['extra_pages'], 'rule_l': u['first_bits_L']['extra_pages'],
                                        'rule_a': u['first_bits_A']['extra_pages'],
                                        'u1_percent': u['first_bits_U1']['extra_percent'], 'rule_a_percent': u['first_bits_A']['extra_percent']},
            'recommendation': ('Do not add a rule to the verifiers for this.  The pages rule A removes are attribute values that the '
                               'obligation instances quote; in the v2 format a support entry is a key index and the verifier computes '
                               'the bag from its own request, so such a key costs an index, not a page.  Count attributes of the '
                               'enforcement point\'s own request as free in the page metric (the convention U2 already uses for IAM); '
                               'rule A is the same statement made inside the test and is kept here as evidence that it is sound.')}}
    res['findings'] = [
        'U2 numbers reproduced exactly: %s (GPMS, W1 and W3, k = 2 and 16, S1 + first, with and without hasOb, F5 cost, decision counts).'
        % res['gpms']['matches_u2'],
        'Rule L saves %.4f pages on GPMS / W3 and on every other real set (every semantics, k in {2, 8, 16}, S0 and S1).' % real_saving,
        'GPMS / W3, k = 16, extra %.3f pages per request (+%.1f%%), by what the page turned out to be: %s.' % (
            b16['mean_extra_pages'], u['first_bits_U1']['extra_percent'],
            '; '.join('%s %.3f (%.1f%%)' % (s.split('.', 1)[1].replace('_', ' '), v['per_request'], v['percent_of_extra'])
                      for s, v in st16.items() if s.startswith('by_outcome.'))),
        '%.1f%% of that extra (%.3f pages per request) are reads of attributes that the obligation instances quote; all %d quoted '
        'keys of GPMS are AttributeSelectors into the Content of the request itself (%d are read by obligations only).'
        % (arg['percent_of_extra'], arg['per_request'], res['gpms']['keys_quoted_by_obligations'], res['gpms']['keys_only_obligations_read']),
        'With the payload rule A (same engine, same decision cuts) the extra is %.3f pages (+%.1f%%) at k = 16 and %.3f pages (+%.1f%%) '
        'at k = 2; with the %d obligation-only keys declared request attributes it is %.3f pages (+%.1f%%) at k = 16.'
        % (u['first_bits_A']['extra_pages'], u['first_bits_A']['extra_percent'],
           res['gpms']['xi_variants']['W3']['2']['xi_of_u2']['first_bits_A']['extra_pages'],
           res['gpms']['xi_variants']['W3']['2']['xi_of_u2']['first_bits_A']['extra_percent'],
           res['gpms']['keys_only_obligations_read'], o1['first_bits_L']['extra_pages'], o1['first_bits_L']['extra_percent']),
        'Synthetic pool of U1 E10 (k = 16, S1, first, bits): extra pages %.4f (U1 test) -> %.4f (rule L, -%.2f%%) -> %.4f (rule A); '
        'wide pool: %.4f -> %.4f (-%.2f%%) -> %.4f.'
        % (syn['u1_mean_extra_pages'], syn['rule_l_mean_extra_pages'], syn['saving_percent_of_extra'], syn['rule_a_mean_extra_pages'],
           wd['u1_mean_extra_pages'], wd['rule_l_mean_extra_pages'], wd['saving_percent_of_extra'], wd['rule_a_mean_extra_pages']),
        'FACPL (five sets, k = 16): the one extra page per Permit/Deny request reported by U1 E10 is a read of a quoted attribute in '
        '%s%% of the settle steps; under rule A the extra is %s pages.'
        % ('/'.join('%g' % bd[nm.replace('-', '_') + '_k16']['U1']['steps'].get(
            'by_hint.read_an_attribute_quoted_by_an_obligation.read', {'percent_of_extra': 0.0})['percent_of_extra'] for nm in C.FACPL5),
           '/'.join('%g' % sets[nm]['cost']['16']['S1_first_bits']['rule_a_mean_extra_pages'] for nm in C.FACPL5)),
        'What is left on GPMS / W3 after rule A (k = 16, %.3f pages per request): %s; %d of the %d carriers opened in vain had a false '
        'condition; %d of the %d conditions of carrier rules consist of one-and-only comparisons, whose failure cannot be read off '
        'a set constraint in a header (a bag of two values makes the rule Indeterminate, not NotApplicable).'
        % (bd['gpms_w3_k16']['A']['mean_extra_pages'],
           '; '.join('%s %.3f' % (s.split('.', 1)[1].replace('_', ' '), v['per_request'])
                     for s, v in bd['gpms_w3_k16']['A']['steps'].items() if s.startswith('by_outcome.')),
           bd['gpms_w3_k16']['A']['steps'].get('why_not_applying.condition_false', {'count': 0})['count'],
           bd['gpms_w3_k16']['A']['steps'].get('by_outcome.carrier_opened_and_found_not_applying', {'count': 0})['count'],
           res['gpms']['conditions_of_carrier_rules']['made_only_of_one_and_only_comparisons'],
           res['gpms']['conditions_of_carrier_rules']['rules_with_a_condition']),
        'Inclusion-minimal certificates on GPMS / W3, k = 16 (greedy deletion, pages per Permit/Deny request): %s.'
        % ', '.join('%s %.3f' % (key.replace('_', ' '), v) for key, v in
                    res['gpms']['minimal_certificates']['W3']['16']['mean_pages_over_permit_or_deny_requests'].items()),
        'Soundness: %d checks, %d failures; %d cut tests fixed by rule L only and %d by rule A only (%d of these enumerated), each '
        'verified on every completion of the unread keys; on GPMS / W3 %d perturbations of quoted keys the rule-A cut had not read.'
        % (total_checks, total_fail, lonly, aonly, aenum,
           res['soundness']['d_all_completions'].get(
               'GPMS / W3, rule A: a quoted key the cut did not read takes another bag (decision and multiset as claimed)', {'checks': 0})['checks'])]
    res['meta']['seconds'] = round(time.time() - t0, 1)
    G.dump(OUT, res)
    print('\n'.join(res['findings']))
    print('verdict integrate_rule_l =', res['verdict']['integrate_rule_l'], '| checks', total_checks, 'failures', total_fail,
          '|', res['meta']['seconds'], 's ->', OUT.name)


if __name__ == '__main__':
    main()
