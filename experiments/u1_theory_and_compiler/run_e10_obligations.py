import sys; sys.dont_write_bytecode = True
r"""U1 / E10 -- obligation-complete certificates and the suppression attack A5.

For every set that carries obligation or advice expressions (K-Market, GPMS, the five FACPL
e-health sets, and a pool of random XACML 3.0 policies):

  exposure    how often a Permit / Deny decision carries at least one obligation or advice.
              A decision-only certificate (the format of Milestones 1-4) is accepted on all of
              these requests although it authenticates none of the duties: attack A5.
  cost        pages added to a decision certificate so that the obligation multiset is fixed,
              for the three witness semantics ('first', 'fc', 'all'), with and without the two
              hasOb bits of every header, provers S0 and S1, fan-out k in {2, 8, 16}.
  forgeries   stripped, shortened, extended and swapped obligation claims, and honest claims
              on a cut that hides the witness: every one must be rejected by the checker.

Output: results/u1_e10_obligations_and_suppression.json
Run:    python -I -B -X utf8 run_e10_obligations.py [quick]
"""
import json
import random
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u1_algebra as A  # noqa: E402
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
import u1_xml as X  # noqa: E402
from u1_algebra import P, D  # noqa: E402

CE = C.CE
QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
N = 150 if QUICK else 1000
FANOUTS = (2, 8, 16)
MODES = ('first', 'fc', 'all')
OUT = HERE / 'results' / 'u1_e10_obligations_and_suppression.json'


def forgeries(e, r, d, mode, obs, run, at, refs, st):
    """Every invalid claim must be rejected; the honest one accepted."""
    man, pin, view = e.manifest(), e.manifest(mode), e.view(r, run.read)

    def check(tag, cert, vw=view, expect=False):
        ok, why = A.verify(cert, pin if tag.startswith('pinned') else man, vw)
        st[tag + '_n'] += 1
        st[tag + ('_rejected' if not ok else '_accepted')] += 1
        if ok != expect:
            st['UNEXPECTED_' + tag] += 1

    honest = e.certificate(run.cut, r, d, run.read, mode, obs)
    check('honest', honest, expect=True)
    if obs:
        check('stripped', dict(honest, obligations=[]))
        check('one_dropped', dict(honest, obligations=[list(o) for o in obs[1:]]))
    check('spurious_added', dict(honest, obligations=[list(o) for o in obs] + [['O', 'zz-forged', []]]))
    other = [m for m in MODES if m != mode and refs[m] != obs]
    if other:
        check('other_semantics_claimed', dict(honest, obligations=[list(o) for o in refs[other[0]]]))
    if run.pages > at:                        # the witness lies outside the decision cut
        opened = {x for kind, x in run.trace[:at] if kind == 'N'}
        read = [x for kind, x in run.trace[:at] if kind == 'S']
        cut = S.make_cut(e, r, opened, read)
        check('witness_hidden', e.certificate(cut, r, d, read, mode, obs), e.view(r, read))
        # a wrong but shorter claim on the decision cut
        check('witness_hidden_empty_claim', e.certificate(cut, r, d, read, mode, []), e.view(r, read))
    # a manifest that pins the semantics: no decision-only certificate, no other semantics
    check('pinned_honest', honest, expect=True)
    ok, _ = A.verify(e.certificate(run.cut, r, d, run.read), pin, view)
    st['pinned_decision_only_n'] += 1
    st['pinned_decision_only_rejected'] += not ok
    st['UNEXPECTED_pinned_decision_only'] += ok
    ok, _ = A.verify(dict(honest, ob_mode=[m for m in MODES if m != mode][0]), pin, view)
    st['pinned_other_semantics_n'] += 1
    st['pinned_other_semantics_rejected'] += not ok
    st['UNEXPECTED_pinned_other_semantics'] += ok
    # the decision-only format of Milestones 1-4: accepted by construction, authenticates no duty
    ok, _ = A.verify(e.certificate(run.cut, r, d, run.read), man, view)
    st['decision_only_accepted'] += ok
    st['decision_only_accepted_with_duties_unauthenticated'] += ok and bool(obs)


def measure(items):
    """items: iterable of (tree, sem, xi, requests).  Returns the statistics of one family."""
    acc = {k: Counter() for k in FANOUTS}
    exposure, forge = Counter(), Counter()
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
            exposure['with_obligation_first'] += any(o[0] == 'O' for o in refs['first'])
            exposure['advice_only_first'] += bool(refs['first']) and all(o[0] == 'A' for o in refs['first'])
            exposure['with_duty_all'] += bool(refs['all'])
            exposure['first_differs_from_all'] += refs['first'] != refs['all']
            exposure['first_differs_from_fc'] += refs['first'] != refs['fc']
            exposure['instances_first'] += len(refs['first'])
            exposure['instances_fc'] += len(refs['fc'])
            exposure['instances_all'] += len(refs['all'])
            for k, e in engines.items():
                a = acc[k]
                a['pd'] += 1
                for strat in ('S0', 'S1'):
                    for mode in MODES:
                        for bits in (True, False):
                            dd, obs, run, at = S.prove(e, r, strat, mode, bits)
                            assert dd == d and obs == refs[mode], (strat, mode, bits, obs, refs[mode])
                            tag = f"{strat}_{mode}_{'bits' if bits else 'nobits'}"
                            a[tag + '_extra'] += run.pages - at
                            a[tag + '_needs_extra'] += run.pages > at
                            a[tag + '_max'] = max(a[tag + '_max'], run.pages - at)
                            if mode == 'first' and bits:
                                a[strat + '_decision_pages'] += at
                            if k == 16 and strat == 'S1' and bits:
                                forgeries(e, r, d, mode, obs, run, at, refs, forge)
    out = {'exposure': dict(exposure), 'cost': {}}
    for k, a in acc.items():
        n = max(1, a['pd'])
        row = {'permit_or_deny_requests': a['pd'],
               'mean_decision_pages': {s: round(a[s + '_decision_pages'] / n, 3) for s in ('S0', 'S1')}}
        for strat in ('S0', 'S1'):
            for mode in MODES:
                for b in ('bits', 'nobits'):
                    tag = f'{strat}_{mode}_{b}'
                    row[tag] = {'mean_extra_pages': round(a[tag + '_extra'] / n, 4),
                                'requests_needing_extra': a[tag + '_needs_extra'], 'max_extra': a[tag + '_max']}
        out['cost'][str(k)] = row
    out['forgeries_k16_S1'] = dict(sorted(forge.items()))
    return out


def real(name):
    tree, path, xi = C.load_set(name)
    return [(tree, CE.Semantics(tree), xi, C.requests(tree, xi, N))]


def synthetic():
    rng = random.Random(5)
    for it in range(20 if QUICK else 150):
        xml, keys = X.random_policy(rng, set_algs=('DO', 'PO', 'FA', 'OOA', 'DUP', 'PUD'),
                                    rule_algs=('DO', 'PO', 'FA', 'DUP', 'PUD'), p_ob=0.45)
        tree, _ = C.compile_xml(xml, f'e10_{it}', C.WORK / 'e10')
        yield tree, CE.Semantics(tree), (), X.random_requests(rng, keys, 16)


def main():
    t0 = time.time()
    res = {'meta': {'requests_per_set': N, 'fanouts': list(FANOUTS), 'quick': QUICK}, 'sets': {}}
    for name in ['kmarket-hier', 'gpms'] + C.FACPL5:
        t1 = time.time()
        res['sets'][name] = measure(real(name))
        res['sets'][name]['seconds'] = round(time.time() - t1, 1)
        s = res['sets'][name]
        print(name, json.dumps(s['exposure']), json.dumps(s['cost']['16']['S1_first_bits']),
              json.dumps(s['cost']['16']['S1_first_nobits']), flush=True)
    t1 = time.time()
    res['sets']['synthetic-pool'] = measure(synthetic())
    res['sets']['synthetic-pool']['seconds'] = round(time.time() - t1, 1)
    print('synthetic', json.dumps(res['sets']['synthetic-pool']['exposure']), flush=True)
    tot = Counter()
    for s in res['sets'].values():
        for k, v in s['forgeries_k16_S1'].items():
            tot[k] += v
    honest = ('honest', 'pinned_honest')
    invalid = sum(v for k, v in tot.items() if k.endswith('_n') and not k.startswith(honest))
    rejected = sum(v for k, v in tot.items() if k.endswith('_rejected') and not k.startswith(honest))
    res['summary'] = {'forgeries': dict(sorted(tot.items())), 'invalid_claims': invalid, 'invalid_rejected': rejected,
                      'honest_accepted': [tot['honest_accepted'] + tot['pinned_honest_accepted'],
                                          tot['honest_n'] + tot['pinned_honest_n']],
                      'unexpected': sum(v for k, v in tot.items() if k.startswith('UNEXPECTED')),
                      'seconds': round(time.time() - t0, 1)}
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps(res, indent=1), encoding='utf-8')
    print(json.dumps(res['summary'], indent=1))


if __name__ == '__main__':
    main()
