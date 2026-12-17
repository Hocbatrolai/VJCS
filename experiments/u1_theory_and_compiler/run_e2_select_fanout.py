import sys; sys.dont_write_bytecode = True
r"""U1 / E2 -- page selection, fan-out and optimality (decision certificates, fix (ii)).

For every policy set and fan-out k in {2, 4, 8, 16}:

  online provers   B0 (exhaustive), S0 (Select of the paper), S1 (constraint-first), S1D (S1
                   with a decision-first root), S1H (S1 or S1D by one manifest bit calibrated on
                   the first half of the requests and scored on the second half), S2 (batched);
  offline          S1-, S1D- (greedy deletion, polynomial), CERT* (the smaller of the two),
                   OPT-abs (tree programme), LB = fewest index pages with every key known +
                   fewest support keys that fix the decision;
  footprints       pages, certificate bytes, padded bytes (Theorem 2 profile), round trips of
                   S2 against B0 fetched level by level;
  exactness        (k = 16, first 100 requests) along the S1 trace: how many intermediate cuts
                   are key-read-once / bag-free (Theorem 4), and how many pages an oracle that
                   stops at E(C) = {d} would have saved; SEM-, a semantic greedy deletion from
                   the OPT-abs cut, bounds the incompleteness loss OPT-abs - OPT-sem from below.

Output: results/u1_e2_select_fanout_and_optimality.json
Run:    python -I -B -X utf8 run_e2_select_fanout.py [quick] [set,set,...]
"""
import itertools
import json
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
from u1_algebra import P, D  # noqa: E402,F401

CE, WM = C.CE, C.WM
QUICK = 'quick' in sys.argv[1:]
ONLY = [a for a in sys.argv[1:] if a != 'quick']
SETS = ONLY[0].split(',') if ONLY else C.SETS11 + ['conference3-dup', 'conference3-pud']
FANOUTS = (2, 16) if QUICK else (2, 4, 8, 16)
N_DEFAULT = {'itrust3-5': 150, 'itrust3-10': 80, 'continue-a': 150, 'gpms': 60, 'hl7': 200, 'pluto3': 300,
             'itrust3': 300}
N_EXACT, EXACT_CAP, DOM_CAP = 100, 3000, 6
OUT = HERE / 'results' / 'u1_e2_select_fanout_and_optimality.json'
ONLINE = ('B0', 'S0', 'S1', 'S1D', 'S2')


def lb_support(tree, sem, req, d, keys, dom):
    """Fewest of `keys` whose actual bags fix the decision when the others range over the
    empty bag and single values of a capped domain (a restriction of the completions, so the
    result is a valid lower bound on the support pages of any semantic certificate)."""
    keys = [k for k in keys if k in dom]
    for size in range(len(keys) + 1):
        for q in itertools.combinations(keys, size):
            rest = [k for k in keys if k not in q]
            fixed = True
            for assign in itertools.product(*[[()] + [(v,) for v in list(dom[k])[:DOM_CAP]] for k in rest]):
                bags = dict(req.bags)
                for k, b in zip(rest, assign):
                    if b:
                        bags[k] = b
                    else:
                        bags.pop(k, None)
                if C.decide(tree, sem, C.Request(bags)) != d:
                    fixed = False
                    break
            if fixed:
                return size
    return len(keys)


def sem_shrink(e, req, opened, read, d, dom):
    """Greedy semantic deletion: pages leave the cut while E(C) = {d} is still established by
    a complete enumeration.  Returns the page count (an upper bound on OPT-sem)."""
    def exact(o, r):
        st, vals, _ = S.exact_set(e, req, o, r, dom, stop_at=2, cap=EXACT_CAP)
        return st == 'exact' and vals == {d}

    o, r = set(opened), list(read)
    if not exact(o, r):
        return len(o) + len(r)
    for i in list(reversed(r)):
        t = [x for x in r if x != i]
        if exact(o, t):
            r = t
    for pid in sorted(o, key=lambda p: -e.depth[p]):
        if any(s.child in o for s in e.pages[pid].slots):
            continue
        if exact(o - {pid}, r):
            o.discard(pid)
    return len(o) + len(r)


def trace_exactness(e, req, run, d, dom, st):
    """Walk the S1 trace: classify every intermediate cut and find the first exact stop."""
    opened, read, stop = set(), [], None
    for n, (kind, x) in enumerate(run.trace, 1):
        (opened.add(x) if kind == 'N' else read.append(x))
        cut = S.make_cut(e, req, opened, read)
        occ = S.occurrences(e, cut)
        kro, bf = S.key_read_once(occ), S.bag_free(e, occ, dom)
        st['prefix_cuts'] += 1
        st['prefix_key_read_once'] += kro
        st['prefix_bag_free'] += bf
        if stop is None and n < len(run.trace):
            if bf:
                continue                     # Theorem 4: V(C) = E(C), and V(C) is not yet a singleton
            status, vals, _ = S.exact_set(e, req, opened, read, dom, stop_at=2, cap=EXACT_CAP)
            if status != 'exact':
                st['prefix_not_enumerable'] += 1
            elif vals == {d}:
                stop = n
    st['requests'] += 1
    if stop is not None:
        st['requests_with_exact_stop_earlier'] += 1
        st['pages_saved_by_exact_stop'] += len(run.trace) - stop


def probe(name):
    tree, path, xi = C.load_set(name)
    sem = CE.Semantics(tree)
    n_req = N_DEFAULT.get(name, 500)
    if QUICK:
        n_req = min(n_req, 60)
    reqs = C.requests(tree, xi, n_req)
    dom = WM.domains(tree)
    out = {}
    lbs_cache = {}
    for k in FANOUTS:
        t0 = time.time()
        e = C.Engine(tree, xi, k, 'ii')
        acc, byt, pad = Counter(), Counter(), Counter()
        ex = Counter()
        per = []
        for j, r in enumerate(reqs):
            runs = {'B0': S.run_b0(e, r)}
            d = None
            for s in ONLINE[1:]:
                dd, _, run, _ = S.prove(e, r, s)
                assert d in (None, dd)
                d, runs[s] = dd, run
            row = {}
            for s, run in runs.items():
                f = run.footprint()
                row[s] = f['pages']
                acc[s] += f['pages']
                byt[s] += f['bytes']
                pad[s] += f['padded_bytes']
            acc['index_S1'] += len(runs['S1'].cut.opened)
            acc['support_S1'] += len(runs['S1'].read)
            acc['rounds_S2'] += runs['S2'].rounds
            lv = S.b0_levels(runs['B0'])
            acc['rounds_B0_levels'] += lv
            acc['S2_fewer_rounds'] += runs['S2'].rounds < lv
            acc['S2_more_rounds'] += runs['S2'].rounds > lv
            shr = {}
            for s in ('S1', 'S1D'):
                o, q = S.shrink(e, r, runs[s].cut.opened, runs[s].read, d)
                shr[s] = (o, q)
                row[s + '-'] = len(o) + len(q)
                acc[s + '-'] += row[s + '-']
            best = min(shr.values(), key=lambda oq: len(oq[0]) + len(oq[1]))
            row['CERT*'] = len(best[0]) + len(best[1])
            acc['CERT*'] += row['CERT*']
            cut = S.make_cut(e, r, best[0], best[1])
            byt['CERT*'] += e.cert_bytes(cut, r, best[1])[1]
            pad['CERT*'] += e.padded_bytes(row['CERT*'])
            cand = sorted(set(runs['B0'].read) | set(runs['S0'].read) | set(runs['S1'].read) | set(runs['S1D'].read))
            opt = S.optimal_cut(e, r, row['CERT*'], cand if len(e.free) > 8 else None)
            if opt[1] is None:               # nothing below the bound: CERT* is optimal
                opt = (row['CERT*'], best[0], best[1])
            assert S.holds(e, r, opt[1], opt[2], d) and opt[0] <= row['CERT*']
            row['OPT'] = opt[0]
            acc['OPT'] += opt[0]
            acc['OPT_index'] += len(opt[1])
            acc['OPT_support'] += len(opt[2])
            acc['S1_is_OPT'] += row['S1'] == opt[0]
            acc['S1D_is_OPT'] += row['S1D'] == opt[0]
            acc['CERT*_is_OPT'] += row['CERT*'] == opt[0]
            lbp = S.min_index_pages(e, r, e.free)[0]
            if j not in lbs_cache:
                lbs_cache[j] = lb_support(tree, sem, r, d, [e.keys[i] for i in opt[2]], dom)
            acc['LB_index'] += lbp
            acc['LB_support'] += lbs_cache[j]
            row['LB'] = lbp + lbs_cache[j]
            assert row['LB'] <= row['OPT']
            if k == 16 and j < N_EXACT:
                trace_exactness(e, r, runs['S1'], d, dom, ex)
                sem_pages = sem_shrink(e, r, opt[1], opt[2], d, dom)
                ex['SEM-'] += sem_pages
                ex['OPT_on_same_requests'] += opt[0]
                ex['requests_where_SEM-_below_OPT'] += sem_pages < opt[0]
            per.append(row)
        n = len(reqs)
        half = n // 2
        use_d = sum(x['S1D'] for x in per[:half]) < sum(x['S1'] for x in per[:half])
        s1h = sum((x['S1D'] if use_d else x['S1']) for x in per[half:]) / max(1, n - half)
        mean = lambda key: round(acc[key] / n, 3)  # noqa: E731
        res = {
            'requests': n,
            'store': {'index_pages': len(e.pages), 'support_pages': len(e.keys), 'max_page_bytes': e.max_page,
                      'index_depth': 1 + max(e.depth.values())},
            'mean_pages': {s: mean(s) for s in ONLINE + ('S1-', 'S1D-', 'CERT*', 'OPT')}
            | {'LB': round((acc['LB_index'] + acc['LB_support']) / n, 3)},
            'mean_certificate_bytes': {s: round(byt[s] / n, 1) for s in ONLINE + ('CERT*',)},
            'mean_padded_bytes': {s: round(pad[s] / n, 1) for s in ONLINE + ('CERT*',)},
            'S1_split': {'index': mean('index_S1'), 'support': mean('support_S1')},
            'OPT_split': {'index': mean('OPT_index'), 'support': mean('OPT_support')},
            'LB_split': {'index': mean('LB_index'), 'support': mean('LB_support')},
            'gap_to_OPT_percent': {s: round(100 * (acc[s] - acc['OPT']) / acc['OPT'], 2) if acc['OPT'] else None
                                   for s in ('S0', 'S1', 'S1D', 'S2', 'S1-', 'CERT*')},
            'requests_at_OPT': {s: acc[s + '_is_OPT'] for s in ('S1', 'S1D', 'CERT*')},
            'OPT_minus_LB': {'index': round((acc['OPT_index'] - acc['LB_index']) / n, 3),
                             'support': round((acc['OPT_support'] - acc['LB_support']) / n, 3)},
            'root_first_bit': {'calibrated_on_first_half': bool(use_d),
                               'second_half_mean_pages': {'S1': round(sum(x['S1'] for x in per[half:]) / max(1, n - half), 3),
                                                          'S1D': round(sum(x['S1D'] for x in per[half:]) / max(1, n - half), 3),
                                                          'S1H': round(s1h, 3),
                                                          'OPT': round(sum(x['OPT'] for x in per[half:]) / max(1, n - half), 3)}},
            'round_trips': {'S2': mean('rounds_S2'), 'B0_level_batched': mean('rounds_B0_levels'),
                            'S2_fewer': acc['S2_fewer_rounds'], 'S2_more': acc['S2_more_rounds']},
            'seconds': round(time.time() - t0, 1)}
        if ex:
            m = ex['requests']
            res['exactness_on_S1_trace'] = {
                'requests': m, 'intermediate_and_final_cuts': ex['prefix_cuts'],
                'key_read_once': ex['prefix_key_read_once'], 'bag_free': ex['prefix_bag_free'],
                'cuts_not_enumerable_within_cap': ex['prefix_not_enumerable'],
                'requests_with_exact_stop_earlier': ex['requests_with_exact_stop_earlier'],
                'mean_pages_saved_by_exact_stop': round(ex['pages_saved_by_exact_stop'] / m, 4),
                'mean_pages_OPT_abs': round(ex['OPT_on_same_requests'] / m, 3),
                'mean_pages_SEM_shrink': round(ex['SEM-'] / m, 3),
                'requests_where_SEM_below_OPT_abs': ex['requests_where_SEM-_below_OPT']}
        out[str(k)] = res
        mp = res['mean_pages']
        print(f"{name:22s} k={k:2d} " + ' '.join(f'{s}={mp[s]:.3f}' for s in mp) +
              f" | S1H={s1h:.3f} | RT S2 {res['round_trips']['S2']:.2f} B0 {res['round_trips']['B0_level_batched']:.2f}"
              f" | {res['seconds']}s", flush=True)
        if ex:
            print('   exactness', json.dumps(res['exactness_on_S1_trace']), flush=True)
    return out


def fix_i_vs_ii():
    """Lemma 5: the two repairs on trees with a vertex that is not NotApplicable-strict."""
    res = {}
    cases = [('conference3-dup', None, None), ('conference3-pud', None, None), ('kmarket-hier', 'n0', 'DUP'),
             ('kmarket-hier', 'n0', 'PUD'), ('itrust3', 'n0', 'DUP'), ('continue-a', 'n0', 'PUD')]
    for name, node, alg in cases:
        tree, path, xi = C.load_set(name)
        if node:
            tree.nodes[node].alg = alg
        sem = CE.Semantics(tree)
        reqs = C.requests(tree, xi, 60 if QUICK else N_DEFAULT.get(name, 500), extra=False)
        row = {}
        for k in (2, 16):
            for mode in ('i', 'ii'):
                e = C.Engine(tree, xi, k, mode, ob=False)
                acc = Counter()
                for r in reqs:
                    d, _, run, _ = S.prove(e, r, 'S1')
                    d2, _, rund, _ = S.prove(e, r, 'S1D')
                    acc['S1'] += run.pages
                    acc['S1D'] += rund.pages
                    acc['wrong'] += (d != C.decide(tree, sem, r, False)) + (d2 != d)
                    best = min((S.shrink(e, r, x.cut.opened, x.read, d) for x in (run, rund)),
                               key=lambda oq: len(oq[0]) + len(oq[1]))
                    acc['CERT*'] += len(best[0]) + len(best[1])
                n = len(reqs)
                row[f'k{k}_{mode}'] = {'mean_pages_S1': round(acc['S1'] / n, 3), 'mean_pages_S1D': round(acc['S1D'] / n, 3),
                                       'mean_pages_CERT*': round(acc['CERT*'] / n, 3), 'wrong': acc['wrong']}
        res[name + (f' [{node}->{alg}]' if node else '')] = row
        print('fix', name, node, alg, json.dumps(row), flush=True)
    return res


def main():
    t0 = time.time()
    res = {'meta': {'fanouts': list(FANOUTS), 'mode': 'ii', 'pages_carry_obligation_expressions': True,
                    'exactness': {'k': 16, 'requests': N_EXACT, 'completion_cap': EXACT_CAP},
                    'quick': QUICK}, 'sets': {}}
    for name in SETS:
        res['sets'][name] = probe(name)
    if not ONLY:
        res['lemma5_fix_i_vs_ii'] = fix_i_vs_ii()
    res['meta']['seconds'] = round(time.time() - t0, 1)
    OUT.parent.mkdir(exist_ok=True)
    if ONLY and OUT.exists():
        old = json.loads(OUT.read_text(encoding='utf-8'))
        old['sets'].update(res['sets'])
        res = old
    OUT.write_text(json.dumps(res, indent=1, ensure_ascii=False), encoding='utf-8')
    print('seconds', round(time.time() - t0, 1))


if __name__ == '__main__':
    main()
