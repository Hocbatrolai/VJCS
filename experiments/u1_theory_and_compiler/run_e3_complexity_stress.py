import sys; sys.dont_write_bytecode = True
r"""U1 / E3 -- the three hardness results of Theorem 3 at work.

  vertex_cover   VERTEX COVER -> abstract MIN-CERT, 10 to 60 edges.  The generic OPT-abs solver
                 (key subsets by increasing size, tree programme inside) against Cert-Hier
                 S1 at k = 16 and its greedy deletion S1-; the optimum itself is known from a
                 branch-and-bound vertex cover, OPT-abs = index pages + tau(G).
  exact_stop     CNF-SAT -> complement of EXACT-STOP: unsatisfiable formulas over n variables.
                 The exact test needs 2^n completions; the abstract test stays undecided and
                 Cert-Hier reads every key.
  linear_loss    a tautological Condition of size O(n) on which the abstract evaluator must
                 read n support pages and an exact oracle none (the loss is unbounded).
  qsat2          QSAT_2 -> SEMANTIC-MIN-CERT on small instances: brute-force semantic search
                 against the abstract optimum.

Output: results/u1_e3_complexity_stress.json
Run:    python -I -B -X utf8 run_e3_complexity_stress.py [quick]
"""
import itertools
import json
import math
import random
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
import u1_reductions as R  # noqa: E402
from u1_algebra import P, D  # noqa: E402

QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
BUDGET = 5.0 if QUICK else 60.0          # seconds given to the generic optimal solver per instance
W = C.WORK / 'e3'
OUT = HERE / 'results' / 'u1_e3_complexity_stress.json'


def vertex_cover(edges, n):
    """Minimum vertex cover by branching on a vertex of largest degree."""
    best = [n]

    def rec(es, size):
        if not es:
            best[0] = min(best[0], size)
            return
        deg = {}
        for u, v in es:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        w = max(deg, key=deg.get)
        if size + math.ceil(len(es) / deg[w]) >= best[0]:
            return
        if deg[w] == 1:                              # a matching: one endpoint per edge
            best[0] = min(best[0], size + len(es))
            return
        rec([e for e in es if w not in e], size + 1)
        nb = {u if v == w else v for u, v in es if w in (u, v)}
        rec([e for e in es if not (set(e) & nb)], size + len(nb))

    rec(list(edges), 0)
    return best[0]


def generic_opt(e, req, budget):
    """OPT-abs by the solver of u1_search with a time budget: (pages or None, seconds, subsets)."""
    t0 = time.time()
    free, tried, best = list(e.free), 0, None
    for size in range(len(free) + 1):
        if best is not None and size >= best:
            break
        for q in itertools.combinations(free, size):
            tried += 1
            r = S.min_index_pages(e, req, q)
            if r is not None and (best is None or size + r[0] < best):
                best = size + r[0]
            if time.time() - t0 > budget:
                return None, round(time.time() - t0, 2), tried
    return best, round(time.time() - t0, 3), tried


def part_vertex_cover():
    rng = random.Random(2027)
    rows = []
    sizes = (10, 15, 20) if QUICK else (10, 15, 20, 25, 30, 40, 50, 60)
    for m in sizes:
        for rep in range(2 if QUICK else 3):
            n = max(6, round(m * 0.6))
            alle = list(itertools.combinations(range(n), 2))
            edges = rng.sample(alle, m)
            xml, ks, req = R.vc_gadget(edges, n)
            tree, _ = C.compile_xml(xml, f'vc_{m}_{rep}', W)
            e = C.Engine(tree, (), 16)
            tau = vertex_cover(edges, n)
            base = S.min_index_pages(e, req, e.free)[0]
            t0 = time.time()
            d, _, run, _ = S.prove(e, req, 'S1')
            t_s1 = time.time() - t0
            t0 = time.time()
            o, q = S.shrink(e, req, run.cut.opened, run.read, d)
            t_shr = time.time() - t0
            opt, secs, tried = generic_opt(e, req, BUDGET)
            row = {'edges': m, 'vertices': n, 'tau': tau, 'index_pages_needed': base, 'OPT_abs': base + tau,
                   'S1_pages': run.pages, 'S1_support': len(run.read), 'S1_seconds': round(t_s1, 4),
                   'S1_shrink_pages': len(o) + len(q), 'S1_shrink_support': len(q),
                   'shrink_seconds': round(t_shr, 4),
                   'ratio_S1_to_OPT': round(run.pages / (base + tau), 4),
                   'ratio_shrink_to_OPT': round((len(o) + len(q)) / (base + tau), 4),
                   'generic_solver': {'pages': opt, 'seconds': secs, 'subsets_tried': tried,
                                      'subsets_up_to_tau': sum(math.comb(n, i) for i in range(tau + 1)),
                                      'finished': opt is not None}}
            assert d == P and (opt is None or opt == base + tau), (opt, base, tau)
            assert S.holds(e, req, o, q, P)
            rows.append(row)
            print('vc', json.dumps(row), flush=True)
    # the star: greedy picks every leaf, the optimum picks the centre
    for leaves in (8, 16, 32):
        edges = [(i + 1, 0) for i in range(leaves)]
        xml, ks, req = R.vc_gadget(edges, leaves + 1)
        tree, _ = C.compile_xml(xml, f'star_{leaves}', W)
        e = C.Engine(tree, (), 16)
        base = S.min_index_pages(e, req, e.free)[0]
        d, _, run, _ = S.prove(e, req, 'S1')
        o, q = S.shrink(e, req, run.cut.opened, run.read, d)
        rows.append({'star_leaves': leaves, 'tau': 1, 'OPT_abs': base + 1, 'S1_pages': run.pages,
                     'S1_shrink_pages': len(o) + len(q), 'ratio_shrink_to_OPT': round((len(o) + len(q)) / (base + 1), 4)})
        print('vc', json.dumps(rows[-1]), flush=True)
    return rows


def unsat_cnf(n):
    """An unsatisfiable 3-CNF over n variables: the eight sign patterns over x1, x2, x3 and one
    further clause per extra variable.  The extra variables occur in opened pages, so the
    exact test has to range over them although no refutation needs them."""
    cls = [[s1 * 1, s2 * 2, s3 * 3] for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
    for i in range(4, n + 1):                          # x_i only lengthens some clauses
        cls.append([i, i - 1, -(i - 2)])
    return cls


def part_exact_stop():
    rows = []
    for n in ((4, 6, 8, 10) if QUICK else (4, 6, 8, 10, 12, 14, 16)):
        cls = unsat_cnf(n)
        assert not R.brute_sat(cls, n) if n <= 12 else True
        for form in (False, True):
            xml, ks = R.cnf_gadget(cls, n, form)
            tree, _ = C.compile_xml(xml, f'cnf_{n}_{int(form)}', W)
            e = C.Engine(tree, (), 16)
            req = C.Request({})
            dom = {k: ['t'] for k in tree.keys}
            cut = S.make_cut(e, req, set(e.pages), ())
            t0 = time.time()
            V = cut.values()
            t_abs = time.time() - t0
            t0 = time.time()
            st, E, _ = S.exact_set(e, req, set(e.pages), (), dom, cap=1 << 20)
            t_ex = time.time() - t0
            d, _, run, _ = S.prove(e, req, 'S1')
            row = {'variables': n, 'clauses': len(cls), 'form': 'tree of PO/DO/FA' if form else 'one Condition',
                   'index_pages': len(e.pages), 'completions': 2 ** n, 'exact_status': st,
                   'E': sorted(E), 'V_all_pages_open_no_key_read': sorted(V),
                   'exact_test_seconds': round(t_ex, 3), 'abstract_test_seconds': round(t_abs, 5),
                   'cert_hier_S1': {'decision': d, 'pages': run.pages, 'support_read': len(run.read)},
                   'pages_an_exact_oracle_needs': len(e.pages)}
            assert E == {D} and d == D and len(V) > 1
            rows.append(row)
            print('cnf', json.dumps(row), flush=True)
    return rows


def part_linear_loss():
    """Condition  g or not(g)  with g a conjunction of n atoms that all hold in the request:
    the rule permits on every completion, so an exact oracle stops with no key read, while
    the abstract evaluator needs every one of the n keys (and a formula of size O(n))."""
    from u1_xml import key, is_in, c_and, c_or, c_not, rule, policy, doc
    rows = []
    for n in ((4, 8) if QUICK else (4, 8, 12, 16)):
        ks = [key('s', f'g{i}') for i in range(n)]
        g = c_and(*[is_in(k, 't') for k in ks])
        xml = doc(policy('loss', 'FA', [rule('permit', 'P', cond=c_or(g, c_not(g))), rule('deny', 'D')]))
        tree, _ = C.compile_xml(xml, f'loss_{n}', W)
        e = C.Engine(tree, (), 16)
        req = C.Request({k: ('t',) for k in ks})
        dom = {k: ['t'] for k in ks}
        rootp = e.root.child
        permit = e.pages[rootp].slots[0].child
        t0 = time.time()
        st, E, occ = S.exact_set(e, req, {rootp, permit}, (), dom, cap=1 << 20)
        t_ex = time.time() - t0
        d, _, run, _ = S.prove(e, req, 'S1')
        opt = S.optimal_cut(e, req, run.pages) if n <= 12 else (None,)
        row = {'atoms': n, 'E_with_two_pages_and_no_key': sorted(E), 'exact_test_seconds': round(t_ex, 3),
               'completions': 2 ** n, 'pages_exact_oracle': 2, 'cert_hier_S1_pages': run.pages,
               'OPT_abs': opt[0] if opt[0] is not None and opt[1] is not None else run.pages if n <= 12 else None,
               'loss_pages': run.pages - 2, 'key_read_once': S.key_read_once(occ), 'bag_free': S.bag_free(e, occ, dom)}
        assert st == 'exact' and E == {P} and d == P and run.pages == n + 2
        rows.append(row)
        print('loss', json.dumps(row), flush=True)
    return rows


def part_qsat2():
    rng = random.Random(99)
    rows = []
    shapes = ((2, 1), (2, 2)) if QUICK else ((1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1))
    for n, m in shapes:
        done = {True: 0, False: 0}
        tries = 0
        while min(done.values()) < (1 if QUICK else 2) and tries < 400:
            tries += 1
            terms = [[rng.choice((1, -1)) * v for v in rng.sample(range(1, n + m + 1), min(3, n + m))]
                     for _ in range(rng.randint(2, 5))]
            truth = R.brute_qsat2(terms, n, m)
            g = R.qsat_gadget(terms, n, m)
            if g is None or done[truth] >= (1 if QUICK else 2):
                continue
            done[truth] += 1
            xml, (pk, nk, yk), req, K = g
            tree, _ = C.compile_xml(xml, f'qsat_{n}_{m}_{tries}', W)
            e = C.Engine(tree, (), 16)
            dom = {k: ['t', 'c'] for k in tree.keys}
            rootp = e.root.child
            permit = e.pages[rootp].slots[0].child
            t0 = time.time()
            found, cuts = None, 0
            for size in range(0, n + 1):
                for q in itertools.combinations(range(len(e.keys)), size):
                    cuts += 1
                    st, vals, _ = S.exact_set(e, req, {rootp, permit}, q, dom, stop_at=2, cap=1 << 20)
                    if vals == {P}:
                        found = 2 + size
                        break
                if found:
                    break
            t_sem = time.time() - t0
            t0 = time.time()
            opt = S.optimal_cut(e, req)
            t_abs = time.time() - t0
            d, _, run, _ = S.prove(e, req, 'S1')
            row = {'exists_vars': n, 'forall_vars': m, 'terms': terms, 'formula_true': truth, 'budget_K': K,
                   'semantic_certificate_within_K': found, 'cuts_enumerated': cuts,
                   'semantic_search_seconds': round(t_sem, 3), 'OPT_abs': opt[0],
                   'OPT_abs_seconds': round(t_abs, 3), 'cert_hier_S1_pages': run.pages}
            assert (found is not None) == truth and d == P
            rows.append(row)
            print('qsat', json.dumps(row), flush=True)
    return rows


def main():
    t0 = time.time()
    res = {'meta': {'generic_solver_budget_seconds': BUDGET, 'fan_out': 16, 'quick': QUICK},
           'vertex_cover': part_vertex_cover(), 'exact_stop': part_exact_stop(),
           'linear_loss': part_linear_loss(), 'qsat2': part_qsat2()}
    res['meta']['seconds'] = round(time.time() - t0, 1)
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps(res, indent=1), encoding='utf-8')
    print('seconds', res['meta']['seconds'])


if __name__ == '__main__':
    main()
