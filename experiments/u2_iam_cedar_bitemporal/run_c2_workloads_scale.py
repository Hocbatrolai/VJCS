import sys; sys.dont_write_bytecode = True
r"""U2 / Checkpoint 2b -- realistic workloads and scale for the XACML policy sets.

  w1_vs_w2   13 sets x k in {2, 16}: W1 (independent Zipf marginals, the U1 workload) against
             W2 (joint tuples of real Amazon employees, rank-mapped): B0, RB2 (the ranked lazy
             baseline of Milestone 1, binary index), S0, S1, S1D, S1H, S2, CERT*, OPT.
             The manifest bit S1H is calibrated three ways -- on the first half of W1 (as in
             U1), on the first half of W2, and on the first half of W3 -- and scored on the
             second half of W2 and of W3: does one bit per store generalise?
  w3_gpms    role-consistent requests on GPMS: decisions, pages, the cost of rule F5 and of
             obligation-complete certificates ('first'), with and without the hasOb bits.
  scale      iTrust3-20 (1,280 rules) and iTrust3-40 (2,560 rules): B0, RB2, S0, S1, S1D, S1H,
             S2 at k in {2, 16}, and a sample of requests through WSO2 Balana 1.2.29 and
             OW2 AuthzForce 21.0.1 (live JVMs; work files under 02_u2_data/work).

Output: results/u2_workloads_w2_w3_and_scale2560.json
Run:    python -I -B -X utf8 run_c2_workloads_scale.py [quick]
"""
import re
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u2_common as K  # noqa: E402
import u2_workloads as W  # noqa: E402
from u2_common import P, D  # noqa: E402

C, S, A, XC, CE = K.C, K.S, K.A, K.XC, K.CE
QUICK = 'quick' in sys.argv[1:]
OUT = K.RESULTS / ('u2_workloads_quick.json' if QUICK else 'u2_workloads_w2_w3_and_scale2560.json')
SETS13 = C.SETS11 + ['conference3-dup', 'conference3-pud']
N_DEFAULT = {'itrust3-5': 150, 'itrust3-10': 80, 'continue-a': 150, 'gpms': 60, 'hl7': 200, 'pluto3': 300, 'itrust3': 300}
ITRUST_XI = [('access-subject', 'subject-id'), ('action', 'action-id')]


def xi_of(tree, rules):
    xi = set()
    for k in tree.keys:
        cat = k.category.rsplit(':', 1)[-1].rsplit('/', 1)[-1]
        for c, aid in rules:
            if cat == c and not k.selector and (k.attr_id == aid or k.attr_id.endswith(('/' + aid, ':' + aid, '.' + aid))):
                xi.add(k)
    return frozenset(xi)


def rb2(tree, xi, reqs):
    """Mean pages of the ranked lazy baseline B2 of Milestone 1 (binary index), or None when
    the Milestone 1 engine does not know an algorithm of the tree (DUP / PUD)."""
    if any(getattr(n, 'alg', None) in ('DUP', 'PUD') for n in tree.nodes.values()):
        return None
    eng = CE.Engine(tree, XC.build_index(tree, 'header', xi))
    return round(sum(CE.run_b2(eng, r, ranked=True)[1].footprint()['pages'] for r in reqs) / len(reqs), 3)


def halves(rows):
    h = len(rows) // 2
    return rows[:h], rows[h:]


def probe(name):
    tree, path, xi = C.load_set(name)
    sem = CE.Semantics(tree)
    n = N_DEFAULT.get(name, 500)
    if QUICK:
        n = min(n, 40)
    w1 = C.requests(tree, xi, n)
    w2 = W.W2(tree, xi).requests(n)
    w3 = W.W3(tree, xi).requests(n)
    out = {'requests': n, 'keys': len(tree.keys),
           'dependence': {'W1': W.dependence(w1, tree.keys), 'W2': W.dependence(w2, tree.keys), 'W3': W.dependence(w3, tree.keys)}}
    for k in (2, 16):
        t0 = time.time()
        e = C.Engine(tree, xi, k, 'ii')
        r1, s1 = W.measure(tree, sem, e, w1)
        r2, s2 = W.measure(tree, sem, e, w2)
        r3, s3 = W.measure(tree, sem, e, w3, opt=False)
        if k == 2:
            for s, reqs in ((s1, w1), (s2, w2), (s3, w3)):
                s['mean_pages']['RB2'] = rb2(tree, xi, reqs)
        cal = {'W1': halves(r1)[0], 'W2': halves(r2)[0], 'W3': halves(r3)[0]}
        ev = {'W1': halves(r1)[1], 'W2': halves(r2)[1], 'W3': halves(r3)[1]}
        bits = {f'{a}->{b}': W.s1h(cal[a], ev[b]) for a in ('W1', 'W2', 'W3') for b in ('W1', 'W2', 'W3')}
        for s, rr in ((s1, r1), (s2, r2), (s3, r3)):
            s['mean_pages']['S1H'] = W.s1h(halves(rr)[0], halves(rr)[1])['S1H']
            if 'OPT' in s['mean_pages'] and s['mean_pages']['OPT']:
                tot = {c: sum(x[c] for x in rr) for c in ('S1', 'S1D', 'CERT*', 'OPT')}
                s['gap_to_OPT_percent'] = {c: round(100 * (tot[c] - tot['OPT']) / tot['OPT'], 2) for c in ('S1', 'S1D', 'CERT*')}
        out[str(k)] = {'W1': s1, 'W2': s2, 'W3': s3, 'S1H': bits, 'index_pages': len(e.pages), 'seconds': round(time.time() - t0, 1)}
        print(f'{name:22s} k={k:2d} W1 {s1["mean_pages"]} | W2 {s2["mean_pages"]} | bit W1->W2 '
              f'{bits["W1->W2"]["S1H_is_best"]} W2->W2 {bits["W2->W2"]["S1H_is_best"]} W1->W3 {bits["W1->W3"]["S1H_is_best"]} '
              f'| wrong {s1["wrong_decisions"] + s2["wrong_decisions"] + s3["wrong_decisions"]} | {out[str(k)]["seconds"]}s', flush=True)
    return out


def part_gpms():
    tree, path, xi = C.load_set('gpms')
    sem = CE.Semantics(tree)
    n = 40 if QUICK else 400
    obs = [o for nd in tree.nodes.values() for o in nd.obs]
    res = {'requests': n, 'rules': tree.stats['rules'],
           'obligation_expressions': {'total': len(obs), 'obligations': sum(o.kind == 'O' for o in obs), 'advice': sum(o.kind == 'A' for o in obs),
                                      'reading_attributes': sum(bool(o.keys()) for o in obs),
                                      'can_be_indeterminate': sum(not o.total() for o in obs)}}
    for lab, reqs in (('W1', C.requests(tree, xi, n)), ('W3', W.W3(tree, xi).requests(n))):
        row = {}
        for k in (2, 16):
            e = C.Engine(tree, xi, k, 'ii')
            e0 = C.Engine(tree, xi, k, 'ii', ob=False)
            man = e.manifest('first')
            acc, dec = Counter(), Counter()
            for r in reqs:
                vals, tv = C.node_values(tree, sem, r, True)
                want = vals[tree.root]
                ref = C.ref_obligations(tree, vals, tv, r, 'first') if want in (P, D) else []
                dec[A.PHI[want]] += 1
                acc['f5_indeterminate'] += A.PHI[want] == 'I' and A.PHI[C.decide(tree, sem, r, False)] != 'I'
                d0 = S.prove(e0, r, 'S1')
                acc['pages_no_expressions'] += d0[2].pages
                for bits in (True, False):
                    d, o, run, at = S.prove(e, r, 'S1', 'first', bits)
                    tag = 'bits' if bits else 'nobits'
                    acc[f'wrong_decision_{tag}'] += d != want
                    acc[f'wrong_obligations_{tag}'] += [list(map(A._plain, x)) for x in (o or [])] != [list(map(A._plain, x)) for x in ref]
                    acc[f'pages_decision_{tag}'] += at
                    acc[f'pages_total_{tag}'] += run.pages
                    if bits:
                        cert = e.certificate(run.cut, r, d, run.read, 'first', o)
                        ok, _ = A.verify(cert, man, e.view(r, run.read))
                        acc['rejected'] += not ok
                        acc['with_obligations'] += bool(ref)
                        acc['pd'] += want in (P, D)
                        ds = S.prove(e, r, 'S1D', 'first', True)
                        acc['pages_total_S1D'] += ds[2].pages
                        dd = S.prove(e, r, 'S1', 'first', True, doc=True)       # document-order pick
                        acc['pages_total_doc'] += dd[2].pages
                        acc['wrong_doc'] += dd[0] != want or \
                            [list(map(A._plain, x)) for x in (dd[1] or [])] != [list(map(A._plain, x)) for x in ref]
            m = lambda key: round(acc[key] / n, 3)  # noqa: E731
            row[str(k)] = {'decisions': dict(dec), 'permit_or_deny': acc['pd'], 'requests_with_obligations': acc['with_obligations'],
                           'decisions_made_indeterminate_by_F5': acc['f5_indeterminate'],
                           'wrong_decisions': acc['wrong_decision_bits'] + acc['wrong_decision_nobits'] + acc['wrong_doc'],
                           'wrong_obligation_sets': acc['wrong_obligations_bits'] + acc['wrong_obligations_nobits'],
                           'certificates_rejected': acc['rejected'],
                           'mean_pages': {'S1_pages_without_expressions': m('pages_no_expressions'),
                                          'S1_decision': m('pages_decision_bits'),
                                          'S1_decision_and_obligations_with_hasOb': m('pages_total_bits'),
                                          'S1_decision_and_obligations_without_hasOb': m('pages_total_nobits'),
                                          'S1D_decision_and_obligations_with_hasOb': m('pages_total_S1D'),
                                          'S1_document_order_decision_and_obligations': m('pages_total_doc')},
                           'F5_cost_pages': round((acc['pages_decision_bits'] - acc['pages_no_expressions']) / n, 3),
                           'extra_pages_for_obligations': {'with_hasOb': round((acc['pages_total_bits'] - acc['pages_decision_bits']) / n, 3),
                                                           'without_hasOb': round((acc['pages_total_nobits'] - acc['pages_decision_nobits']) / n, 3)}}
            print('gpms', lab, k, row[str(k)], flush=True)
        res[lab] = row
    return res


def part_scale():
    import u1_engines as E
    assert K.SEALED not in E.WORK.parents and K.U1 not in E.WORK.parents
    res = {}
    for name in ('itrust3-20', 'itrust3-40'):
        path = C.DATA / 'xacml_policies_xpa' / f'{name}.xml'
        t0 = time.time()
        tree = C.compile_files([path], name=name)
        xi = xi_of(tree, ITRUST_XI)
        sem = CE.Semantics(tree)
        ids = Counter(re.findall(r'RuleId="([^"]+)"', path.read_text(encoding='utf-8')))
        row = {'rules': tree.stats['rules'], 'policies': tree.stats['policies'], 'policy_sets': tree.stats['policy_sets'],
               'file_bytes': path.stat().st_size, 'compile_seconds': round(time.time() - t0, 2),
               'rule_ids': {'distinct': len(ids), 'used_more_than_once': sum(v > 1 for v in ids.values())}}
        n = 30 if QUICK else 200
        w1 = C.requests(tree, xi, n)
        w2 = W.W2(tree, xi).requests(n)
        w3 = W.W3(tree, xi).requests(n)
        for k in (2, 16):
            t1 = time.time()
            e = C.Engine(tree, xi, k, 'ii')
            build = time.time() - t1
            sub = {'index_pages': len(e.pages), 'pages_with_support': e.totals['pages'], 'index_bytes': sum(pg.size for pg in e.pages.values()),
                   'depth': 1 + max(e.depth.values()), 'build_seconds': round(build, 2)}
            for lab, reqs in (('W1', w1), ('W2', w2), ('W3', w3)):
                rr, s = W.measure(tree, sem, e, reqs, offline=False)
                if k == 2:
                    s['mean_pages']['RB2'] = rb2(tree, xi, reqs)
                s['mean_pages']['S1H'] = W.s1h(halves(rr)[0], halves(rr)[1])['S1H']
                s['S1H'] = W.s1h(halves(rr)[0], halves(rr)[1])
                sub[lab] = s
            row[str(k)] = sub
            print(name, k, {x: sub[x]['mean_pages'] for x in ('W1', 'W2', 'W3')}, sub['index_pages'], flush=True)
        # live engines on a sample
        half = 10 if QUICK else 50
        sample = w1[:half] + w3[:half]                       # W1 is mostly NotApplicable here, W3 mostly Permit
        lines = [E.xml_of(r, tree) for r in sample]
        e16 = C.Engine(tree, xi, 16, 'ii')
        cert = [S.prove(e16, r, 'S1')[0] for r in sample]
        eng = {}
        for kind in ('balana', 'authzforce'):
            t2 = time.time()
            try:
                got = E.run_engine(kind, path, lines, f'u2_{name}')
            except RuntimeError as ex:
                eng[kind] = {'refused': E.refusal(ex)}
                continue
            prof = E.balana_eval if kind == 'balana' else E.authzforce_profile
            eng[kind] = {'requests': len(sample),
                         'engine_equals_profile': sum(g['dec'] == prof(tree, sem, r)[0] for g, r in zip(got, sample)),
                         'engine_class_equals_certificate': sum(E.phi(g['dec']) == E.phi(d) for g, d in zip(got, cert)),
                         'decisions': dict(Counter(E.phi(g['dec']) for g in got)),
                         'seconds_load_and_evaluate': round(time.time() - t2, 1)}
        row['engines'] = eng
        print(name, 'engines', eng, flush=True)
        res[name] = row
    return res


def main():
    t0 = time.time()
    res = {'meta': {'quick': QUICK, 'header_mode': 'ii', 'seed': C.SEED,
                    'W2': 'bootstrap of joint Amazon rows, rank-preserving map into the policy domains',
                    'W3': 'rule-guided role-consistent requests', 'RB2': 'Milestone 1 run_b2(ranked=True), binary index only'},
           'w1_vs_w2': {}}
    for name in (SETS13[:4] if QUICK else SETS13):
        res['w1_vs_w2'][name] = probe(name)
    conf = [(n, k) for n in res['w1_vs_w2'] for k in ('2', '16')]
    gen = {}
    for pair in ('W1->W1', 'W1->W2', 'W2->W2', 'W1->W3', 'W3->W3', 'W2->W3'):
        rows = [res['w1_vs_w2'][n][k]['S1H'][pair] for n, k in conf]
        gen[pair] = {'configurations': len(rows), 'bit_picks_the_better': sum(r['S1H_is_best'] for r in rows),
                     'max_regret_pages': max(r['regret_pages'] for r in rows),
                     'losers': [f'{n}@k{k}' for (n, k), r in zip(conf, rows) if not r['S1H_is_best']]}
    res['s1h_generalisation'] = gen
    res['wrong_decisions_total'] = sum(res['w1_vs_w2'][n][k][w]['wrong_decisions'] for n, k in conf for w in ('W1', 'W2', 'W3'))
    print('S1H', gen, flush=True)
    res['w3_gpms'] = part_gpms()
    res['scale'] = part_scale()
    res['meta']['seconds'] = round(time.time() - t0, 1)
    K.dump(OUT, res)
    print('seconds', res['meta']['seconds'])


if __name__ == '__main__':
    main()
