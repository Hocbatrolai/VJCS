import sys; sys.dont_write_bytecode = True
r"""U1 / E1 -- decisions AND obligations against AuthzForce 21.0.1 and Balana 1.2.29.

Parts (all written to results/u1_e1_engine_and_obligation_parity.json):

  real     the eleven policy sets, conference3-dup and conference3-pud: engine decision against
           the reference (AuthzForce: the standard; Balana: the profile D1-D13 with the DUP/PUD
           extension), engine obligations and advice against the witness semantics of that
           engine (Balana 'first', AuthzForce 'fc'), and Cert-Hier (S1, k = 16, fix (ii))
           against the reference for the three semantics, every certificate re-checked;
  trap     the NA-lifting trap of U0 (one real vertex switched to DUP / PUD): naive headers
           against fix (ii), and both engines on the exported switched policy;
  cases    the fixed cases of src/u1_cases.py (witness order, F5, D13, fail-open, OOA);
  fuzz     random XACML 3.0 policies with obligations, both engines; legacy identifiers, Balana;
  facpl    the five FACPL e-health sets: originals and exported normal forms.

Run:  python -I -B -X utf8 run_e1_engine_parity.py [quick]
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
import u1_engines as G  # noqa: E402
import u1_search as S  # noqa: E402
import u1_xml as X  # noqa: E402
import u1_cases as K  # noqa: E402
from u1_algebra import P, D  # noqa: E402

CE = C.CE
QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
N_REAL = 200 if QUICK else 1000
OUT = HERE / 'results' / 'u1_e1_engine_and_obligation_parity.json'
TRAP_SETS = ['kmarket-hier', 'fedora-rule3', 'hl7', 'pluto3', 'conference3', 'itrust3', 'gpms', 'continue-a']


def compare_engine(kind, tree, sem, reqs, rows, st, examples, tag):
    """Engine answers against the profile of that engine (decision and obligations), and the
    profile against the standard."""
    profile = G.balana_eval if kind == 'balana' else G.authzforce_profile
    sealed = kind == 'balana' and not any(getattr(n, 'alg', None) in ('DUP', 'PUD') for n in tree.nodes.values())
    for r, g in zip(reqs, rows):
        vals, tv = C.node_values(tree, sem, r, True)
        d = vals[tree.root]
        pred, want = profile(tree, sem, r)
        st['requests'] += 1
        ok = g['dec'] == pred
        st['decision_ok'] += ok
        st['profile_decision_differs_from_standard'] += G.phi(pred) != G.phi(d)
        if sealed:                       # the sealed Milestone 1 function, read-only cross-check
            v = CE.exact_balana(tree, sem, r)
            st['sealed_exact_balana_compared'] += 1
            st['sealed_exact_balana_agrees'] += ('I' if v == CE.I0 else v) == G.balana_eval(tree, sem, r, True)[0]
            st['m1_profile_type_corrected_D8_PO'] += ('I' if v == CE.I0 else v) != pred
        if not ok:
            examples.append({'where': tag, 'engine': kind, 'kind': 'decision', 'got': g['dec'], 'reference': pred,
                             'request': str(r.signature())[:300]})
        if g['dec'] in (P, D):
            st['obligation_compared'] += 1
            st['obligation_nonempty'] += bool(want)
            good = g['items'] == want
            st['obligation_ok'] += good
            if not good:
                examples.append({'where': tag, 'engine': kind, 'kind': 'obligation', 'got': str(g['items'])[:300],
                                 'reference': str(want)[:300], 'request': str(r.signature())[:300]})
            if g['dec'] == d:            # same decision as the standard: is the duty set the same?
                first = C.ref_obligations(tree, vals, tv, r, 'first')
                st['same_decision_as_standard'] += 1
                st['duties_differ_from_standard_first'] += g['items'] != first
                st['standard_duty_missing'] += any(o not in g['items'] for o in first)
                st['duty_beyond_standard_first'] += any(o not in first for o in g['items'])


def run_both(tree, sem, path, reqs, tag, name=None, wire=True, kinds=('balana', 'authzforce')):
    out, examples = {}, []
    lines = [G.xml_of(r, tree if wire else None) for r in reqs]
    xpath = any(k.selector for k in tree.keys) or any(k.selector for k in getattr(tree, 'ob_keys', ()))
    for kind in kinds:
        pol = path
        if kind == 'authzforce' and name == 'hl7':
            pol = G.strict_copy(path, name)
        try:
            rows = G.run_engine(kind, pol, lines, tag, xpath)
        except RuntimeError as ex:
            out[kind] = {'refused': G.AZ_OUT_OF_SCOPE.get(name) if kind == 'authzforce' and name in G.AZ_OUT_OF_SCOPE
                         else G.refusal(ex)}
            continue
        st = Counter()
        compare_engine(kind, tree, sem, reqs, rows, st, examples, tag)
        out[kind] = dict(st)
    return out, examples


def cert_hier(tree, sem, xi, reqs, k=16):
    """Cert-Hier (S1, fix (ii)) against the reference, for the three witness semantics."""
    e = C.Engine(tree, xi, k, 'ii')
    man = e.manifest()
    st = Counter()
    for r in reqs:
        vals, tv = C.node_values(tree, sem, r, True)
        d = vals[tree.root]
        for mode in ('first', 'fc', 'all'):
            dd, obs, run, _ = S.prove(e, r, 'S1', mode)
            want = C.ref_obligations(tree, vals, tv, r, mode) if d in (P, D) else []
            st['runs'] += 1
            st['decision_ok'] += dd == d
            st['obligation_ok'] += obs == want
            ok, _ = A.verify(e.certificate(run.cut, r, dd, run.read, mode, obs), man, e.view(r, run.read))
            st['certificate_accepted'] += ok
        first = C.ref_obligations(tree, vals, tv, r, 'first') if d in (P, D) else []
        st['pd'] += d in (P, D)
        st['with_obligations_first'] += bool(first)
        if d in (P, D):
            st['first_differs_from_all'] += first != C.ref_obligations(tree, vals, tv, r, 'all')
            st['first_differs_from_fc'] += first != C.ref_obligations(tree, vals, tv, r, 'fc')
    return dict(st)


def part_real():
    res, examples = {}, []
    for name in C.SETS11 + ['conference3-dup', 'conference3-pud']:
        t0 = time.time()
        tree, path, xi = C.load_set(name)
        sem = CE.Semantics(tree)
        reqs = C.requests(tree, xi, N_REAL)
        algs = Counter(n.alg + ('-ordered' if n.ordered else '') for n in tree.nodes.values()
                       if not isinstance(n, C.RuleNode))
        row = {'requests': len(reqs), 'algorithms': dict(algs),
               'expressions': sum(len(n.obs) for n in tree.nodes.values())}
        eng, ex = run_both(tree, sem, path, reqs, 'e1_' + name, name)
        row.update(eng)
        examples += ex
        row['cert_hier_S1_k16'] = cert_hier(tree, sem, xi, reqs)
        row['seconds'] = round(time.time() - t0, 1)
        res[name] = row
        print(name, json.dumps({k: v for k, v in row.items() if k != 'algorithms'})[:420], flush=True)
    return res, examples


def part_trap():
    """One real vertex with lifted constraints switched to DUP / PUD (as U0 did)."""
    res, examples = {}, []
    for name in TRAP_SETS:
        tree, path, xi = C.load_set(name)
        sem = CE.Semantics(tree)
        e0 = C.Engine(tree, xi, 2, 'naive', ob=False)
        lifted = [nid for nid, n in tree.nodes.items() if not isinstance(n, C.RuleNode)
                  and set(e0.liftc(nid)) - set(e0.own(nid))]
        if not lifted:
            res[name] = {'vertices_with_lifted_constraints': 0}
            continue
        node = min(lifted, key=lambda x: (x.count('.'), x))
        orig = tree.nodes[node].alg
        n_req = min(N_REAL, 300 if name in ('gpms', 'continue-a', 'itrust3') else 1000)
        reqs = C.requests(tree, xi, n_req, extra=False)
        row = {'vertices_with_lifted_constraints': len(lifted), 'switched': node, 'original': orig,
               'requests': n_req}
        for alg in ('DUP', 'PUD'):
            tree.nodes[node].alg = alg
            sem2 = CE.Semantics(tree)
            st = Counter()
            eng = {m: C.Engine(tree, xi, 2, m, ob=False) for m in ('naive', 'i', 'ii')}
            first_wrong = None
            for r in reqs:
                d = C.decide(tree, sem2, r, False)
                for m, e in eng.items():
                    got = S.prove(e, r, 'S0')[0]
                    st[m + '_wrong'] += got != d
                    if m == 'naive' and got != d and first_wrong is None:
                        first_wrong = f'standard {d}, naive certificate {got}'
            sub = {**{m + '_wrong': st[m + '_wrong'] for m in eng}, 'first_wrong': first_wrong}
            # both engines on the switched policy, exported to XACML 3.0
            try:
                xml = X.export_tree(tree)
                t2, p2 = C.compile_xml(xml, f'trap_{name}_{alg}', C.WORK / 'trap')
                s2 = CE.Semantics(t2)
                same = sum(C.decide(t2, s2, r, False) == C.decide(tree, sem2, r, False) for r in reqs)
                sub['exported_equivalent'] = [same, len(reqs)]
                e_naive = eng['naive']
                eng_res, ex = run_both(t2, s2, p2, reqs, f'trap_{name}_{alg}', wire=True)
                examples += ex
                sub.update(eng_res)
                if 'authzforce' in eng_res and 'refused' not in eng_res['authzforce']:
                    rows = G.run_engine('authzforce', p2, [G.xml_of(r, t2) for r in reqs], f'trap_{name}_{alg}',
                                        any(k.selector for k in t2.keys))
                    sub['naive_certificate_contradicts_authzforce'] = sum(
                        G.phi(S.prove(e_naive, r, 'S0')[0]) != g['dec'] for r, g in zip(reqs, rows))
            except X.NotExportable as ex:
                sub['exported'] = 'not exportable: ' + str(ex)
            row[alg] = sub
        tree.nodes[node].alg = orig
        res[name] = row
        print('trap', name, json.dumps(row)[:400], flush=True)
    return res, examples


def part_cases():
    st = {'balana': Counter(), 'authzforce': Counter()}
    examples, table = [], {}
    for nm, (xml, reqs) in K.cases().items():
        tree, path = C.compile_xml(xml, 'case_' + nm, C.WORK / 'cases')
        sem = CE.Semantics(tree)
        lines = [G.xml_of(r) for r in reqs]
        got = {}
        for kind in ('balana', 'authzforce'):
            try:
                got[kind] = G.run_engine(kind, path, lines, 'case')
            except RuntimeError as ex:
                st[kind]['refused_policies'] += 1
                got[kind] = None
                table.setdefault(nm, {})[kind] = 'refused: ' + G.refusal(ex)[:120]
                continue
            compare_engine(kind, tree, sem, reqs, got[kind], st[kind], examples, 'case ' + nm)
        rows = []
        for i, r in enumerate(reqs):
            vals, tv = C.node_values(tree, sem, r, True)
            d = vals[tree.root]
            ids = lambda xs: [f'{k}:{i}' for k, i, _ in xs]  # noqa: E731
            row = {'standard': d,
                   'first': ids(C.ref_obligations(tree, vals, tv, r, 'first')) if d in (P, D) else [],
                   'fc': ids(C.ref_obligations(tree, vals, tv, r, 'fc')) if d in (P, D) else [],
                   'all': ids(C.ref_obligations(tree, vals, tv, r, 'all')) if d in (P, D) else []}
            bp, bo = G.balana_eval(tree, sem, r)
            ap, ao = G.authzforce_profile(tree, sem, r)
            row['balana_profile'], row['authzforce_profile'] = [bp, ids(bo)], [ap, ids(ao)]
            for kind in ('balana', 'authzforce'):
                if got[kind]:
                    row[kind] = [got[kind][i]['dec'], ids(got[kind][i]['items'])]
            rows.append(row)
        table.setdefault(nm, {})['rows'] = rows
    return {'balana': dict(st['balana']), 'authzforce': dict(st['authzforce']), 'table': table}, examples


def part_fuzz():
    res, examples = {}, []
    plan = [('xacml3', 12 if QUICK else 150, 16, 11, False), ('legacy', 6 if QUICK else 60, 16, 12, True),
            ('xacml3-b', 0 if QUICK else 250, 16, 13, False), ('indeterminate-rich', 8 if QUICK else 150, 16, 14, False),
            ('indeterminate-rich-b', 8 if QUICK else 250, 16, 15, False)]
    for tag, n_pol, n_req, seed, legacy in plan:
        rng = random.Random(seed)
        st = {'balana': Counter(), 'authzforce': Counter()}
        for it in range(n_pol):
            if legacy:
                xml, keys = X.random_policy(rng)
            elif tag.startswith('indeterminate-rich'):
                xml, keys = X.random_policy(rng, set_algs=('DO', 'PO', 'DO', 'PO', 'FA', 'DUP', 'PUD'),
                                            rule_algs=('DO', 'PO', 'FA'), p_mbp=0.45, p_ob=0.5)
            else:
                xml, keys = X.random_policy(rng, set_algs=('DO', 'PO', 'FA', 'OOA', 'DUP', 'PUD'),
                                            rule_algs=('DO', 'PO', 'FA', 'DUP', 'PUD'))
            tree, path = C.compile_xml(xml, f'e1_{tag}_{it}', C.WORK / 'fuzz')
            sem = CE.Semantics(tree)
            reqs = X.random_requests(rng, keys, n_req)
            lines = [G.xml_of(r) for r in reqs]
            for kind in (('balana',) if legacy else ('balana', 'authzforce')):
                try:
                    rows = G.run_engine(kind, path, lines, 'e1_fuzz')
                except RuntimeError:
                    st[kind]['refused_policies'] += 1
                    continue
                st[kind]['policies'] += 1
                compare_engine(kind, tree, sem, reqs, rows, st[kind], examples, f'fuzz {tag} {it}')
        res[tag] = {'policies': n_pol, 'requests_each': n_req, 'seed': seed,
                    **{k: dict(v) for k, v in st.items() if v}}
        print('fuzz', tag, json.dumps(res[tag]), flush=True)
    return res, examples


def part_facpl():
    res, examples = {}, []
    for name in C.FACPL5:
        tree, path, xi = C.load_set(name)
        sem = CE.Semantics(tree)
        reqs = C.requests(tree, xi, N_REAL)
        row = {'requests': len(reqs)}
        orig, _ = run_both(tree, sem, path, reqs[:20], 'facpl_' + name, name)
        row['original_file'] = {k: ('refused: ' + v['refused'][:160] if 'refused' in v else v) for k, v in orig.items()}
        try:
            xml = X.export_tree(tree)
            t2, p2 = C.compile_xml(xml, f'facpl_{name}_nf', C.WORK / 'facpl')
            s2 = CE.Semantics(t2)
            vals_same = ob_same = 0
            for r in reqs:
                v1, tv1 = C.node_values(tree, sem, r)
                v2, tv2 = C.node_values(t2, s2, r)
                vals_same += v1[tree.root] == v2[t2.root]
                ob_same += C.ref_obligations(tree, v1, tv1, r, 'all') == C.ref_obligations(t2, v2, tv2, r, 'all')
            row['normal_form_equivalent'] = {'decisions': [vals_same, len(reqs)], 'obligations': [ob_same, len(reqs)]}
            eng, ex = run_both(t2, s2, p2, reqs, 'facpl_nf_' + name)
            examples += ex
            row['normal_form'] = eng
            row['cert_hier_S1_k16'] = cert_hier(tree, sem, xi, reqs)
        except X.NotExportable as ex:
            row['normal_form'] = 'not exportable: ' + str(ex)
        res[name] = row
        print('facpl', name, json.dumps(row)[:600], flush=True)
    return res, examples


def main():
    t0 = time.time()
    out = {'meta': {'engines': 'OW2 AuthzForce CE Core PDP 21.0.1; WSO2 Balana 1.2.29', 'requests_per_set': N_REAL,
                    'profiles': {'balana': 'D1-D12 (Milestone 1), D13, D4-O, DUP/PUD (u1_engines.balana_eval)',
                                 'authzforce': 'AZ-TYPE, AZ-FC (u1_engines.authzforce_profile)'},
                    'quick': QUICK}}
    examples = []
    for nm, fn in (('real', part_real), ('trap', part_trap), ('cases', part_cases), ('fuzz', part_fuzz),
                   ('facpl', part_facpl)):
        out[nm], ex = fn()
        examples += ex
    tot = Counter()

    def walk(x):
        if isinstance(x, dict):
            for kind in ('balana', 'authzforce'):
                v = x.get(kind)
                if isinstance(v, dict) and 'requests' in v:
                    for f in ('requests', 'decision_ok', 'obligation_compared', 'obligation_ok', 'obligation_nonempty',
                              'profile_decision_differs_from_standard', 'same_decision_as_standard',
                              'duties_differ_from_standard_first', 'standard_duty_missing',
                              'duty_beyond_standard_first', 'sealed_exact_balana_compared',
                              'sealed_exact_balana_agrees', 'm1_profile_type_corrected_D8_PO'):
                        if f in v:
                            tot[kind + '_' + f] += v[f]
            for v in x.values():
                walk(v)
    walk(out)
    for kind in ('balana', 'authzforce'):
        tot[kind + '_decision_mismatches'] = tot[kind + '_requests'] - tot[kind + '_decision_ok']
        tot[kind + '_obligation_mismatches'] = tot[kind + '_obligation_compared'] - tot[kind + '_obligation_ok']
    ch = Counter()
    for part in ('real', 'facpl'):
        for row in out[part].values():
            c = row.get('cert_hier_S1_k16')
            if c:
                for f in ('runs', 'decision_ok', 'obligation_ok', 'certificate_accepted'):
                    ch[f] += c[f]
    out['summary'] = {**dict(sorted(tot.items())), 'cert_hier': dict(ch), 'mismatch_examples': examples[:40],
                      'seconds': round(time.time() - t0, 1)}
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding='utf-8')
    print(json.dumps({k: v for k, v in out['summary'].items() if k != 'mismatch_examples'}, indent=1))
    print('examples', len(examples), *[json.dumps(e)[:400] for e in examples[:8]], sep='\n')


if __name__ == '__main__':
    main()
