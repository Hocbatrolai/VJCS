import sys; sys.dont_write_bytecode = True
r"""U1 golden vectors for the Lean 4 formalisation (U5) and the Java / Rust verifiers (U3).

Everything is produced by the trusted core (src/u1_algebra.py) and the reference semantics
(src/u1_compiler.py) from fixed seeds, so build() is deterministic and test_u1_all.py can
regenerate the file and compare.  Sections:

  values        V6, phi, psi, swap, the Kleene connectives, Table 4 and Tables 6-7
  folds         the ten families: states, unit, full operation table, gamma, final,
                absorbing states, NA-strictness; combined values of all short sequences
  lemma5        phi(unit) per family, every lifted mask LM_p(v), the trap counterexample
  proposition6  kappa_P, kappa_D, the counterexample of item 2, the IAM / Cedar table
  theorem1      small stores with sample cuts: V(C), E(C) and the value of the standard
  theorem7      the fixed cases: decision, obligations under first / fc / all, engine profiles
                and (when experiment E1 has been run) what the two engines returned
  certificates  honest certificates with their manifests and request views, and forged
                variants with the reason the checker gives

Pages and support pages are canonical JSON (sorted keys, separators ',' and ':', UTF-8);
a page is identified by the SHA-256 of these bytes.

Output: results/u1_golden_vectors.json
Run:    python -I -B -X utf8 export_golden_vectors.py
"""
import itertools
import json
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u1_algebra as A  # noqa: E402
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
import u1_engines as G  # noqa: E402
import u1_cases as K  # noqa: E402
import u1_xml as X  # noqa: E402
from u1_algebra import NA, P, D, T, F, U, ALGS, V6  # noqa: E402

OUT = HERE / 'results' / 'u1_golden_vectors.json'
E1 = HERE / 'results' / 'u1_e1_engine_and_obligation_parity.json'
W = C.WORK / 'golden'
OOA_PAIRS = [(F, NA)] + [(T, v) for v in V6] + [(U, v) for v in (NA, A.IP, A.ID, A.IDP)]


def contribution(alg, t, v):
    if alg.name == 'OOA':
        return 'N' if t == F else 'E' if t == U else '1:' + v
    return alg.gamma(v)


def states(alg):
    seen = [alg.unit]
    for t, v in (OOA_PAIRS if alg.name == 'OOA' else [(T, v) for v in V6]):
        s = contribution(alg, t, v)
        if s not in seen:
            seen.append(s)
    grew = True
    while grew:
        grew = False
        for a, b in itertools.product(list(seen), repeat=2):
            s = alg.op(a, b)
            if s not in seen:
                seen.append(s)
                grew = True
    return seen


def combined(alg, children):
    acc = alg.unit
    for t, v in children:
        acc = alg.op(acc, contribution(alg, t, v))
    return alg.final(acc)


def part_values():
    return {
        'V6': list(V6), 'phi': A.PHI, 'psi': A.PSI, 'swap': A.SWAP,
        'and3': [[a, b, A.and3(a, b)] for a in (T, F, U) for b in (T, F, U)],
        'or3': [[a, b, A.or3(a, b)] for a in (T, F, U) for b in (T, F, U)],
        'not3': A.NOT3,
        'table4_rule': [[tv, cv, e, A.rule_value(tv, cv, e)] for tv in (T, F, U) for cv in (None, T, F, U)
                        for e in (P, D)],
        'table7_policy': [[tv, c, A.table7(tv, c)] for tv in (T, F, U) for c in V6],
    }


def part_folds():
    out = {}
    for name, alg in ALGS.items():
        st = states(alg)
        row = {'states': st, 'unit': alg.unit, 'na_strict': A.NA_STRICT[name],
               'op': {a: {b: alg.op(a, b) for b in st} for a in st},
               'final': {a: alg.final(a) for a in st},
               'absorbing': [a for a in st if alg.absorbing(a)],
               'ends_document_order_walk': [a for a in st if alg.walk_abs(a)]}
        if name == 'OOA':
            row['gamma_of_target_and_value'] = [[t, v, contribution(alg, t, v)] for t, v in OOA_PAIRS]
            row['combined'] = [[list(map(list, seq)), combined(alg, seq)]
                               for n in range(3) for seq in itertools.product(OOA_PAIRS, repeat=n)]
        else:
            row['gamma'] = {v: alg.gamma(v) for v in V6}
            row['combined'] = [[list(seq), combined(alg, [(T, v) for v in seq])]
                               for n in range(4) for seq in itertools.product(V6, repeat=n)]
        out[name] = row
    return out


def lifted_mask(a, p, tvs, fallible):
    """LM_p(v) for a vertex of family a under the parent fold p (None: the root)."""
    c0 = ALGS[a].final(ALGS[a].unit)
    vT = frozenset({c0} | ({A.PSI[c0]} if (fallible and c0 in (P, D)) else set()))
    vset = (vT if T in tvs else frozenset()) | (frozenset(A.PSI[v] for v in vT) if U in tvs else frozenset()) \
        | (frozenset({NA}) if F in tvs else frozenset())
    return sorted(A.contribution((frozenset(tvs), vT, vset), p, 'p'))


def trap_policy():
    role = X.key('s', 'role')
    xml = X.doc(X.pset('trap', 'DUP', [
        X.policy('pa', 'FA', [X.rule('ra', 'P', tgt=X.target([[X.match(role, 'a')]]))]),
        X.policy('pb', 'FA', [X.rule('rb', 'P', tgt=X.target([[X.match(role, 'b')]]))])]))
    return xml, role, C.Request({role: ('c',)})


def part_lemma5():
    masks = {}
    target_sets = [''.join(s) for n in (1, 2, 3) for s in itertools.combinations('TFU', n)]
    for a in ALGS:
        for p in [None] + list(ALGS):
            for tvs in target_sets:
                for fallible in (0, 1):
                    masks[f"{a}|{p or 'root'}|{tvs}|{fallible}"] = lifted_mask(a, p, tvs, fallible)
    xml, role, req = trap_policy()
    tree, _ = C.compile_xml(xml, 'golden_trap', W)
    sem = C.CE.Semantics(tree)
    trap = {'policy_xml': xml, 'request': {C.key_id(role): ['c']}, 'request_attributes_xi': [C.key_id(role)],
            'standard_decision': C.decide(tree, sem, req), 'modes': {}}
    for mode in ('naive', 'i', 'ii'):
        e = C.Engine(tree, (role,), 2, mode)
        claim = {'decision': NA, 'pages': [], 'support': {}, 'ob_mode': None, 'obligations': []}
        ok, why = A.verify(claim, e.manifest(), e.view(req))
        trap['modes'][mode] = {'root_header': e.root_hdr, 'V_of_empty_cut': sorted(e.cut(req).values()),
                               'S1_decision': S.prove(e, req, 'S1')[0],
                               'checker_accepts_NotApplicable_with_zero_pages': ok, 'checker_reason': why}
    return {'final_of_unit': {a: ALGS[a].final(ALGS[a].unit) for a in ALGS},
            'na_strict': dict(A.NA_STRICT),
            'lifted_mask__family|parent|static_target_values|own_expression_can_fail': masks,
            'trap': trap}


def prop6_counterexample():
    km = X.key('s', 'missing')
    ka = X.key('s', 'a')
    out = {}
    for alg in ('PO', 'DUP'):
        xml = X.doc(X.pset('s', alg, [X.policy('p', 'FA', [X.rule('r', 'P', tgt=X.target([[X.match(ka, 'x')]]))])],
                           tgt=X.target([[X.match(km, 'm', True)]])))
        tree, _ = C.compile_xml(xml, 'golden_p6_' + alg, W)
        e = C.Engine(tree, (), 2, 'ii')
        req = C.Request({ka: ('a',)})
        cut = S.make_cut(e, req, set(e.pages), [e.kidx[ka]])      # every page open, the target key unread
        out[alg] = {'policy_xml': xml, 'request': {C.key_id(ka): ['a']}, 'read_keys': [C.key_id(ka)],
                    'opened': 'every page', 'V': sorted(cut.values()),
                    'standard_value_on_the_request': C.decide(tree, C.CE.Semantics(tree), req)}
    return out


def part_prop6():
    kp = {v: (P if v == P else D) for v in V6}
    kd = {v: (D if v == D else P) for v in V6}
    n = 0
    for k in range(5):
        for seq in itertools.product(V6, repeat=k):
            kids = [(T, v) for v in seq]
            assert combined(ALGS['DUP'], kids) == kp[combined(ALGS['PO'], kids)]
            assert combined(ALGS['PUD'], kids) == kd[combined(ALGS['DO'], kids)]
            n += 1
    iam = []
    for k in range(4):
        for seq in itertools.product((NA, P, D), repeat=k):
            inner = combined(ALGS['DO'], [(T, v) for v in seq])
            iam.append([list(seq), combined(ALGS['DUP'], [(T, inner)])])
    return {'kappa_P': kp, 'kappa_D': kd, 'identity_checked_on_sequences': n,
            'counterexample_item2': prop6_counterexample(),
            'iam_cedar__statements_to_decision': iam}


def _view(e, req, read):
    return {kid: [A.enc(v) for v in bag] for kid, bag in e.view(req, read).items()}


def _bags(req):
    return {C.key_id(k): [A.enc(v) for v in b] for k, b in sorted(req.bags.items(), key=lambda kv: C.key_id(kv[0]))}


def part_theorem1():
    rng = random.Random(20261212)
    out = []
    for it in range(6):
        xml, keys = X.random_policy(rng, depth=rng.choice((1, 2)), width=3, n_keys=3)
        tree, _ = C.compile_xml(xml, f'golden_t1_{it}', W)
        sem = C.CE.Semantics(tree)
        e = C.Engine(tree, (), 2, 'ii')
        dom = {k: ['a', 'b', 'c', 'z'] for k in list(tree.keys) + list(tree.ob_keys)}
        store = {'policy_xml': xml, 'fan_out': 2, 'mode': 'ii', 'manifest': e.manifest(),
                 'pages': {pid: e.raw[pid].decode('utf-8') for pid in sorted(e.pages)}, 'cuts': []}
        for r in X.random_requests(rng, keys, 3):
            d = C.decide(tree, sem, r)
            for _ in range(4):
                opened, todo = set(), [e.root]
                while todo:
                    s = todo.pop()
                    if rng.random() < 0.6:
                        opened.add(s.child)
                        todo += e.pages[s.child].slots
                read = [i for i in e.free if rng.random() < 0.5]
                cut = S.make_cut(e, r, opened, read)
                status, exact, occ = S.exact_set(e, r, opened, read, dom)
                store['cuts'].append({
                    'request': _bags(r), 'opened': sorted(opened), 'read_keys': [e.kid[i] for i in read],
                    'V': sorted(cut.values()), 'E': sorted(exact), 'E_status': status,
                    'standard_value': d, 'key_read_once': S.key_read_once(occ), 'bag_free': S.bag_free(e, occ, dom)})
        out.append(store)
    return out


def _inst(xs):
    return [[k, i, [list(p) for p in a]] for k, i, a in xs]


def part_theorem7():
    recorded = {}
    if E1.exists():
        recorded = json.loads(E1.read_text(encoding='utf-8')).get('cases', {}).get('table', {})
    out = {}
    for nm, (xml, reqs) in K.cases().items():
        tree, _ = C.compile_xml(xml, 'golden_case_' + nm, W)
        sem = C.CE.Semantics(tree)
        rows = []
        for i, r in enumerate(reqs):
            vals, tv = C.node_values(tree, sem, r, True)
            d = vals[tree.root]
            pd = d in (P, D)
            bp, bo = G.balana_eval(tree, sem, r)
            ap, ao = G.authzforce_profile(tree, sem, r)
            row = {'request': _bags(r), 'standard': d,
                   'first': _inst(C.ref_obligations(tree, vals, tv, r, 'first')) if pd else [],
                   'fc': _inst(C.ref_obligations(tree, vals, tv, r, 'fc')) if pd else [],
                   'all': _inst(C.ref_obligations(tree, vals, tv, r, 'all')) if pd else [],
                   'balana_profile': [bp, _inst(bo)], 'authzforce_profile': [ap, _inst(ao)]}
            rec = recorded.get(nm, {}).get('rows', [])
            if i < len(rec):
                for kind in ('balana', 'authzforce'):
                    if kind in rec[i]:
                        row[kind + '_engine_returned'] = rec[i][kind]
            rows.append(row)
        out[nm] = {'policy_xml': xml, 'rows': rows}
        for kind in ('balana', 'authzforce'):
            if isinstance(recorded.get(nm, {}).get(kind), str):
                out[nm][kind + '_engine_returned'] = recorded[nm][kind]
    return out


def part_certificates():
    out = []
    picks = [('ob_do_two_deny', 0), ('ob_po_two_permit', 0), ('ob_dup_no_permit', 0), ('fc_po_second_carries', 0),
             ('f5_failopen_pud', 1), ('b4_do_indeterminate_then_deny', 1)]
    cases = K.cases()
    for nm, i in picks:
        if nm not in cases:
            continue
        xml, reqs = cases[nm]
        r = reqs[min(i, len(reqs) - 1)]
        tree, _ = C.compile_xml(xml, 'golden_cert_' + nm, W)
        e = C.Engine(tree, (), 2, 'ii')
        for mode in ('first', 'fc', 'all'):
            d, obs, run, _ = S.prove(e, r, 'S1', mode)
            cert = e.certificate(run.cut, r, d, run.read, mode, obs)
            man, view = e.manifest(mode), e.view(r, run.read)
            ok, why = A.verify(cert, man, view)
            entry = {'case': nm, 'policy_xml': xml, 'request': _bags(r), 'mode': mode, 'manifest': man,
                     'request_view': _view(e, r, run.read),
                     'certificate': {'decision': d, 'pages': [p.decode('utf-8') for p in cert['pages']],
                                     'support': {k: v.decode('utf-8') for k, v in cert['support'].items()},
                                     'ob_mode': mode, 'obligations': _inst(obs)},
                     'accepted': ok, 'forged': []}
            assert ok, (nm, mode, why)

            def forged(tag, c2, e=e, man=man, view=view, entry=entry):
                ok2, why2 = A.verify(c2, man, view)
                entry['forged'].append({'change': tag, 'accepted': ok2, 'reason': why2})

            forged('decision flipped', dict(cert, decision=A.SWAP[d] if d in (P, D) else P))
            forged('spurious obligation added', dict(cert, obligations=[list(o) for o in obs] + [['O', 'zz-forged', []]]))
            if obs:
                forged('obligations stripped', dict(cert, obligations=[]))
            forged('decision-only against a pinned manifest', dict(cert, ob_mode=None, obligations=[]))
            other = 'all' if mode != 'all' else 'first'
            forged('other witness semantics claimed', dict(cert, ob_mode=other))
            if len(cert['pages']) > 1:
                forged('deepest page withheld', dict(cert, pages=cert['pages'][:-1]))
            if cert['pages']:
                tampered = cert['pages'][-1].replace(b'"salt":"', b'"salt":"0', 1)
                forged('last page tampered', dict(cert, pages=cert['pages'][:-1] + [tampered]))
            out.append(entry)
    return out


def build():
    return {'meta': {'what': 'U1 golden vectors', 'core': 'src/u1_algebra.py',
                     'page_bytes': "canonical JSON: sorted keys, separators ',' ':' , UTF-8; id = SHA-256 hex",
                     'statements': 'U1_FORMAL_THEORY_AND_PROOFS.md'},
            'values': part_values(), 'folds': part_folds(), 'lemma5': part_lemma5(),
            'proposition6': part_prop6(), 'theorem1': part_theorem1(), 'theorem7': part_theorem7(),
            'certificates': part_certificates()}


def dumps(obj):
    return json.dumps(obj, ensure_ascii=False, indent=1, sort_keys=False)


def main():
    doc = build()
    OUT.write_text(dumps(doc), encoding='utf-8')
    f = doc['folds']
    print('golden vectors:', OUT.name, f'{OUT.stat().st_size} bytes')
    print(' folds', len(f), 'combined sequences', sum(len(v['combined']) for v in f.values()),
          '| lifted masks', len(doc['lemma5']['lifted_mask__family|parent|static_target_values|own_expression_can_fail']),
          '| theorem1 cuts', sum(len(s['cuts']) for s in doc['theorem1']),
          '| theorem7 cases', len(doc['theorem7']), 'rows', sum(len(c['rows']) for c in doc['theorem7'].values()),
          '| certificates', len(doc['certificates']), 'forged', sum(len(c['forged']) for c in doc['certificates']))
    t = doc['lemma5']['trap']
    print(' trap: standard', t['standard_decision'], {m: (v['V_of_empty_cut'], v['checker_accepts_NotApplicable_with_zero_pages'])
                                                       for m, v in t['modes'].items()})
    print(' prop6 counterexample:', {a: v['V'] for a, v in doc['proposition6']['counterexample_item2'].items()})


if __name__ == '__main__':
    main()
