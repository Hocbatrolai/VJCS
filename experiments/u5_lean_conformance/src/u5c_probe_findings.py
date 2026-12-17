import sys; sys.dont_write_bytecode = True
r"""U5c probes: the two boundary conditions that the mechanisation of Theorem 3(a) and of the
cryptographic binding exposed, run on the read-only reference code of U1 and U3.

    python -I -B -X utf8 src/u5c_probe_findings.py [out.json]      (default results/u5c_probe_findings.json)

  A  Theorem 3(a), the condition-free tree form: an empty clause is an empty PO set of value
     NotApplicable, so for an unsatisfiable formula with an empty clause the U1 gadget gives
     E(C) = {NA}, not {Deny}.  (Lean: theorem3a_tree_needs_nonempty_clauses.)
  B  Split view (attack A4): a publisher key that signs two manifests for the same epoch and logs
     both under one checkpoint cosigned by every witness; the verifiers of WIRE v2.0 and v2.1
     (Python, Java, Rust) accept both bundles, because the leaf index comes from the bundle and is
     not bound to the epoch.  With the binding rule "leaf index = epoch - epoch0" exactly one of
     the two is accepted.  (Lean: split_view_without_binding, no_split_view, pep_agreement.)

Nothing of 00_u0 .. 04_u4 is written: the scratch folders of U1 / U3 are redirected by
u5b_common into 05_u5_lean_core/work/u5b, the gadget pages are compiled under work/u5c.
"""
import json
import os
import struct
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import u5b_common as B  # noqa: E402  (redirects every scratch folder of U1 / U2 / U3 under 05_u5_lean_core/work)

C, S, A, X, W, ST, R20, R21 = B.C, B.S, B.A, B.X, B.W, B.ST, B.R20, B.R21
import u1_reductions as RD  # noqa: E402  (U1, read-only)

WORK5 = B.U5 / 'work' / 'u5c'
WORK5.mkdir(parents=True, exist_ok=True)
assert B.U5 in WORK5.parents
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else B.RESULTS / 'u5c_probe_findings.json'
DN = {A.P: 'P', A.D: 'D', A.NA: 'NA'}


def name(v):
    return DN.get(v, str(v))


# ------------------------------------------------------------------ A: empty clause, tree form
def probe_empty_clause():
    rows = []
    for label, cls, n in (('one empty clause', [[]], 1), ('x1 and an empty clause', [[1], []], 1),
                          ('x1 or x2, not x1, empty clause', [[1, 2], [-1], []], 2),
                          ('control: x1 and not x1', [[1], [-1]], 1)):
        sat = RD.brute_sat(cls, n)
        row = {'case': label, 'clauses': cls, 'variables': n, 'satisfiable': sat}
        for form in (False, True):
            xml, ks = RD.cnf_gadget(cls, n, form)
            tree, _ = C.compile_xml(xml, f'u5c_cnf_{len(rows)}_{int(form)}', WORK5)
            e = C.Engine(tree, (), 16)
            req = C.Request({})
            st, E, _ = S.exact_set(e, req, set(e.pages), (), {k: ['t'] for k in tree.keys})
            V = S.make_cut(e, req, set(e.pages), ()).values()
            key = 'tree' if form else 'condition'
            row[key] = {'exact_status': st, 'E': sorted(name(x) for x in E), 'V': sorted(name(x) for x in V),
                        'E_is_Deny': E == {A.D}, 'reduction_correct': (E == {A.D}) == (not sat)}
        rows.append(row)
    return rows


# ------------------------------------------------------------------ B: split view
EPOCH0 = 0


def small_store(label, effect):
    """A first-applicable policy of two rules; the effect of the first rule differs between the
    two manifests, so the two signed roots differ."""
    from u1_xml import rule, policy, doc
    xml = doc(policy('u5c_' + label, 'FA', [rule('r1', effect), rule('r2', 'D')]))
    tree, _ = C.compile_xml(xml, 'u5c_split_' + label, WORK5)
    e = C.Engine(tree, (), 16)
    return ST.Store2.of_engine(e, 'u5c/split-view', 'xacml-3.0')


def runners():
    run = {}
    cand = {'java_v20': ('java', B.WORK / 'v20' / 'java'), 'rust_v20': ('rust', B.WORK / 'v20' / 'rust' / ('verifier' + B.EXE)),
            'java_v21': ('java', B.WORK / 'v21' / 'java'), 'rust_v21': ('rust', B.WORK / 'v21' / 'rust' / ('verifier' + B.EXE))}
    have = all((p / 'StandaloneVerifier.class').exists() if k == 'java' else p.exists() for k, p in cand.values())
    if not have:
        run, _ = B.build_all(log=lambda *a: None)
        return {k: v for k, v in run.items() if k in cand or 'shipped' in k}
    run.update(cand)
    shipped_java, shipped_rust = B.U3 / 'work' / 'java' / 'classes', B.U3 / 'work' / 'rust' / ('verifier' + B.EXE)
    if (shipped_java / 'StandaloneVerifier.class').exists():
        run['java_v20_as_shipped_by_U3'] = ('java', shipped_java)
    if shipped_rust.exists():
        run['rust_v20_as_shipped_by_U3'] = ('rust', shipped_rust)
    return run


def probe_split_view():
    log = ST.Log(prefill=7)                        # epochs 0..6 are earlier leaves of the log
    epoch = 7
    sa, sb = small_store('A', 'P'), small_store('B', 'D')
    man_a, man_b = sa.manifest(epoch=epoch), sb.manifest(epoch=epoch)
    assert man_a != man_b
    sig_a = X.ed_sign(ST.PUB_SEED, W.SIGN_CONTEXT + man_a)
    sig_b = X.ed_sign(ST.PUB_SEED, W.SIGN_CONTEXT + man_b)
    ia, ib = log.append(man_a), log.append(man_b)
    old = 7                                         # the checkpoint an enforcement point may hold pinned
    old_root = log.tree.root(old)
    tr_a, tr_b = log.evidence(ia, old=old), log.evidence(ib, old=old)   # one checkpoint, both cosigned by all witnesses
    bun_a, bun_b = W.enc_bundle(man_a, sig_a, tr_a), W.enc_bundle(man_b, sig_b, tr_b)
    trust = ST.trust(True)
    res = {'epoch': epoch, 'leaf_index_A': ia, 'leaf_index_B': ib, 'log_size': len(log.tree.leaves),
           'witnesses': len(ST.WITNESSES), 'threshold': ST.THRESHOLD,
           'manifest_A_sha256': X.sha256(man_a).hex(), 'manifest_B_sha256': X.sha256(man_b).hex(),
           'root_A': W.dec_manifest(man_a)['root']['h'].hex(), 'root_B': W.dec_manifest(man_b)['root']['h'].hex(),
           'epoch_A': W.dec_manifest(man_a)['epoch'], 'epoch_B': W.dec_manifest(man_b)['epoch']}
    verd = {}
    for nm, R in (('python_v20', R20), ('python_v21', R21)):
        for pin_label, pin in (('no pin', None), ('pinned at the older checkpoint', (old, old_root))):
            ca, ea = R.verify_bundle(trust, bun_a, pin)
            cb, eb = R.verify_bundle(trust, bun_b, pin)
            verd[f'{nm}, {pin_label}'] = [ca, cb]
    stream = W.frame('T', trust) + W.frame('B', bun_a) + W.frame('B', bun_b)
    sp = WORK5 / 'split_view_stream.bin'
    sp.write_bytes(stream)
    for nm, runner in runners().items():
        lines = B.run_stream(runner, sp)
        verd[nm + ', no pin'] = [int(x) for x in lines]
    res['verdicts'] = verd
    res['both_accepted_everywhere'] = all(v == [W.OK, W.OK] for v in verd.values())
    # the binding rule: the manifest of epoch e must be the leaf at index e - EPOCH0
    bind = {}
    for lab, man, tr in (('A', man_a, tr_a), ('B', man_b, tr_b)):
        bind[lab] = tr['index'] == W.dec_manifest(man)['epoch'] - EPOCH0
    res['binding_rule_accepts'] = bind
    res['binding_rule_accepts_exactly_one'] = sum(bind.values()) == 1
    # the U3 mutation `split_view_*` only covers a second manifest that is NOT logged
    res['u3_split_view_mutation_logs_the_second_manifest'] = False
    return res


def main():
    out = {'A_tree_form_needs_nonempty_clauses': probe_empty_clause(), 'B_split_view_without_binding': probe_split_view()}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, indent=1, ensure_ascii=False, sort_keys=True), encoding='utf-8', newline='\n')
    a = out['A_tree_form_needs_nonempty_clauses']
    b = out['B_split_view_without_binding']
    print('A:', [(r['case'], r['satisfiable'], r['condition']['E'], r['tree']['E'], r['tree']['reduction_correct']) for r in a])
    print('B: both accepted everywhere =', b['both_accepted_everywhere'], '; binding accepts exactly one =',
          b['binding_rule_accepts_exactly_one'])
    for k, v in b['verdicts'].items():
        print('  ', k, v)


if __name__ == '__main__':
    main()
