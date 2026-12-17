import sys; sys.dont_write_bytecode = True
r"""U3 acceptance tests.   python -I -B -X utf8 test_u3_all.py [quick] [T03,T09]

T01 wire v2 round trips            T09 E4 over TLS 1.3 (result file)
T02 Ed25519, RFC 9162, C2SP        T10 A1 padding and pacing (result file)
T03 three verifiers, live          T11 E5 and the header-cap ablation (result file)
T04 cross-check result file        T12 E6 concurrency and M/G/1 (result file)
T05 request view from raw request  T13 E9 SimplePIR (result file)
T06 Cedar 4.15.0 parity            T14 Azure bundle and its smoke test
T07 obligations and rule L         T15 hygiene and seal
T08 stores and Java provers

Tests on result files check what the experiments wrote; live tests rebuild and rerun a small part.
Writes results/u3_test_report.json.
"""
import collections
import hashlib
import json
import os
import random
import subprocess
import time
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
sys.path.insert(1, str(HERE))                         # the runners, imported for their generators (python -I hides the script folder)
import u3_common as U  # noqa: E402
import u3_crypto as X  # noqa: E402
import u3_wire as W  # noqa: E402
import u3_ref as R  # noqa: E402
import u3_stores as ST  # noqa: E402
import u3_harness as H  # noqa: E402
import u3_guard as G  # noqa: E402

A, C, K, S = U.A, U.C, U.K, U.S
QUICK = 'quick' in sys.argv[1:]
RES = U.RESULTS


class Checks:
    def __init__(self):
        self.n = 0

    def ok(self, cond, msg=''):
        self.n += 1
        if not cond:
            raise AssertionError(msg)

    def eq(self, a, b, msg=''):
        self.n += 1
        if a != b:
            raise AssertionError(f'{msg}: {a!r} != {b!r}')


def load(name):
    return U.load(RES / name)


# ------------------------------------------------------------------ T01
def t01(c):
    rng = random.Random(1)
    for _ in range(4000):
        n = rng.getrandbits(rng.randrange(1, 63))
        r = W.Rd(W.uv(n))
        c.eq(r.uv(), n, 'uv')
        r.end()
    for bad in (b'\x80\x00', b'\xff' * 9 + b'\x01', b'\x81', b''):
        try:
            W.Rd(bad).uv()
            c.ok(False, 'malformed uv accepted')
        except W.Bad:
            c.ok(True)
    from datetime import date
    for v in ('', 'x', 'é\U0001F600', True, False, 0, -1, 2 ** 61, -2 ** 61, date(2026, 12, 13)):
        r = W.Rd(W.enc_value(v))
        w = W.dec_value(r)
        c.ok(w == v and type(w) is type(v), 'value')
    for bad in (b'\x01\x02\xc3\x28', b'\x02\x02', b'\x05' + b'2026-02-30', b'\x04' + bytes(8), b'\x01\x02\xed\xa0'):
        try:
            W.dec_value(W.Rd(bad))
            c.ok(False, 'malformed value accepted')
        except W.Bad:
            c.ok(True)

    def norm(j):
        j = json.loads(json.dumps(j, default=lambda b: b.hex()))
        for s in j.get('slots', ()):
            s['m'] = sorted(s['m'])
            if 'lm' in s:
                s['lm'] = sorted(s['lm'])
            for key in ('own', 'lift'):
                for con in s.get(key, ()):
                    con[1] = sorted(con[1], key=lambda x: json.dumps(x))
        return j

    for name, k, mode in (('kmarket-hier', 16, 'first'), ('gpms', 2, None), ('hl7', 2, None), ('continue-a', 16, None)):
        e, st, rows = ST.u1_set(name, k, 20, mode)
        for pid, raw in e.raw.items():
            j = json.loads(raw)
            for s in j.get('slots', ()):
                s['h'] = st.hmap[s['h']].hex()
            page = st.pages[st.hmap[pid]]
            c.eq(norm(W.dec_page(page)), norm(j), f'{name} page')
            c.eq(X.page_hash(page), st.hmap[pid], 'page id')
        man = st.manifest(ob_mode=mode, ri=True, km=True)
        m = W.dec_manifest(man)
        c.eq(W.enc_manifest(m), man, 'manifest')
        for r, raw, d, cert, obs in rows:
            cb = ST.v2_cert(st, e, cert, km=True)
            c.eq(W.enc_cert(W.dec_cert(cb)), cb, 'certificate')
            attrs, parents = W.dec_request(raw)
            c.eq(W.enc_request(attrs, parents), raw, 'request')
        b = st.bundle(ST.Log(), ob_mode=mode)
        d = W.dec_bundle(b)
        c.eq(W.enc_bundle(d['manifest'], d['sig'], d['tr']), b, 'bundle')
    spec = (HERE / 'WIRE_SPEC.md').read_text(encoding='utf-8')
    for code, name in W.REASON.items():
        c.ok(name in spec, f'{name} missing from WIRE_SPEC.md')


# ------------------------------------------------------------------ T02
def t02(c):
    vs = X.rfc8032_vectors(U.EXT / 'specs' / 'rfc8032.txt')
    c.eq(len(vs), 21, 'vectors in rfc8032.txt')
    for v in vs:
        if v['alg'] == 'Ed25519':
            c.eq(X.ed_public(v['secret']), v['public'], 'public key')
            c.eq(X.ed_sign(v['secret'], v['message']), v['signature'], 'signature')
            c.ok(X.ed_verify(v['public'], v['message'], v['signature']), 'verify')
            c.ok(not X.ed_verify(v['public'], v['message'] + b'x', v['signature']), 'verify altered')
        elif v['alg'].startswith('Ed25519'):
            c.ok(not X.ed_verify(v['public'], v['message'], v['signature']), 'ctx / ph accepted as pure Ed25519')
    nmax = 24 if QUICK else 48
    t = X.Tree([X.leaf_hash(bytes([i, i ^ 5])) for i in range(nmax)])
    for n in range(1, nmax + 1):
        root = t.root(n)
        for m in range(n):
            p = t.inclusion(m, n)
            c.ok(X.verify_inclusion(m, n, t.leaves[m], p, root), 'inclusion')
            c.ok(len(p) <= max(1, (n - 1).bit_length()), 'inclusion proof length')
            if p:
                c.ok(not X.verify_inclusion(m, n, t.leaves[m], p[:-1], root), 'short proof')
                c.ok(not X.verify_inclusion(m ^ 1 if (m ^ 1) < n else (m + 1) % n, n, t.leaves[m], p, root) or n == 1, 'wrong index')
        for m in range(n + 1):
            p = t.consistency(m, n)
            c.ok(X.verify_consistency(m, n, t.root(m), root, p), 'consistency')
            if 0 < m < n:
                c.ok(not X.verify_consistency(m, n, X.sha256(t.root(m)), root, p), 'consistency with another old root')
    cp = X.sign_checkpoint(ST.ORIGIN, nmax, t.root(), ST.LOG_SEED, ST.WITNESSES, 1797120000)
    c.eq(X.verify_checkpoint(cp, ST.ORIGIN, ST.LOG_PK, ST.WIT_PKS, 2), (nmax, t.root()), 'checkpoint')
    c.ok(X.verify_checkpoint(cp, ST.ORIGIN, ST.LOG_PK, ST.WIT_PKS, 4) is None, 'threshold above the number of witnesses')
    c.ok(X.verify_checkpoint(cp.replace(b'\n\n', b'\nextension\n\n', 1), ST.ORIGIN, ST.LOG_PK, ST.WIT_PKS, 2) is None, 'extension line')
    c.ok(X.b64d('QQ==') == b'A' and X.b64d('QR==') is None and X.b64d('QQ') is None, 'canonical base64')


# ------------------------------------------------------------------ T03
def t03(c):
    import run_u31_build_and_crosscheck as X31
    H.build_java()
    H.build_rust()
    rng = random.Random(3)
    frames = [W.frame('S', pk, msg, sig) for _, pk, msg, sig in X31.ed_vectors(rng)]
    forged = 0
    for cs in X31.golden_cases():
        if cs.group != 'golden_certificates':
            break
        frames += cs.frames() + [W.frame('C', cs.items[0][0], cs.items[0][1]), W.frame('F', cs.bundle, cs.items[0][0], cs.items[0][1])]
        frames += [W.frame('C', fb, cs.items[0][1]) for _, fb in cs.forged]
        forged += len(cs.forged)
    c.eq(forged, 125, 'recorded forgeries of the golden vectors')
    e, st, rows = ST.u1_set('gpms', 16, 30, 'first')
    log = ST.Log()
    for kw in ({}, {'ri': True}, {'km': True}):
        frames += [W.frame('T', ST.trust()), W.frame('B', st.bundle(log, ob_mode='first', **kw))]
        frames += [W.frame('C', ST.v2_cert(st, e, cert, km=kw.get('km', False), ri=kw.get('ri', False)), raw) for _, raw, _, cert, _ in rows]
    res = H.compare('t03', b''.join(frames))
    c.eq(res['diff'], {'java': 0, 'rust': 0}, 'verdict lines')
    c.n += res['frames']
    lines = res['python']
    c.ok(sum(x.startswith('0 ') for x in lines) >= 18 * 2 + 90, 'honest certificates accepted')


# ------------------------------------------------------------------ T04
def t04(c):
    r = load('u3_verifiers_and_transparency.json')
    e = r['ed25519']
    c.ok(e['vectors'] >= 2000 and e['java_differs'] == 0 and e['rust_differs'] == 0 and e['jdk_alone_differs'] == 0, 'Ed25519')
    c.eq(e['rfc8032']['python_sign_and_verify_ok'], 5, 'RFC 8032 vectors')
    for fam, row in e['families'].items():
        c.ok(row['java_differs'] == 0 and row['rust_differs'] == 0, fam)
    c.ok(e['families']['non_canonical_public_key']['accepted'] == 0 and e['families']['S_plus_L']['accepted'] == 0, 'strict rule')
    t = r['rfc9162']
    c.ok(t['cases'] >= 4000 and t['unexpected'] == 0 and t['java_differs'] == 0 and t['rust_differs'] == 0, 'RFC 9162')
    for fam, row in t['families'].items():
        c.eq(row['python_as_expected'], row['cases'], fam)
    h = r['honest']
    c.ok(h['total']['certificates'] >= 28000, 'honest frames')
    for k in ('unexpected', 'java_differs', 'rust_differs'):
        c.eq(h['total'][k], 0, 'honest ' + k)
    for g in ('u2_packaged', 'u2_packaged:ri', 'u2_packaged:km'):
        c.eq(h['groups'][g]['certificates'], 2033, g)
    c.eq(h['groups']['golden_certificates']['certificates'], 18, 'golden certificates')
    c.eq(sum(h['golden_forgeries'].values()), 125, 'golden forgeries')
    c.eq(h['derived_bags_recomputed_from_raw_requests']['different'], 0, 'derived bags')
    c.eq(h['u1_checker_on_the_same_certificates']['accepted'], h['u1_checker_on_the_same_certificates']['certificates'], 'U1 checker')
    m = r['mutants']
    c.ok(m['total']['mutants'] > 500000, 'more than 500,000 mutants')
    for k in ('accepted_other_outcome', 'java_differs', 'rust_differs'):
        c.eq(m['total'][k], 0, 'mutants ' + k)
        c.eq(m['certificates_checked_after_a_mutated_bundle'][k], 0, 'follow-ups ' + k)
    for fam in ('cert: decision', 'cert: ob_strip', 'cert: ob_add', 'cert: ob_drop', 'cert: ob_alter', 'cert: bag_forged', 'cert: page_header',
                'cert: dup_page', 'cert: km_entry', 'cert: km_proof', 'cert: km_missing', 'bundle: no_evidence', 'bundle: one_witness',
                'bundle: split_view_root_mask', 'bundle: resign_ob_mode', 'bundle: proof_flip', 'byte: truncate', 'golden: decision flipped'):
        c.eq(m['families'][fam]['rejected'], m['families'][fam]['mutants'], fam + ' must always be rejected')
    c.eq(m['families']['cert: bag_honest']['accepted_same_outcome'], m['families']['cert: bag_honest']['mutants'], 'honest bag accepted')
    c.ok(len(r['timing']) >= 12, 'timing rows')
    for name, row in r['timing'].items():
        for impl in ('java', 'rust'):
            c.ok(0 < row[impl]['cached_epoch_us']['p50'] < row[impl]['full_with_transparency_us']['p50'], name + ' timing')


# ------------------------------------------------------------------ T05
def t05(c):
    for name, kind, engs, items, pol in ST.u2_rebuilt({'iam_identity_3_policies', 'cedar_photoapp', 'cedar_tax_preparer', 'iam_bundle'}, k2=False):
        e = engs[16]
        st = ST.Store2.of_engine(e, name, kind)
        code, ep = R.verify_bundle(ST.trust(), st.bundle(ST.Log()))
        c.eq(code, W.OK, 'bundle')
        idx, prow = ST.packaged(name)
        for (n, raw, req, want), pr in list(zip(items, prow))[:40]:
            bad, m = ST.check_derive(e, req, raw)
            c.eq(bad, 0, f'{name}: derived bags')
            c.n += m
            kids = pr['certificate']['support']
            cb = st.cert(pr['decision'], pr['certificate']['pages'], kids)
            c.eq(R.verify_cert(ep, cb, raw)[:2], (W.OK, want), 'certificate')
            if kids:                                   # a bag claimed by the prover is compared, never trusted
                honest = {kid: e.bag(req, st.kidx[kid]) for kid in kids}
                c.eq(R.verify_cert(ep, st.cert(pr['decision'], pr['certificate']['pages'], kids, bags=honest), raw)[0], W.OK, 'honest bag')
                forged = dict(honest)
                forged[kids[0]] = list(honest[kids[0]]) + ['zz-forged']
                c.eq(R.verify_cert(ep, st.cert(pr['decision'], pr['certificate']['pages'], kids, bags=forged), raw)[0], W.R_BAG, 'forged bag')
    # fail closed outside wire v2.0
    c.eq(W.key_entry('u2|["e","IpAddress","aws:sourceip",["10.0.0.0/8"]]|string|D')[0], W.K_UNSUP, 'IpAddress')
    try:
        R.derive((W.K_PX, 'action', True), {'action': ['S3:GetK']}, {})
        c.ok(False, 'non-ASCII case folding accepted')
    except R.Unsupported:
        c.ok(True)


# ------------------------------------------------------------------ T06
def t06(c):
    r = load('u3_e1_cedar_live_cli_parity.json')
    t = r['total']
    exe = Path(os.environ.get('USERPROFILE', '')) / '.cargo' / 'bin' / 'cedar.exe'
    if exe.exists():
        v = subprocess.run([str(exe), '--version'], capture_output=True, text=True).stdout.strip()
        c.eq(v, r['meta']['cedar']['cli'], 'cedar binary version')
    c.ok('4.15.0' in r['meta']['cedar']['cli'], 'cedar 4.15.0')
    for key, want in (('requests', 1522), ('cli_plain_decided', 1522), ('cli_plain_decision_mismatch_vs_oracle', 0),
                      ('cli_plain_error_set_mismatch_vs_oracle', 0), ('cert_k2_mismatch_vs_cli_plain', 0), ('cert_k16_mismatch_vs_cli_plain', 0),
                      ('cert_k2_certificates_rejected', 0), ('cert_k16_certificates_rejected', 0),
                      ('cli_plain_requests_with_a_policy_error', 202), ('cli_plain_requests_with_a_forbid_skipped_by_error', 128),
                      ('cli_plain_allow_while_a_forbid_was_skipped', 27), ('shipped_matching_expected_upstream_invocation', 72)):
        c.eq(t[key], want, key)
    c.eq(len(r['sets']), 11, 'Cedar sets')
    c.eq(r['leaf_parity']['mismatches'], 0, 'leaf parity')
    c.ok(r['leaf_parity']['pairs'] > 10000, 'leaf pairs')
    x = r['extended']
    c.ok(x['cases'] >= 1000, 'extended cases')
    c.eq(x['total']['cert_engine_leaves_k2_mismatch_vs_engine'], 0, 'engine leaves k2')
    c.eq(x['total']['cert_engine_leaves_k16_mismatch_vs_engine'], 0, 'engine leaves k16')
    c.ok(len(r['findings']) >= 10, 'findings')


# ------------------------------------------------------------------ T07
def t07(c):
    r = load('u3_ob_lookahead_rule_l.json')
    v = r['verdict']
    c.ok(v['all_soundness_checks_passed'], 'soundness of rule L')
    c.ok(r['gpms']['matches_u2'], 'U2 numbers of GPMS reproduced')
    c.eq(v['prover_runs']['rule_l_needs_more_pages_than_the_u1_test'], 0, 'rule L never needs more')
    tot = r['soundness']['total']
    c.eq(tot['failures'], 0, 'soundness failures')
    c.eq(r['soundness']['failed_checks'], [], 'failed checks')
    c.ok(tot['checks'] > 1_000_000, 'soundness checks')
    c.eq(v['integrate_rule_l'], False, 'verdict of the experiment')
    # live: on the prover's cut the two tests agree wherever U1 fixes the obligations; rule L accepts at least as much
    from u3_obl import CutL
    for name in ('gpms', 'kmarket-hier', 'alice-consent'):
        tree, path, xi = C.load_set(name)
        e = C.Engine(tree, xi, 16, 'ii')
        for req in C.requests(tree, xi, 40 if QUICK else 120):
            d, obs, run, _ = S.prove(e, req, 'S1', 'first')
            if d not in (A.P, A.D):
                continue
            u1 = run.cut.obligations(d, 'first')
            run.cut.__class__ = CutL
            lo = run.cut.obligations(d, 'first')
            c.eq(lo, u1, 'rule L on a cut the U1 test fixes')
            c.eq(u1[0], sorted(obs), 'prover obligations')


# ------------------------------------------------------------------ T08
def t08(c):
    r = load('u3_stores_built.json')
    c.eq(len(r['stores']), 26, 'stores')
    shapes = U.load(U.WORK / 'store_shapes_v2.json')
    for name, row in r['stores'].items():
        c.eq(row['prover_disagrees_with_expected'], 0, name)
        d = U.WORK / 'stores' / name
        for f in ('pages.bin', 'requests.bin', 'trust.bin', 'bundle.bin', 'bundle_ri.bin', 'bundle_km.bin', 'provers_expected.txt'):
            c.ok((d / f).exists(), f'{name}/{f}')
        c.ok(row['index_bytes'] < row['json_index_bytes'], name + ': v2 pages smaller than JSON pages')
    c.eq(len(shapes), 13, 'shapes')
    from u3_net import NET, SOURCES
    H.build_java(SOURCES, NET)
    for name in (('kmarket-hier_k16', 'cedar_photoapp_k16') if QUICK else
                 ('kmarket-hier_k16', 'gpms_k16', 'cedar_photoapp_k16', 'iam_identity_3_policies_k2', 'continue-a_k2', 'itrust3-10_k16')):
        out = H.run_java(['prove-all', U.WORK / 'stores' / name, 100, 'S0', 'S1', 'S1D', 'S2', 'B0'], cp=NET, main='U3Prover')
        want = (U.WORK / 'stores' / name / 'provers_expected.txt').read_text(encoding='utf-8').split('\n')[:-1]
        c.eq(out, want, f'{name}: Java provers = Python provers')
        c.n += len(want)
    caps = r['header_token_cap_ablation']
    for name in ('iam_identity_3_policies', 'iam_bundle', 'iam_corpus_1729_identities'):
        for cap in ('8', '16', '64', 'none'):
            c.eq(caps[name][cap]['wrong'], 0, f'{name} cap {cap}')
    c.ok(caps['iam_bundle']['8']['mean_padded_bytes'] < caps['iam_bundle']['64']['mean_padded_bytes'], 'a lower cap pads less on the bundle')


# ------------------------------------------------------------------ T09
def t09(c):
    r = load('u3_e4_e5_tls_and_crossover.json')
    e = r['e4']
    c.eq(len(e['cells']), 11 * 8 * 3 * 4, 'cells')
    c.eq(e['wrong_decisions'], 0, 'wrong decisions')
    c.eq(e['failed'], 0, 'failed requests')
    for cell in e['cells']:
        c.ok(cell['latency_us']['p50'] > 0 and cell['wire_bytes_down'] > 0, 'cell')
        if cell['strategy'] == 'ONESHOT':
            c.eq(float(cell['round_trips']), 1.0, 'one-shot is one round trip')
    for rtt in ('20', '50'):
        m = r['rtt_calibration'][rtt]['measured_round_trip_us']['p50'] / 1000.0
        c.ok(int(rtt) <= m <= int(rtt) + 4, f'emulated RTT {rtt}: {m}')
    hs = e['tls_handshake']['0']
    c.ok(hs['resumed']['handshake_bytes_received_mean'] < hs['cold']['handshake_bytes_received_mean'], 'resumption shortens the handshake')
    c.eq(hs['keepalive']['handshake_bytes_received_mean'], 0.0, 'keep-alive has no handshake')
    tab = e['table']
    for st, by in tab.items():
        for rtt, modes in by.items():
            for tls, row in modes.items():
                c.ok(row['S1H@k16+root_inline']['round_trips'] <= row['S1H@k16']['round_trips'] + 1e-9, f'{st}: root_inline saves round trips')
                c.ok(row['one-shot@k16']['tls_record_bytes'] >= row['one-shot@k16']['app_bytes'] or tls != 'keepalive', 'TLS records carry the HTTP bytes')
    for st, by in tab.items():
        row = by['50']['keepalive']
        lazy = [v['p50_ms'] for k, v in row.items() if not k.startswith('one-shot') and 'root_inline' not in k]
        c.ok(row['one-shot@k16']['p50_ms'] <= min(lazy) + 1.5, f'{st}: one-shot is not slower than any lazy strategy without root_inline at RTT 50 ms')
        c.ok(abs(row['one-shot@k16']['p50_ms'] - 50.0) < 3.0, f'{st}: one-shot costs one round trip')


# ------------------------------------------------------------------ T10
def t10(c):
    r = load('u3_e4_e5_tls_and_crossover.json')['a1']
    c.ok(len(r) >= 5, 'stores')
    for st, row in r.items():
        p, q, z = row['profiles']['plain'], row['profiles']['padded'], row['profiles']['padded+paced']
        for x in (p, q, z):
            c.eq(x['wrong'] + x['failed'], 0, st)
        c.ok(q['distinct_response_sizes'] <= p['distinct_response_sizes'], f'{st}: padding reduces the number of sizes')
        c.eq(q['distinct_request_sizes'], 1, f'{st}: padded requests have one size')
        c.ok(q['I_pages_size_bits_plugin'] <= q['theorem2_bound_bits'] + 1e-9, f'{st}: leakage within log2 of the number of sizes')
        c.ok(q['I_decision_size_bits_plugin'] <= q['theorem2_bound_bits'] + 1e-9, f'{st}: decision leakage within the bound')
        c.ok(z['latency_ms']['min'] >= row['pace_ms'] - 0.5, f'{st}: paced responses leave at the pace')
        c.ok(q['mean_tls_bytes_down'] >= p['mean_tls_bytes_down'] * 0.5, st)
        # fixed-width headers: the padded sizes are a function of the page bucket alone, with or without pacing
        c.eq(q['tls_size_histogram'], z['tls_size_histogram'], f'{st}: pacing does not change the padded sizes')
        c.ok(q['distinct_response_sizes'] <= 4, f'{st}: at most four padded sizes')
        c.eq(q['distinct_response_sizes'], q['distinct_app_response_sizes'], f'{st}: TLS framing adds no size of its own')
        v = row['profiles']['padded+paced, variable-width headers']
        c.ok(v['distinct_response_sizes'] > z['distinct_response_sizes'], f'{st}: decimal headers leak into the padded size')
        c.ok(max(x['I_decision_time_given_size_bits_plugin'] for x in (p, q, z)) < 0.15, f'{st}: time adds little once the size is known')
    c.eq(r['uci_asof_first_150000_events']['profiles']['padded']['distinct_response_sizes'], 1, 'UCI: one padded size')
    c.ok(r['xacml_itrust3_40']['profiles']['padded']['I_decision_size_bits_plugin'] > 0.9, 'iTrust3-40: the padded size still tells the decision')


# ------------------------------------------------------------------ T11
def t11(c):
    r = load('u3_e4_e5_tls_and_crossover.json')
    eng = r['e5_engines']
    for name in ('itrust3-10', 'xacml_itrust3_40', 'gpms', 'continue-a'):
        b = eng[name]['balana']
        c.ok('load_us' in b and b['load_us']['p50'] > 0 and b['eval_ns']['p50'] > 0, f'Balana on {name}')
    c.ok('refused' in eng['xacml_itrust3_40']['authzforce'] or 'load_us' in eng['xacml_itrust3_40']['authzforce'], 'AuthzForce row')
    e5 = r['e5']
    c.eq(len(e5), 6, 'E5 stores')
    for st, row in e5.items():
        c.ok(row['policy_gzip_bytes'] < row['policy_bytes'], st)
        for rtt, x in row['by_rtt'].items():
            c.ok(x['transfer_gzip_ms'] > 0 and x['certificate_one_shot_p50_ms'] > 0, f'{st} rtt {rtt}')
            c.ok('N_star_gzip_one_shot' in x and 'N_star_raw_s2_root_inline' in x, 'N*')
    c.ok(len(r['a1_header_token_cap']) == 3, 'header cap ablation')


# ------------------------------------------------------------------ T12
def t12(c):
    r = load('u3_e6_concurrency_and_mg1.json')
    rows = r['closed_loop']
    cert = [x for x in rows if x['system'] == 'cert-hier']
    rw = [x for x in rows if x['system'] == 'balana-rwlock']
    c.ok(len(cert) >= 14 and len(rw) >= 14, 'closed-loop runs')
    for x in cert:
        c.eq(x['rejected'], 0, 'certificates rejected under live epochs')
        c.ok(x['epochs_published'] >= max(1, x['seconds'] * 1000 // x['period_ms'] - 1), 'epochs published')
    for x in rw:
        c.ok(x['epochs_published'] >= 1, 'reloads')
    # readers of the certificate side never wait for the publisher: the worst latency stays far below one reload of the monolithic PDP
    reload_ms = min(x['publish_or_reload_ms']['p50'] for x in rw)
    for x in cert:
        if x['readers'] <= os.cpu_count() // 2:
            c.ok(x['latency_us']['p999'] / 1000.0 < reload_ms, f"cert-hier p99.9 {x['latency_us']['p999']} us vs reload {reload_ms} ms")
    for x in rw:
        if x['period_ms'] == 1000:
            c.ok(x['latency_us']['max'] / 1000.0 >= 0.5 * x['publish_or_reload_ms']['p50'], 'a reload under the write lock stalls readers')
    c.eq({x['readers'] for x in cert if x['period_ms'] == 1000}, {1, 2, 4, 8, 16, 32}, 'reader counts')
    c.eq({x['period_ms'] for x in cert}, {1000, 10000, 60000}, 'publisher periods')
    op = r['open_loop']
    c.ok(len(op) >= 12, 'open-loop runs')
    for x in op:
        c.ok(0.05 < x['utilisation'] < 0.98, 'utilisation')
        c.ok(x['measured_over_model']['simulation_mean'] is not None, 'model row')
    e = r['epochs']
    c.ok(e['dirty_pages_per_epoch']['max'] < 0.01 * e['index_pages'], 'an epoch dirties a small part of the index')
    g = r['gc_check']
    c.eq([x['rejected'] for x in g], [0, 0], 'GC-log runs')
    c.ok(g[0]['latency_ms']['max'] < 3 * g[0]['gc_longest_pause_ms'] + 5, 'at 8 readers the worst latency is of the order of a GC pause')
    for x in rw:
        c.ok(x['latency_us']['max'] / 1000.0 <= 2.5 * x['publish_or_reload_ms']['max'] + 30, 'rwlock stall is of the order of one reload')


# ------------------------------------------------------------------ T13
def t13(c):
    r = load('u3_e9_pir_and_leakage_profiles.json')
    m = r['meta']
    c.ok(m['all_measured_shapes_recovered'], 'every measured shape recovered its records')
    c.ok(m['upstream_tests']['ok'], 'upstream SimplePIR tests')
    c.eq(m['shapes_skipped'], [], 'shapes skipped')
    c.eq(r['shapes']['source'], 'v2_binary_pages', 'shapes come from the v2 stores')
    rows = r['profiles_table']
    c.ok(len(rows) >= 16, 'profile rows')
    for row in rows:
        p = row['P_simplepir']
        c.ok(p['recovered_byte_for_byte'], 'record recovered')
        c.ok(p['online_bytes_per_request'] > 0 and p['hint_bytes_per_epoch'] > 0, 'PIR sizes')
    shapes = U.load(U.WORK / 'store_shapes_v2.json')
    for st, ks in r['shapes']['stores'].items():
        for k, sh in ks.items():
            c.eq((sh['n_pages'], sh['b_max']), (shapes[st][k]['n_pages'], shapes[st][k]['b_max']), f'{st} k={k}')


# ------------------------------------------------------------------ T14
def t14(c):
    import build_azure_bundle as B
    b = B.BUNDLE
    for f in ('u3.jar', 'u3_balana.jar', 'run_azure_scenarios.sh', 'run_wan_client_windows.py', 'README_AZURE_VI.md', 'stores.tar.gz', 'e6.tar.gz',
              'SHA256SUMS', 'BUNDLE_INFO.json', 'src/rust/verifier.rs', 'src/java/StandaloneVerifier.java', 'golden/u1_golden_vectors.json',
              'streams/scenario_a.frames', 'streams/scenario_a.expected'):
        c.ok((b / f).exists(), f)
    for line in (b / 'SHA256SUMS').read_text(encoding='ascii').split('\n')[:-1]:
        h, name = line.split('  ', 1)
        c.eq(hashlib.sha256((b / name).read_bytes()).hexdigest(), h, name)
    c.eq(B.scan_paths(b), [], 'absolute paths in the bundle')
    # the bundle is not stale: its copies are the sources as they are now
    for src, dst in (('src/java/StandaloneVerifier.java', 'src/java/StandaloneVerifier.java'), ('src/java/U3Prover.java', 'src/java/U3Prover.java'),
                     ('src/java/U3Net.java', 'src/java/U3Net.java'), ('src/java/U3Live.java', 'src/java/U3Live.java'),
                     ('src/java_engines/U3Balana.java', 'src/java_engines/U3Balana.java'), ('src/rust/verifier.rs', 'src/rust/verifier.rs'),
                     ('WIRE_SPEC.md', 'src/WIRE_SPEC.md'), ('templates/run_azure_scenarios.sh', 'run_azure_scenarios.sh'),
                     ('templates/run_wan_client_windows.py', 'run_wan_client_windows.py'), ('templates/README_AZURE_VI.md', 'README_AZURE_VI.md')):
        c.eq((b / dst).read_bytes(), (HERE / src).read_bytes(), f'bundle copy of {src}')
    for jar in ('u3.jar', 'u3_balana.jar'):
        with zipfile.ZipFile(b / jar) as z:
            for n in z.namelist():
                if n.endswith('.class'):
                    c.eq(int.from_bytes(z.read(n)[6:8], 'big'), 65, f'{jar}:{n} class file version (Java 21)')
    c.eq(hashlib.sha256((b / 'golden' / 'u1_golden_vectors.json').read_bytes()).hexdigest(),
         hashlib.sha256((U.U1 / 'results' / 'u1_golden_vectors.json').read_bytes()).hexdigest(), 'golden vectors copied unchanged')
    rs = (b / 'src' / 'rust' / 'verifier.rs').read_text(encoding='utf-8')
    c.ok('extern crate' not in rs and all(u.startswith('std::') for u in __import__('re').findall(r'^use ([a-z_:]+)', rs, flags=8)), 'verifier.rs uses std only')
    sh = (b / 'run_azure_scenarios.sh').read_bytes()
    c.ok(b'\r' not in sh and b'/proc/stat' in sh and b'steal' in sh and b'Xlog:gc' in sh, 'scenario script')
    s = load('u3_azure_bundle_smoke.json')
    c.ok(s['pass'], 'smoke test')
    c.ok(s['scenario_a']['pass'] and s['scenario_b']['pass'] and s['scenario_c']['pass'], 'scenarios A, B, C')
    c.eq(s['scenario_b']['wrong_or_failed'], 0, 'WAN client decisions')
    c.eq(s['scenario_c']['rejected'], 0, 'scenario C certificates')
    c.eq(s['absolute_paths_in_bundle'], [], 'absolute paths')
    c.eq(s['bundle']['scenario_a']['expected_sha256'], hashlib.sha256((b / 'streams' / 'scenario_a.expected').read_bytes()).hexdigest(), 'expected lines')


# ------------------------------------------------------------------ T15
def t15(c):
    for p in sorted(HERE.rglob('*.py')):
        rel = p.relative_to(HERE)
        if rel.parts[0] == 'work':
            continue
        c.ok(p.read_text(encoding='utf-8').startswith('import sys; sys.dont_write_bytecode = True'), f'{rel}: first line')
    c.eq([str(p) for p in HERE.rglob('__pycache__')], [], '__pycache__ under 03_u3_systems')
    added, removed, changed, n = G.compare()
    c.eq((added, removed, changed), ([], [], []), 'read-only trees (U0, U1, U2, external data)')
    c.n += n
    r = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', 'p0_seal_snapshot.py', 'compare', '../evidence/seal_baseline_manifest.tsv'],
                       cwd=U.U0 / 'probes', capture_output=True, text=True, encoding='utf-8', errors='replace')
    out = r.stdout
    (U.WORK / 'seal_check_output.txt').write_text('\n'.join(x for x in out.split('\n') if not x.startswith('  existing')), encoding='utf-8')
    c.ok('files now=6505 base=6505 added=0 removed=0 changed=0' in out, 'sealed tree')
    c.ok('created/modified since baseline=0' in out, 'no new __pycache__ in the project')
    c.ok('SEAL_CHECK PASS' in out, 'SEAL_CHECK')
    c.n += 6505
    for f in ('u3_e1_cedar_live_cli_parity.json', 'u3_verifiers_and_transparency.json', 'u3_e4_e5_tls_and_crossover.json',
              'u3_e6_concurrency_and_mg1.json', 'u3_e9_pir_and_leakage_profiles.json'):
        c.ok((RES / f).exists(), f)
    c.ok((HERE / 'azure_bundle').is_dir(), 'azure_bundle/')


TESTS = [('T01', 'wire v2 round trips', t01), ('T02', 'Ed25519, RFC 9162, C2SP checkpoints (Python)', t02),
         ('T03', 'three verifiers, live', t03), ('T04', 'cross-check result file', t04), ('T05', 'request view from the raw request', t05),
         ('T06', 'Cedar 4.15.0 parity', t06), ('T07', 'obligations and rule L', t07), ('T08', 'stores and Java provers', t08),
         ('T09', 'E4 over TLS 1.3', t09), ('T10', 'A1 padding and pacing', t10), ('T11', 'E5 and header cap', t11),
         ('T12', 'E6 concurrency and M/G/1', t12), ('T13', 'E9 SimplePIR', t13), ('T14', 'Azure bundle and smoke test', t14),
         ('T15', 'hygiene and seal', t15)]


def main():
    want = [a for a in sys.argv[1:] if a.startswith('T')]
    want = set(','.join(want).split(',')) if want else None
    rows, t0 = [], time.time()
    for tid, title, fn in TESTS:
        if want and tid not in want:
            continue
        c, t1 = Checks(), time.time()
        try:
            fn(c)
            status, err = 'PASS', ''
        except Exception as ex:                                   # report and go on: the summary shows every failure
            status, err = 'FAIL', f'{type(ex).__name__}: {ex}'[:600]
        rows.append({'id': tid, 'title': title, 'status': status, 'checks': c.n, 'seconds': round(time.time() - t1, 1), 'error': err})
        print(f"{tid} {status:4} {c.n:>9} checks {rows[-1]['seconds']:>7} s  {title}" + (f'\n     {err}' if err else ''), flush=True)
    ok = all(r['status'] == 'PASS' for r in rows)
    total = sum(r['checks'] for r in rows)
    print(f"{sum(r['status'] == 'PASS' for r in rows)}/{len(rows)} tests passed, {total} checks, {time.time() - t0:.1f} s")
    if want is None:
        U.dump(RES / 'u3_test_report.json', {'quick': QUICK, 'all_passed': ok, 'tests': rows, 'passed': sum(r['status'] == 'PASS' for r in rows),
                                              'total': len(rows), 'checks': total, 'seconds': round(time.time() - t0, 1),
                                              'finished_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())})
    print('U3_TESTS', 'PASS' if ok else 'FAIL')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
