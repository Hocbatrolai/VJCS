import sys; sys.dont_write_bytecode = True
r"""U3.1 / Checkpoint 1b -- wire v2, three verifiers (Python reference, Java, Rust), Profile T.

  1. builds StandaloneVerifier.java (javac --release 21) and verifier.rs (rustc -O, std only);
  2. Ed25519: the RFC 8032 vectors and crafted edge vectors (non-canonical S, R, A; x = 0 with the
     sign bit; small-order and mixed-order points; off-curve encodings) through all three, plus
     java.security alone as a diagnostic;
  3. RFC 9162: inclusion and consistency proofs, checkpoints, witness cosignatures, pins;
  4. honest certificates: u1_golden_vectors.json, the fixed cases, 19 XACML / FACPL sets of U1
     (k = 2 and 16, three witness semantics, rule L), the 2,033 packaged certificates of the eight
     U2 stores -- each under the plain manifest, root_inline and the Merkle key table;
  5. adversarial inputs (u3_mutate): more than 500,000 mutants, verdict lines compared one by one;
  6. verification time of the Java and Rust verifiers (cached epoch / full, with and without
     transparency evidence).

Output: results/u3_verifiers_and_transparency.json
Run:    python -I -B -X utf8 run_u31_build_and_crosscheck.py [quick]
"""
import collections
import concurrent.futures as cf
import json
import os
import random
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u3_common as U  # noqa: E402
import u3_crypto as X  # noqa: E402
import u3_wire as W  # noqa: E402
import u3_ref as R  # noqa: E402
import u3_stores as ST  # noqa: E402
import u3_harness as H  # noqa: E402
import u3_mutate as M  # noqa: E402

A, C, K, S = U.A, U.C, U.K, U.S
QUICK = 'quick' in sys.argv[1:]
OUT = U.RESULTS / ('u3_verifiers_and_transparency_quick.json' if QUICK else 'u3_verifiers_and_transparency.json')
N_SET = 40 if QUICK else 120
N_MUT = 30000 if QUICK else 640000
LOGF = U.WORK / 'u31_log.txt'


def say(*a):
    msg = ' '.join(str(x) for x in a)
    print(msg, flush=True)
    with open(LOGF, 'a', encoding='utf-8') as f:
        f.write(msg + '\n')


class Case:
    """One store under one manifest variant, with honest certificates."""

    def __init__(self, name, group, st, log, variant, ob_mode=None, obl=False):
        if not log.tree.leaves:                          # give the log a history, so that inclusion proofs carry hashes
            log = ST.Log(prefill=3 + (len(name) * 7 + len(variant)) % 11)
        self.name, self.group, self.st, self.log, self.variant = name, group, st, log, variant
        self.ri, self.km = 'ri' in variant, 'km' in variant
        self.ob_mode, self.obl = ob_mode, obl
        self.bundle = st.bundle(log, ob_mode=ob_mode, ri=self.ri, km=self.km, obl=obl)
        self.items = []                 # (certificate, request, expected line, JSON-accounted bytes or None)

    def add(self, decision, pids, kids, raw, obs=(), mode=None, json_bytes=None, expect=None):
        cert = self.st.cert(decision, pids, kids, mode, obs, km=self.km, ri=self.ri)
        if expect is None:
            expect = R.line(W.OK, decision, [(o[0], o[1], tuple(tuple(p) for p in o[2])) for o in obs] if mode else [])
        self.items.append((cert, raw, expect, json_bytes))

    def frames(self):
        return [W.frame('T', ST.trust()), W.frame('B', self.bundle)]


VARIANTS = ('', 'ri', 'km')


def u1_cases():
    names = C.SETS11 + list(C.EXTRA)
    for name in names:
        for k in (2, 16):
            modes = [None]
            if name in ST.OB_SETS:
                modes = ['first'] if k == 2 else ['first', 'fc', 'all']
            for mode in modes:
                e, st, rows = ST.u1_set(name, k, N_SET, mode)
                u1_ok = 0
                for variant in VARIANTS:
                    cs = Case(f'{name}@k{k}' + (f'/{mode}' if mode else ''), 'u1_sets', st, ST.Log(), variant, mode)
                    for r, raw, d, cert, obs in rows:
                        if variant == '':
                            read = [st.kidx[kid] for kid in cert['support']]
                            u1_ok += A.verify(cert, e.manifest(mode), e.view(r, read))[0]
                        jb = sum(len(p) for p in cert['pages']) + sum(len(v) for v in cert['support'].values())
                        cs.add(d, [A.page_hash(p) for p in cert['pages']], sorted(cert['support']), raw, obs, mode, jb)
                    cs.u1_accepted = u1_ok
                    cs.derive = sum_pairs(ST.check_derive(e, r, raw) for r, raw, *_ in rows[:40]) if variant == '' else (0, 0)
                    yield cs
                if mode == 'first' and k == 16:
                    # rule L: certificates built with the look-ahead test, under a manifest that announces it
                    e2, st2, rows2 = ST.u1_set(name, k, N_SET, mode, rule_l=True)
                    cl = Case(f'{name}@k{k}/first+L', 'u1_rule_l', st2, ST.Log(), '', mode, obl=True)
                    cn = Case(f'{name}@k{k}/first+L under a manifest without the flag', 'u1_rule_l_unflagged', st2, ST.Log(), '', mode)
                    saved = 0
                    for (r, raw, d, cert, obs), (_, _, _, cert0, _) in zip(rows2, rows):
                        pids = [A.page_hash(p) for p in cert['pages']]
                        saved += len(cert0['pages']) + len(cert0['support']) - len(pids) - len(cert['support'])
                        cl.add(d, pids, sorted(cert['support']), raw, obs, mode)
                        read = [st2.kidx[kid] for kid in cert['support']]
                        ok_u1 = A.verify(cert, e2.manifest(mode), e2.view(r, read))[0]
                        cn.add(d, pids, sorted(cert['support']), raw, obs, mode,
                               expect=None if ok_u1 else str(W.R_OB_OPEN))
                    cl.pages_saved = saved
                    yield cl
                    yield cn


def sum_pairs(it):
    a = b = 0
    for x, y in it:
        a, b = a + x, b + y
    return a, b


def golden_cases():
    """The 18 certificates of the golden vectors and their 125 recorded forgeries; the 118 fixed cases."""
    import u1_cases as KC
    work = U.WORK / 'golden'
    forged_rows = []
    for en, man, view, cert, forged in ST.golden_certificates():
        tree, _ = C.compile_xml(en['policy_xml'], 'golden_cert_' + en['case'], work)
        e = C.Engine(tree, (), 2, 'ii')
        mode = en['mode']
        assert e.manifest(mode) == man, en['case']
        st = ST.Store2.of_engine(e, 'golden:' + en['case'], 'xacml-3.0')
        cs = Case('golden/' + en['case'] + '/' + mode, 'golden_certificates', st, ST.Log(), '', mode)
        raw = ST.raw_of_view(en['request_view'])
        pids = [A.page_hash(p) for p in cert['pages']]
        cs.add(cert['decision'], pids, sorted(cert['support']), raw, cert['obligations'], mode)
        cs.forged = []
        for change, fc, rec in forged:
            assert rec is False
            if fc is None:                                   # 'last page tampered': one salt bit of the last page
                cb = bytearray(W.dec_cert(cs.items[0][0])['pages'][-1] if False else st.pages[st.hmap[pids[-1]]])
                cb[5] ^= 1
                c0 = W.dec_cert(cs.items[0][0])
                c0['pages'] = [p for p in c0['pages'] if p != st.pages[st.hmap[pids[-1]]]] + [bytes(cb)]
                cs.forged.append((change, W.enc_cert(c0)))
            else:
                ok, _ = A.verify(fc, man, view)
                assert ok is False, (en['case'], change)
                cs.forged.append((change, st.cert(fc['decision'], [A.page_hash(p) for p in fc['pages']], sorted(fc['support']),
                                                  fc.get('ob_mode'), fc.get('obligations') or ())))
        yield cs
    for nm, (xml, reqs) in KC.cases().items():
        tree, _ = C.compile_xml(xml, 'fixed_' + nm, work)
        e = C.Engine(tree, (), 2, 'ii')
        st = ST.Store2.of_engine(e, 'fixed:' + nm, 'xacml-3.0')
        for mode in ('first', 'fc', 'all'):
            cs = Case('fixed/' + nm + '/' + mode, 'fixed_cases', st, ST.Log(), '', mode)
            for r in reqs:
                d, obs, run, _ = S.prove(e, r, 'S1', mode)
                cert = e.certificate(run.cut, r, d, run.read, mode, obs)
                cs.add(d, [A.page_hash(p) for p in cert['pages']], sorted(cert['support']), ST.raw_xacml(r), obs or [], mode)
            yield cs


def u2_cases():
    want = {'iam_identity_3_policies', 'cedar_photoapp', 'cedar_tax_preparer'} if QUICK else None
    for name, kind, engs, items, pol in ST.u2_rebuilt(want, k2=False, log=say):
        idx, prow = ST.packaged(name)
        e = engs[16]
        assert e.root_hdr['h'] == idx['manifest']['root']['h'], name
        assert len(items) == len(prow), name
        st = ST.Store2.of_engine(e, name, kind)
        der = sum_pairs(ST.check_derive(e, req, raw, None if len(e.keys) < 400 else random.Random(n).sample(range(len(e.keys)), 60))
                        for n, raw, req, want_d in items)
        for variant in VARIANTS:
            cs = Case(name, 'u2_packaged', st, ST.Log(), variant)
            for (n, raw, req, want_d), pr in zip(items, prow):
                assert pr['decision'] == want_d, (name, n)
                cs.add(pr['decision'], pr['certificate']['pages'], pr['certificate']['support'], raw, json_bytes=pr['bytes'])
            cs.derive = der if variant == '' else (0, 0)
            yield cs


# ------------------------------------------------------------------ Ed25519 and RFC 9162
def ed_vectors(rng):
    """[(family, public key, message, signature)] -- the expected verdict is the Python rule."""
    out = []
    for v in X.rfc8032_vectors(U.EXT / 'specs' / 'rfc8032.txt'):
        if v['alg'] == 'Ed25519':
            out.append(('rfc8032_ed25519', v['public'], v['message'], v['signature']))
            for i in (0, 77, 300, 511):
                s = bytearray(v['signature'])
                s[i // 8] ^= 1 << (i % 8)
                out.append(('rfc8032_signature_bit_flipped', v['public'], v['message'], bytes(s)))
            out.append(('rfc8032_message_changed', v['public'], v['message'] + b'\x00', v['signature']))
        elif v['alg'] in ('Ed25519ctx', 'Ed25519ph'):
            out.append(('rfc8032_other_variant_as_plain', v['public'], v['message'], v['signature']))
    Lq, p = X.L, X.P25519
    # the eight torsion points
    t8 = None
    y = 2
    while t8 is None:
        pt = X.pt_dec(y.to_bytes(32, 'little'))
        y += 1
        if pt is None:
            continue
        t = X.pt_mul(Lq, pt)
        if not X.pt_eq(X.pt_mul(4, t), X.IDENT):
            t8 = t
    tors = [X.pt_mul(i, t8) for i in range(8)]
    tors_enc = [X.pt_enc(t) for t in tors]
    for n in range(60 if QUICK else 300):
        sd = rng.randbytes(32)
        msg = rng.randbytes(rng.randrange(0, 80))
        pk, sig = X.ed_public(sd), X.ed_sign(sd, msg)
        out.append(('random_valid', pk, msg, sig))
        s = int.from_bytes(sig[32:], 'little')
        out.append(('S_plus_L', pk, msg, sig[:32] + (s + Lq).to_bytes(32, 'little')))
        if n % 10 == 0:
            out.append(('S_equals_L', pk, msg, sig[:32] + Lq.to_bytes(32, 'little')))
            out.append(('S_top_bits_set', pk, msg, sig[:63] + bytes([sig[63] | 0xE0])))
        # mixed order: A' = A + T, signed with the scalar of A; valid without cofactor iff [k]T is the identity
        a, prefix = X.ed_secret(sd)
        for ti in ((n % 7) + 1, ((n * 3) % 7) + 1):
            A2 = X.pt_enc(X.pt_add(X.pt_mul(a, X.BASE), tors[ti]))
            r = X._h512(prefix + msg) % Lq
            Rb = X.pt_enc(X.pt_mul(r, X.BASE))
            kk = X._h512(Rb + A2 + msg) % Lq
            out.append(('mixed_order_public_key', A2, msg, Rb + ((r + kk * a) % Lq).to_bytes(32, 'little')))
            R2 = X.pt_enc(X.pt_add(X.pt_mul(r, X.BASE), tors[ti]))
            k2 = X._h512(R2 + pk + msg) % Lq
            out.append(('mixed_order_R', pk, msg, R2 + ((r + k2 * a) % Lq).to_bytes(32, 'little')))
    # small-order A and R with S = 0, canonical and non-canonical encodings
    non_canon = [(p + 1).to_bytes(32, 'little'), p.to_bytes(32, 'little'),
                 ((p + 1) | (1 << 255)).to_bytes(32, 'little'), (p | (1 << 255)).to_bytes(32, 'little'),
                 (1 | (1 << 255)).to_bytes(32, 'little'), ((p - 1) | (1 << 255)).to_bytes(32, 'little')]
    zero = bytes(32)
    for i, Ae in enumerate(tors_enc):
        for Re in tors_enc:
            for msg in (b'', b'u3', b'small-order-%d' % i):
                out.append(('small_order_canonical', Ae, msg, Re + zero))
    for bad in non_canon:
        for good in tors_enc[:4]:
            out.append(('non_canonical_public_key', bad, b'u3', good + zero))
            out.append(('non_canonical_R', good, b'u3', bad + zero))
    sd = rng.randbytes(32)
    pk = X.ed_public(sd)
    n = 0
    while n < (20 if QUICK else 80):
        yb = rng.randrange(p).to_bytes(32, 'little')
        if X.pt_dec(yb) is None:
            sig = X.ed_sign(sd, b'x')
            out.append(('off_curve_public_key', yb, b'x', sig))
            out.append(('off_curve_R', pk, b'x', yb + sig[32:]))
            n += 1
    out.append(('wrong_length', pk[:31], b'x', X.ed_sign(sd, b'x')))
    out.append(('wrong_length', pk, b'x', X.ed_sign(sd, b'x')[:63]))
    return out


def part_ed25519(rng):
    vecs = ed_vectors(rng)
    data = b''.join(W.frame('S', pk, msg, sig) for _, pk, msg, sig in vecs)
    res = H.compare('ed25519', data)
    path = H.STREAMS / 'ed25519_jdk.frames'
    path.write_bytes(b''.join(W.frame('J', pk, msg, sig) for _, pk, msg, sig in vecs))
    jdk = H.run_java(['stream', path])
    path.unlink()
    fam = collections.OrderedDict()
    for (f, pk, msg, sig), py, jv, rs, jd in zip(vecs, res['python'], res['java'], res['rust'], jdk):
        row = fam.setdefault(f, {'vectors': 0, 'accepted': 0, 'java_differs': 0, 'rust_differs': 0, 'jdk_alone_differs': 0,
                                 'jdk_alone_accepts_what_the_rule_refuses': 0})
        row['vectors'] += 1
        row['accepted'] += py == '1'
        row['java_differs'] += jv != py
        row['rust_differs'] += rs != py
        row['jdk_alone_differs'] += jd != py
        row['jdk_alone_accepts_what_the_rule_refuses'] += (jd == '1' and py == '0')
    v = X.rfc8032_vectors(U.EXT / 'specs' / 'rfc8032.txt')
    rfc = [x for x in v if x['alg'] == 'Ed25519']
    return {'vectors': len(vecs), 'families': fam,
            'rfc8032': {'vectors_in_file': len(v), 'by_algorithm': dict(collections.Counter(x['alg'] for x in v)),
                        'ed25519_vectors': len(rfc),
                        'python_sign_and_verify_ok': sum(X.ed_public(x['secret']) == x['public'] and
                                                         X.ed_sign(x['secret'], x['message']) == x['signature'] and
                                                         X.ed_verify(x['public'], x['message'], x['signature']) for x in rfc)},
            'java_differs': res['diff']['java'], 'rust_differs': res['diff']['rust'],
            'jdk_alone_differs': sum(r['jdk_alone_differs'] for r in fam.values()),
            'jdk_alone_accepts_what_the_rule_refuses': sum(r['jdk_alone_accepts_what_the_rule_refuses'] for r in fam.values()),
            'java_version': subprocess.run(['java', '-version'], capture_output=True, text=True).stderr.split('\n')[0]}


def part_transparency(rng):
    """Inclusion, consistency, pins and split histories through the three verifiers."""
    e, st, rows = ST.u1_set('kmarket-hier', 16, 4)
    nmax = 12 if QUICK else 40
    honest, fork = ST.Log(), ST.Log()
    mans = [st.manifest(epoch=i + 1) for i in range(nmax)]
    for i, man in enumerate(mans):
        honest.append(man)
        fork.append(man if i < 3 else st.manifest(epoch=1000 + i))
    frames, expect, fams = [W.frame('T', ST.trust())], [], []

    def bundle(log, i, size, old=None, wit=ST.WITNESSES):
        man = mans[i]
        tr = log.evidence(i, size, old, wit)
        return W.enc_bundle(man, X.ed_sign(ST.PUB_SEED, W.SIGN_CONTEXT + man), tr)

    def add(fam, pin, b, want):
        frames.append(H.pin_frame(pin))
        frames.append(W.frame('B', b))
        expect.append(str(want))
        fams.append(fam)

    for n in range(1, nmax + 1):
        for i in sorted({0, n // 2, n - 1}):
            add('inclusion_honest', None, bundle(honest, i, n), W.OK)
        for m in range(1, n + 1):
            pin = (m, honest.tree.root(m))
            add('consistency_honest', pin, bundle(honest, n - 1, n, m), W.OK)
            if m > 3:
                add('consistency_pin_from_a_forked_history', (m, fork.tree.root(m)), bundle(honest, n - 1, n, m), W.R_CONSISTENCY)
            add('consistency_proof_missing', pin, bundle(honest, n - 1, n), W.R_CONSISTENCY)
            if m < n:
                add('consistency_proof_for_another_size', pin, bundle(honest, n - 1, n, m - 1 if m > 1 else m + 1), W.R_CONSISTENCY)
                add('rollback_to_a_smaller_tree', (n, honest.tree.root(n)), bundle(honest, m - 1, m, m), W.R_CONSISTENCY)
        if n > 3:
            # the log shows a forked tree: the manifest is not a leaf of it
            add('inclusion_in_a_forked_tree', None,
                W.enc_bundle(mans[n - 1], X.ed_sign(ST.PUB_SEED, W.SIGN_CONTEXT + mans[n - 1]), fork.evidence(n - 1, n)), W.R_INCLUSION)
            add('fork_with_one_witness', None, bundle(honest, n - 1, n, wit=ST.WITNESSES[:1]), W.R_WITNESS)
    data = b''.join(frames)
    res = H.compare('transparency', data)
    by = collections.OrderedDict()
    for f, want, py, jv, rs in zip(fams, expect, res['python'], res['java'], res['rust']):
        row = by.setdefault(f, {'cases': 0, 'expected_code': int(want), 'python_as_expected': 0, 'java_equals_python': 0,
                                'rust_equals_python': 0})
        row['cases'] += 1
        row['python_as_expected'] += py == want
        row['java_equals_python'] += jv == py
        row['rust_equals_python'] += rs == py
    cp = honest.evidence(nmax - 1)
    return {'cases': len(fams), 'families': by, 'java_differs': res['diff']['java'], 'rust_differs': res['diff']['rust'],
            'unexpected': sum(r['cases'] - r['python_as_expected'] for r in by.values()),
            'witnesses': len(ST.WITNESSES), 'threshold': ST.THRESHOLD, 'checkpoint_bytes': len(cp['checkpoint']),
            'inclusion_proof_hashes_at_size': {str(n): len(honest.tree.inclusion(n - 1, n)) for n in (1, 2, 8, nmax)},
            'example_checkpoint': cp['checkpoint'].decode('utf-8')}


# ------------------------------------------------------------------ streams
class Streams:
    """Writes chunk files, runs the three implementations on them, collects the comparison."""

    def __init__(self, workers):
        self.pool = cf.ProcessPoolExecutor(workers)
        self.threads = cf.ThreadPoolExecutor(4)
        self.pending = []
        self.n = 0
        H.STREAMS.mkdir(parents=True, exist_ok=True)

    def submit(self, frames, meta):
        path = H.STREAMS / f'chunk_{self.n:05d}.frames'
        self.n += 1
        with open(path, 'wb') as f:
            for fr in frames:
                f.write(fr)
        self.pending.append((path, meta, self.pool.submit(H.ref_file, str(path)), self.threads.submit(H.run_all, path)))

    def drain(self, sink, keep=0):
        while len(self.pending) > keep:
            path, meta, fpy, fjr = self.pending.pop(0)
            py = fpy.result()
            jv, rs = fjr.result()
            path.unlink()
            sink(meta, py, jv, rs)

    def close(self):
        self.pool.shutdown()
        self.threads.shutdown()


def main():
    t0 = time.time()
    LOGF.parent.mkdir(parents=True, exist_ok=True)
    LOGF.write_text('', encoding='utf-8')
    rng = random.Random(U.SEED + 31)
    H.build_java()
    H.build_rust()
    res = {'meta': {'quick': QUICK, 'requests_per_u1_set': N_SET, 'mutants_requested': N_MUT,
                    'javac': subprocess.run(['javac', '-version'], capture_output=True, text=True).stdout.strip() or
                    subprocess.run(['javac', '-version'], capture_output=True, text=True).stderr.strip(),
                    'javac_flags': '--release 21 -encoding UTF-8',
                    'rustc': subprocess.run(['rustc', '--version'], capture_output=True, text=True).stdout.strip(),
                    'rustc_flags': '-O --edition 2021 (no crate)',
                    'sources': {p.name: {'bytes': p.stat().st_size, 'lines': len(p.read_text(encoding='utf-8').split('\n'))}
                                for p in (H.JAVA_SRC / 'StandaloneVerifier.java', H.RUST_SRC, U.HERE / 'u3_ref.py',
                                          U.HERE / 'u3_wire.py', U.HERE / 'u3_crypto.py')},
                    'rust_binary_bytes': H.RUST_EXE.stat().st_size,
                    'test_keys': 'derived from public labels by SHA-256 (u3_stores.seed); they sign experiment data only'}}
    res['ed25519'] = part_ed25519(rng)
    say('ed25519', res['ed25519']['vectors'], 'java', res['ed25519']['java_differs'], 'rust', res['ed25519']['rust_differs'],
        'jdk alone differs', res['ed25519']['jdk_alone_differs'])
    res['rfc9162'] = part_transparency(rng)
    say('rfc9162', res['rfc9162']['cases'], 'unexpected', res['rfc9162']['unexpected'], 'java', res['rfc9162']['java_differs'],
        'rust', res['rfc9162']['rust_differs'])

    # ---------------- honest certificates, then mutants of the same cases
    honest = collections.OrderedDict()
    hon_tot = collections.Counter()
    mut = collections.OrderedDict()
    mut_tot = collections.Counter()
    codes = collections.Counter()
    follow = collections.Counter()
    examples = []
    streams = Streams(max(2, (os.cpu_count() or 4) - 4))
    sizes = collections.OrderedDict()

    def sink(meta, py, jv, rs):
        assert len(py) == len(jv) == len(rs) == len(meta), (len(py), len(jv), len(rs), len(meta))
        for (kind, group, fam, want), a, b, c in zip(meta, py, jv, rs):
            if kind == 'skip':
                continue
            if kind == 'honest':
                row = honest.setdefault(group, collections.Counter())
                row['certificates'] += 1
                row['python_as_expected'] += a == want
                row['java_equals_python'] += b == a
                row['rust_equals_python'] += c == a
                hon_tot['certificates'] += 1
                hon_tot['unexpected'] += a != want
                hon_tot['java_differs'] += b != a
                hon_tot['rust_differs'] += c != a
                if a != want and len(examples) < 20:
                    examples.append({'kind': 'honest', 'group': group, 'python': a, 'expected': want})
                continue
            if kind == 'follow':                            # a certificate checked after a mutated bundle
                follow['frames'] += 1
                follow['rejected'] += not a.startswith('0')
                follow['accepted_same_outcome'] += a == want
                follow['accepted_other_outcome'] += a.startswith('0') and a != want
                follow['java_differs'] += b != a
                follow['rust_differs'] += c != a
                continue
            row = mut.setdefault(fam, collections.Counter())
            row['mutants'] += 1
            acc = a.startswith('0')
            row['rejected'] += not acc
            mut_tot['mutants'] += 1
            mut_tot['rejected'] += not acc
            if acc:
                if kind == 'free' or a == want:
                    row['accepted_same_outcome'] += 1
                    mut_tot['accepted_same_outcome'] += 1
                else:
                    row['accepted_other_outcome'] += 1
                    mut_tot['accepted_other_outcome'] += 1
                    if len(examples) < 20:
                        examples.append({'kind': 'mutant', 'family': fam, 'group': group, 'python': a, 'honest': want})
            else:
                codes[W.REASON.get(int(a), a)] += 1
            if b != a:
                row['java_differs'] += 1
                mut_tot['java_differs'] += 1
            if c != a:
                row['rust_differs'] += 1
                mut_tot['rust_differs'] += 1
            if (b != a or c != a) and len(examples) < 20:
                examples.append({'kind': 'disagreement', 'family': fam, 'group': group, 'python': a, 'java': b, 'rust': c})

    cases_seen = collections.Counter()
    derive_bad = derive_n = 0
    u1_accept = u1_n = 0
    golden_forged = collections.Counter()
    weights = []
    all_cases = []

    def honest_stream(cs):
        frames = cs.frames()
        meta = [('honest', cs.group + (':' + cs.variant if cs.variant else '') + ':bundle', None, '0')]
        for cert, raw, expect, jb in cs.items:
            frames.append(W.frame('C', cert, raw))
            meta.append(('honest', cs.group + (':' + cs.variant if cs.variant else ''), None, expect))
        if cs.items:                                         # one certificate verified from scratch
            cert, raw, expect, jb = cs.items[0]
            frames.append(W.frame('F', cs.bundle, cert, raw))
            meta.append(('honest', cs.group + (':' + cs.variant if cs.variant else '') + ':from_scratch', None, expect))
        for change, fb in getattr(cs, 'forged', ()):
            frames.append(W.frame('C', fb, cs.items[0][1]))
            meta.append(('mutant', cs.group, 'golden: ' + change, cs.items[0][2]))
            golden_forged[change] += 1
        return frames, meta

    def gen():
        yield from golden_cases()
        yield from u1_cases()
        yield from u2_cases()

    plan = []                                                # (case index, item index, size)
    for cs in gen():
        fr, meta = honest_stream(cs)
        streams.submit(fr, meta)
        streams.drain(sink, keep=6)
        cases_seen[cs.group + (':' + cs.variant if cs.variant else '')] += 1
        d = getattr(cs, 'derive', (0, 0))
        derive_bad += d[0]
        derive_n += d[1]
        if hasattr(cs, 'u1_accepted') and cs.variant == '':
            u1_accept += cs.u1_accepted
            u1_n += len(cs.items)
        if cs.group in ('u1_sets', 'u2_packaged', 'golden_certificates', 'fixed_cases', 'u1_rule_l') and cs.items:
            key = cs.group + (':' + cs.variant if cs.variant else '')
            row = sizes.setdefault(cs.name + (' [' + cs.variant + ']' if cs.variant else ''), {})
            row.update(certificates=len(cs.items), mean_certificate_bytes_v2=round(sum(len(c) for c, *_ in cs.items) / len(cs.items), 1),
                       bundle_bytes=len(cs.bundle), manifest_bytes=len(W.dec_bundle(cs.bundle)['manifest']),
                       mean_pages=round(sum(len(W.dec_cert(c)['pages']) for c, *_ in cs.items) / len(cs.items), 3))
            if cs.items[0][3] is not None:
                row['mean_certificate_bytes_u1_json_accounting'] = round(sum(jb for *_, jb in cs.items) / len(cs.items), 1)
            if cs.variant == '':
                row['store'] = cs.st.shape()
            if hasattr(cs, 'pages_saved'):
                row['pages_saved_by_rule_l'] = cs.pages_saved
            # keep the case for the mutation phase (stores stay in memory; the big ones only once per variant)
            all_cases.append(cs)
            for i, (cert, raw, expect, jb) in enumerate(cs.items):
                weights.append((len(all_cases) - 1, i, 1.0 / (1.0 + len(cert) / 1500.0)))
        if cases_seen.total() % 40 == 0:
            say('honest cases', cases_seen.total(), dict(hon_tot), round(time.time() - t0, 1), 's')
    streams.drain(sink)
    say('honest done', dict(hon_tot), 'derive', derive_bad, '/', derive_n, 'u1 verify', u1_accept, '/', u1_n, round(time.time() - t0, 1), 's')

    # ---------------- mutants
    tw = sum(w for *_, w in weights)
    per_case = collections.defaultdict(list)
    for ci, i, w in weights:
        per_case[ci].append((i, max(6, round(N_MUT * w / tw))))
    made = 0
    for ci, plan in per_case.items():
        cs = all_cases[ci]
        st = cs.st
        entries = {i: st.entries[i] for i in range(len(st.entries))} if len(st.entries) <= 300 else \
            {i: st.entries[i] for i in rng.sample(range(len(st.entries)), 300)}
        pool_pages = list(st.pages.values()) if len(st.pages) <= 400 else [st.pages[h] for h in rng.sample(sorted(st.pages), 400)]
        frames, meta, size = cs.frames(), [('skip', None, None, None)], 0
        group = cs.group + (':' + cs.variant if cs.variant else '')

        def flush():
            nonlocal frames, meta, size
            if len(meta) > 1:
                streams.submit(frames, meta)
                streams.drain(sink, keep=10)
            frames, meta, size = cs.frames(), [('skip', None, None, None)], 0

        for i, n in plan:
            cert, raw, expect, jb = cs.items[i]
            attrs, parents = W.dec_request(raw)
            mine = set(W.dec_cert(cert)['pages'])
            foreign = [p for p in pool_pages[:60] if p not in mine]
            nb = n * 55 // 100
            gens = [(('byte: ' + f), b) for f, b in M.byte_mutants(rng, cert, nb)]
            gens += [(('cert: ' + f), b) for f, b in M.cert_mutants(rng, cert, n - nb, attrs, parents, entries, foreign,
                                                                    pinned=cs.ob_mode is not None)]
            for fam, b in gens:
                fr = W.frame('C', b, raw)
                frames.append(fr)
                meta.append(('mutant', group, fam, expect))
                size += len(fr)
                made += 1
            if i % 7 == 0:                                   # the request itself perturbed: parser parity only
                for fam, b in M.byte_mutants(rng, raw, 3):
                    frames.append(W.frame('C', cert, b))
                    meta.append(('free', group, 'request: ' + fam, None))
                    made += 1
            if size > 40_000_000 or len(meta) > 15000:
                flush()
        flush()
        # bundle mutants of this case: B (verdict) then one certificate against whatever epoch is installed
        if cs.items and len(cs.bundle) < 60000:
            cert, raw, expect, jb = cs.items[0]
            frames, meta = [W.frame('T', ST.trust())], []
            nb = 40 if QUICK else (260 if cs.group != 'fixed_cases' else 30)
            for fam, b in M.bundle_mutants(rng, cs.bundle, nb, st, cs.log, ST.PUB_SEED):
                frames.append(W.frame('B', b))
                meta.append(('free', group, 'bundle: ' + fam, None))
                frames.append(W.frame('C', cert, raw))
                meta.append(('follow', group, None, expect))
                made += 1
            streams.submit(frames, meta)
            streams.drain(sink, keep=10)
        if ci % 25 == 0:
            say('mutants', made, dict(mut_tot), round(time.time() - t0, 1), 's')
    streams.drain(sink)
    say('mutants done', dict(mut_tot), round(time.time() - t0, 1), 's')
    streams.close()

    res['honest'] = {'groups': {k: dict(v) for k, v in honest.items()}, 'cases': dict(cases_seen), 'total': dict(hon_tot),
                     'derived_bags_recomputed_from_raw_requests': {'compared': derive_n, 'different': derive_bad},
                     'u1_checker_on_the_same_certificates': {'certificates': u1_n, 'accepted': u1_accept},
                     'golden_forgeries': dict(golden_forged)}
    for k in ('unexpected', 'java_differs', 'rust_differs'):
        res['honest']['total'].setdefault(k, 0)
    res['mutants'] = {'total': dict(mut_tot), 'families': {k: dict(v) for k, v in sorted(mut.items())},
                      'rejection_codes': dict(codes.most_common()), 'examples': examples,
                      'certificates_checked_after_a_mutated_bundle': {k: follow.get(k, 0) for k in
                                                                     ('frames', 'rejected', 'accepted_same_outcome',
                                                                      'accepted_other_outcome', 'java_differs', 'rust_differs')}}
    for k in ('accepted_other_outcome', 'java_differs', 'rust_differs', 'accepted_same_outcome'):
        res['mutants']['total'].setdefault(k, 0)
    res['wire_sizes'] = sizes
    res['meta']['seconds_crosscheck'] = round(time.time() - t0, 1)
    U.dump(OUT, res)

    # ---------------- timing
    res['timing'] = part_timing(all_cases)
    res['meta']['seconds'] = round(time.time() - t0, 1)
    U.dump(OUT, res)
    say('written', OUT.name, res['meta']['seconds'], 's')


BENCH = ('kmarket-hier@k16/first', 'gpms@k16/first', 'continue-a@k16', 'itrust3-10@k16', 'conference3@k16', 'iam_identity_3_policies',
         'iam_bundle', 'iam_corpus_1729_identities', 'cedar_photoapp', 'cedar_tax_preparer', 'cedar_streaming_service',
         'uci_asof_first_150000_events', 'xacml_itrust3_40')


def part_timing(cases):
    """Per store: time of one certificate check with a cached epoch, of a full check (bundle +
    certificate) with transparency evidence, and of a full check with the publisher signature only."""
    out = collections.OrderedDict()
    n_c, n_f = (40, 10) if QUICK else (150, 40)
    for cs in cases:
        if cs.variant not in ('', 'ri') or cs.name not in BENCH or cs.group not in ('u1_sets', 'u2_packaged'):
            continue
        key = cs.name + (' [root_inline]' if cs.variant == 'ri' else '')
        if cs.variant == 'ri' and cs.name not in ('iam_bundle', 'uci_asof_first_150000_events', 'continue-a@k16'):
            continue
        items = cs.items[:n_c]
        frames = [W.frame('T', ST.trust()), W.frame('B', cs.bundle)]
        frames += [W.frame('C', c, rq) for c, rq, *_ in items]
        frames += [W.frame('F', cs.bundle, c, rq) for c, rq, *_ in items[:n_f]]
        plain = cs.st.bundle(None, ob_mode=cs.ob_mode, ri=cs.ri)
        f2 = [W.frame('T', ST.trust(False))] + [W.frame('F', plain, c, rq) for c, rq, *_ in items[:n_f]]
        p1, p2 = H.STREAMS / 'bench_t.frames', H.STREAMS / 'bench_v.frames'
        p1.write_bytes(b''.join(frames))
        p2.write_bytes(b''.join(f2))
        row = {'certificates': len(items), 'mean_certificate_bytes': round(sum(len(c) for c, *_ in items) / len(items), 1),
               'bundle_bytes_with_transparency': len(cs.bundle), 'bundle_bytes_signature_only': len(plain)}
        for impl, run, warm, reps in (('java', H.run_java, 6 if QUICK else 40, 5 if QUICK else 20),
                                      ('rust', H.run_rust, 1, 5 if QUICK else 20)):
            a = json.loads(run(['bench', p1, warm, reps])[0])
            b = json.loads(run(['bench', p2, warm, reps])[0])
            assert a['errors'] == 0 and b['errors'] == 0, (key, impl)

            def us(d):
                return None if d is None else {k: (round(v / 1000.0, 1) if k != 'n' else v) for k, v in d.items()}

            row[impl] = {'cached_epoch_us': us(a['cached_ns']), 'full_with_transparency_us': us(a['full_ns']),
                         'bundle_with_transparency_us': us(a['bundle_ns']), 'full_signature_only_us': us(b['full_ns']),
                         'bundle_signature_only_us': us(b['bundle_ns'])}
        p1.unlink()
        p2.unlink()
        out[key] = row
        say('timing', key, 'java p50 cached/full', row['java']['cached_epoch_us']['p50'], row['java']['full_with_transparency_us']['p50'],
            'rust', row['rust']['cached_epoch_us']['p50'], row['rust']['full_with_transparency_us']['p50'])
    return out


if __name__ == '__main__':
    main()
