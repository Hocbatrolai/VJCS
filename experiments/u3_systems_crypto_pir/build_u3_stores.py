import sys; sys.dont_write_bytecode = True
r"""U3 stores on disk for the network experiments (E4, E5, E6, A1), the PIR calibration (E9)
and the Azure bundle.

For five XACML sets of U1 and the eight stores of the U2 package, at k = 16 and k = 2:
    work/stores/<name>_k<k>/pages.bin           one record per page: 32-byte hash + v2 page
                            requests.bin        one record per request: decision byte + raw request
                            trust.bin           trust anchors (publisher, log, witnesses)
                            bundle.bin          signed manifest + transparency evidence
                            bundle_ri.bin       the same with root_inline
                            bundle_km.bin, bundle_km_ri.bin   Merkle key table variants
                            policy.bin(.gz)     the policy source a monolithic PDP would pull (E5)
    work/store_shapes_v2.json                   (N_pages, B_max) and S1 certificate sizes per store and k
    results/u3_stores_built.json                index of what was written, with the header-cap ablation

Run:  python -I -B -X utf8 build_u3_stores.py [quick]
"""
import gzip
import hashlib
import io
import json
import math
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u3_common as U  # noqa: E402
import u3_wire as W  # noqa: E402
import u3_stores as ST  # noqa: E402

A, C, K, S = U.A, U.C, U.K, U.S
QUICK = 'quick' in sys.argv[1:]
STORES = U.WORK / 'stores'
OUT = U.RESULTS / 'u3_stores_built.json'
SHAPES = U.WORK / 'store_shapes_v2.json'
PROVERS = ('S0', 'S1', 'S1D', 'S2', 'B0')
N_PROVE = 100
PIR_NAME = {'iam_corpus_1729_identities': 'iam_corpus_1729', 'uci_asof_first_150000_events': 'uci_asof_150k',
            'xacml_itrust3_40': 'itrust3-40'}


def gz(data):
    buf = io.BytesIO()
    with gzip.GzipFile(filename='', mode='wb', fileobj=buf, mtime=0, compresslevel=6) as g:
        g.write(data)
    return buf.getvalue()


def emit(name, kind, k, e, items, policy, shapes, index, s1d=None):
    """items: [(raw request bytes, request object, expected decision)]"""
    t0 = time.time()
    if s1d is None:
        s1d = ST.calibrate_s1d(e, [r for _, r, _ in items[:60]])
    st = ST.Store2.of_engine(e, f'{name}@k{k}', kind, s1d=s1d)
    folder = STORES / f'{name}_k{k}'
    log = ST.Log()
    sizes = st.write(folder, [(d, raw) for raw, _, d in items], log)
    pol = {}
    if policy is not None:
        (folder / 'policy.bin').write_bytes(policy)
        (folder / 'policy.bin.gz').write_bytes(gz(policy))
        pol = {'policy_bytes': len(policy), 'policy_gzip_bytes': len(gz(policy))}
    pages, rounds, cbytes, padded, bad = [], [], [], [], 0
    sample = items if len(items) <= 300 else items[:300]
    strategy = 'S1D' if s1d else 'S1'
    for raw, req, want in sample:
        d, _, run, _ = S.prove(e, req, strategy)
        bad += d != want
        n = len(run.cut.opened)
        pages.append(n)
        rounds.append(n)
        cbytes.append(len(st.cert(d, sorted(run.cut.opened), [e.kid[i] for i in run.read])))
        padded.append((2 ** math.ceil(math.log2(max(n, 1)))) * max(len(p) for p in st.pages.values()))
    # what the Java provers must reproduce, certificate for certificate (U3Prover prove-all)
    lines = []
    for strategy2 in PROVERS:
        for i, (raw, req, want) in enumerate(items[:N_PROVE]):
            if strategy2 == 'B0':
                run = S.run_b0(e, req)
                vs = run.cut.values()
                d = next(iter(vs)) if len(vs) == 1 else S.decide(run, 'S1')
            else:
                d, _, run, _ = S.prove(e, req, strategy2)
            sha = hashlib.sha256(st.cert(d, sorted(run.cut.opened), [e.kid[j] for j in run.read])).hexdigest()[:16]
            lines.append(f'{strategy2} {i} {d} {len(run.cut.opened)} {len(run.read)} {sha}')
    (folder / 'provers_expected.txt').write_text('\n'.join(lines) + '\n', encoding='utf-8', newline='\n')
    sh = st.shape()
    srt = sorted(pages)
    row = {'kind': kind, 'k': k, 'folder': folder.name, 'n_pages': sh['n_pages'], 'index_bytes': sh['bytes'], 'b_max': sh['b_max'],
           'keys': sh['keys'], 'json_index_bytes': sh['json_bytes'], 'json_b_max': sh['json_b_max'], 's1h_bit_is_s1d': bool(s1d),
           'requests': len(items), 'decisions': {d: sum(x[2] == d for x in items) for d in sorted({x[2] for x in items})},
           'cert_pages_mean': round(sum(pages) / len(pages), 3), 'cert_pages_p99': srt[min(len(srt) - 1, int(0.99 * len(srt)))],
           'cert_pages_max': srt[-1], 'cert_bytes_mean': round(sum(cbytes) / len(cbytes), 1),
           's1_round_trips_mean': round(sum(rounds) / len(rounds), 3),
           'a1_bucketed_padded_bytes_mean': round(sum(padded) / len(padded), 1), 'prover_disagrees_with_expected': bad,
           'bundle_bytes': sizes, 'seconds': round(time.time() - t0, 1)}
    row.update(pol)
    index[f'{name}_k{k}'] = row
    shapes.setdefault(PIR_NAME.get(name, name), {})[str(k)] = {
        key: row[key] for key in ('n_pages', 'b_max', 'cert_pages_mean', 'cert_pages_p99', 'cert_pages_max', 'cert_bytes_mean',
                                  'index_bytes', 's1_round_trips_mean', 'a1_bucketed_padded_bytes_mean')}
    print(f'{name}_k{k}', {x: row[x] for x in ('n_pages', 'index_bytes', 'b_max', 'cert_pages_mean', 'cert_bytes_mean', 's1h_bit_is_s1d')},
          row['seconds'], 's', flush=True)
    return st


def caps(index):
    """U2 section 0.3-2: the header token cap against the padded bytes of Theorem 2, on v2 pages."""
    import u2_iam as I
    out = {}
    for name, kind, engs, items, pol in ST.u2_rebuilt({'iam_identity_3_policies', 'iam_bundle'} if QUICK else
                                                      {'iam_identity_3_policies', 'iam_bundle', 'iam_corpus_1729_identities'}, k2=False):
        tree = engs[16].tree
        rows = {}
        for cap in (8, 16, 64, None):
            e = engs[16] if cap == 64 else I.engine(tree, k=16, hcap=cap, **({'lift': True}))
            st = ST.Store2.of_engine(e, name, kind)
            bmax = max(len(p) for p in st.pages.values())
            sample = items[:200]
            pages, plain, padded, bad = [], [], [], 0
            for n, raw, req, want in sample:
                d, _, run, _ = S.prove(e, req, 'S1')
                bad += d != want
                m = len(run.cut.opened)
                pages.append(m)
                plain.append(len(st.cert(d, sorted(run.cut.opened), [e.kid[i] for i in run.read])))
                padded.append((2 ** math.ceil(math.log2(max(m, 1)))) * bmax if m else 0)
            rows['none' if cap is None else str(cap)] = {
                'index_pages': len(st.pages), 'index_bytes': sum(len(p) for p in st.pages.values()), 'b_max': bmax,
                'mean_pages': round(sum(pages) / len(pages), 3), 'mean_certificate_bytes': round(sum(plain) / len(plain), 1),
                'mean_padded_bytes': round(sum(padded) / len(padded), 1), 'max_padded_bytes': max(padded),
                'distinct_padded_sizes': len(set(padded)), 'wrong': bad}
        out[name] = rows
        print('caps', name, {c: (r['mean_pages'], r['b_max'], r['mean_padded_bytes']) for c, r in rows.items()}, flush=True)
    return out


def main():
    t0 = time.time()
    index, shapes = {}, {}
    sets = ST.E4_SETS if not QUICK else ('kmarket-hier', 'conference3')
    for name in sets:
        tree, path, xi = C.load_set(name)
        n = min(300, {'kmarket-hier': 300, 'conference3': 300, 'continue-a': 150, 'gpms': 300, 'itrust3-10': 200}.get(name, 200))
        if name == 'gpms':
            import u2_workloads as WL
            reqs = C.requests(tree, xi, 150) + WL.W3(tree, xi).requests(150)      # W1 alone is 95% NotApplicable
        else:
            reqs = C.requests(tree, xi, n)
        sem = K.CE.Semantics(tree)
        policy = Path(path).read_bytes()
        for k in (16, 2):
            e = C.Engine(tree, xi, k, 'ii')
            emit(name, 'xacml-3.0', k, e, [(ST.raw_xacml(r), r, C.decide(tree, sem, r)) for r in reqs], policy, shapes, index)
    want = {'iam_identity_3_policies', 'cedar_photoapp'} if QUICK else None
    for name, kind, engs, items, pol in ST.u2_rebuilt(want, k2=True):
        for k, e in engs.items():
            emit(name, kind, k, e, [(raw, req, d) for _, raw, req, d in items], pol[0] if pol else None, shapes, index)
    res = {'stores': index, 'header_token_cap_ablation': caps(index), 'seconds': round(time.time() - t0, 1)}
    U.dump(OUT, res)
    U.dump(SHAPES, shapes)
    print('written', OUT.name, SHAPES.name, res['seconds'], 's')


if __name__ == '__main__':
    main()
