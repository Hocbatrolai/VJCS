import sys; sys.dont_write_bytecode = True
r"""U2 -> U3 / U4: benchmark stores, requests and certificates in a neutral format.

A Java or Rust server loads a store from this package and never touches git, CSV or the
Python compilers.  Every store comes with requests, their expected decision and the S1
certificate of U2; every certificate in the package was checked here with the unchanged
u1_algebra.verify against the packaged manifest and the packaged request view only.

results/u2_benchmark_stores_for_u3.json      the index: format, manifests, statistics
results/stores/<name>.pages.jsonl.gz         one page per line: {"pid": sha256, "page": canonical JSON text}
results/stores/<name>.requests.jsonl.gz      one request per line:
     {"id", "class", "raw": request as the front-end saw it (for people),
      "view": {key id: [values]}   request attributes xi and the support keys of the certificate,
      "decision": "P" | "D" | "NA" | "IP" | "ID" | "IDP",
      "certificate": {"pages": [pid, ...], "support": [key id, ...]}, "pages": n, "bytes": n}
A certificate is rebuilt as {decision, pages: the bytes of the listed pids, support: {kid:
support_page(kid, view[kid])}}.  Values are JSON strings, numbers or booleans; a date is
["date", "YYYY-MM-DD"] as in the U1 golden vectors.

Run:  python -I -B -X utf8 export_u3_stores.py
"""
import gzip
import io
import json
import random
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u2_common as K  # noqa: E402
import u2_iam as I  # noqa: E402
import u2_iam_oracle as O  # noqa: E402
import u2_cedar as X  # noqa: E402
import u2_cedar_oracle as CO  # noqa: E402
import u2_bitemporal as B  # noqa: E402
import u2_workloads as W  # noqa: E402
from u2_common import P, D  # noqa: E402

C, S, A = K.C, K.S, K.A
STORES = K.RESULTS / 'stores'
OUT = K.RESULTS / 'u2_benchmark_stores_for_u3.json'


def gz_lines(path, rows):
    """Deterministic gzip (no file name, mtime 0) of one JSON document per line."""
    buf = io.BytesIO()
    with gzip.GzipFile(filename='', mode='wb', fileobj=buf, mtime=0) as g:
        for r in rows:
            g.write((json.dumps(r, ensure_ascii=False, separators=(',', ':')) + '\n').encode('utf-8'))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(buf.getvalue())
    return len(buf.getvalue())


def enc_bag(bag):
    return [A.enc(v) for v in bag]


def pack(name, kind, e, items, note, manifest=None):
    """items: [(id, class, raw, request object for the engine, expected decision or None)]."""
    man = manifest or e.manifest()
    reqs, wrong = [], 0
    for rid, cls, raw, req, want in items:
        d, _, run, _ = S.prove(e, req, 'S1')
        wrong += want is not None and d != want
        cert = e.certificate(run.cut, req, d, run.read)
        kids = [e.kid[i] for i in sorted(set(e.xi_idx) | set(run.read))]
        view = {kid: tuple(req.bag(e.keys[e.kidx[key]])) for kid, key in ((e.kid[i], e.keys[i]) for i in sorted(set(e.xi_idx) | set(run.read)))}
        ok, why = A.verify(cert, man, view)                 # a plain dict: nothing is recomputed
        assert ok, (name, rid, why)
        reqs.append({'id': rid, 'class': cls, 'raw': raw, 'view': {k: enc_bag(v) for k, v in view.items()}, 'decision': d,
                     'certificate': {'pages': [A.page_hash(p) for p in cert['pages']], 'support': sorted(cert['support'])},
                     'pages': len(cert['pages']), 'bytes': e.cert_bytes(run.cut, req, run.read)[1]})
        assert len(kids) == len(view)
    assert wrong == 0, (name, wrong)
    pages = [{'pid': pid, 'page': e.raw[pid].decode('utf-8')} for pid in sorted(e.raw)]
    b1 = gz_lines(STORES / f'{name}.pages.jsonl.gz', pages)
    b2 = gz_lines(STORES / f'{name}.requests.jsonl.gz', reqs)
    n = len(reqs)
    row = {'kind': kind, 'note': note, 'k': e.k, 'header_mode': e.mode, 'manifest': man,
           'pages_file': f'stores/{name}.pages.jsonl.gz', 'requests_file': f'stores/{name}.requests.jsonl.gz',
           'statistics': {'index_pages': len(pages), 'index_bytes': sum(len(e.raw[p]) for p in e.raw), 'keys': len(man['keys']),
                          'request_attributes': len(man['xi']), 'max_page_bytes': max(len(v) for v in e.raw.values()),
                          'requests': n, 'decisions': {d: sum(r['decision'] == d for r in reqs) for d in sorted({r['decision'] for r in reqs})},
                          'mean_certificate_pages': round(sum(r['pages'] for r in reqs) / n, 3),
                          'mean_certificate_bytes': round(sum(r['bytes'] for r in reqs) / n, 1),
                          'gzip_bytes': {'pages': b1, 'requests': b2}}}
    print(name, row['statistics'], flush=True)
    return row


def iam_items(docs, reqs):
    out = []
    for n, r in enumerate(reqs):
        cls = O.decide(docs, r)
        ctx = I.ctx_of(r)
        out.append((n, cls, r, K.DReq(ctx), P if cls == 'Allow' else D))
    return out


def main():
    t0 = time.time()
    res = {'format': __doc__, 'stores': {}}
    st = res['stores']
    docs, _ = I.load_corpus('snapshot')
    names = sorted(docs)
    rng = random.Random(K.SEED + 41)
    w4 = I.W4(I.load_registry(), K.SEED + 42)

    pick = rng.sample(names, 3)
    gdocs = [docs[n] for n in pick]
    st['iam_identity_3_policies'] = pack('iam_identity_3_policies', 'aws-iam', I.engine(I.identity_tree('id3', gdocs, 'doc')),
                                         iam_items(gdocs, w4.requests(gdocs, 60)), f'identity with {pick}, document layout')
    bundle, tot = [], 0
    for n in rng.sample(names, len(names)):
        if tot >= 300:
            break
        k = len(I.stmts(docs[n]))
        if 0 < k and tot + k <= 400:
            bundle.append(n)
            tot += k
    gdocs = [docs[n] for n in bundle]
    st['iam_bundle'] = pack('iam_bundle', 'aws-iam', I.engine(I.identity_tree('bundle', gdocs, 'trie')),
                            iam_items(gdocs, w4.requests(gdocs, 120)), f'{len(bundle)} policies, {tot} statements, trie layout')

    idents = [('role/' + n, [docs[n]]) for n in names]
    tree = I.store_tree('corpus', idents, 'trie')
    e = I.engine(tree)
    items = []
    for n in range(600):
        nm = rng.choice(names)
        r = w4.requests([docs[nm]], 1, principal='role/' + nm)[0]
        cls = O.decide([docs[nm]], r)
        items.append((n, cls, r, K.DReq(I.ctx_of(r)), P if cls == 'Allow' else D))
    st['iam_corpus_1729_identities'] = pack('iam_corpus_1729_identities', 'aws-iam', e, items,
                                            'the sealed snapshot as one account: 1,729 single-policy identities, 10,145 statements, trie layout')

    for cname in ('photoapp', 'tax_preparer', 'streaming_service'):
        case = X.Case(cname)
        tree = X.policy_tree(cname, case.policies)
        items = []
        for n, r in enumerate([q for _, _, q in case.samples] + case.grid(150)):
            dec = CO.authorize(case.policies, r, case.store)[0]
            raw = {'principal': CO.ent_str(r.principal), 'action': CO.ent_str(r.action), 'resource': CO.ent_str(r.resource)}
            items.append((n, dec, raw, K.DReq(X.CedarCtx(case.store, r)), P if dec == 'Allow' else D))
        st['cedar_' + cname] = pack('cedar_' + cname, 'cedar', X.engine(tree), items,
                                    f'cedar-examples {cname}: {len(case.policies)} policies, shipped requests first')

    events, _ = B.load_uci()
    sub = events[:150000]
    store = B.IntervalStore('uci-150k', 'resource', 'subject')
    B.replay_uci(sub, 86400, store)
    log = B.PairLog(sub)
    tfin = sub[-1][0]
    items = []
    pairs = sorted(log.by_pair)
    for n in range(600):
        e0 = sub[rng.randrange(len(sub))]
        pair = (e0[3], e0[4]) if n % 4 else (rng.choice(pairs)[0], rng.choice(pairs)[1])
        v = e0[1] + rng.randrange(-86400, 7 * 86400)
        want = P if log.state(pair, v, tfin) else D
        items.append((n, 'Permit' if want == P else 'Deny', {'resource': pair[0], 'subject': pair[1], 'vtime': v},
                      K.DReq(store.ctx(pair[0], v, pair[1])), want))
    st['uci_asof_first_150000_events'] = pack('uci_asof_first_150000_events', 'bitemporal-acl', store.eng, items,
                                              'UCI access history, events recorded up to %d (the first 150,000); as-of queries with vtime' % tfin)
    st['uci_asof_first_150000_events']['statistics'].update(rules=len(store.items), targets=len(store.shape_items))

    path = C.DATA / 'xacml_policies_xpa' / 'itrust3-40.xml'
    tree = C.compile_files([path], name='itrust3-40')
    xi = frozenset(k for k in tree.keys if not k.selector and k.attr_id.endswith(('subject-id', 'action-id')))
    e = C.Engine(tree, xi, 16, 'ii')
    sem = K.CE.Semantics(tree)
    items = []
    for n, r in enumerate(C.requests(tree, xi, 150) + W.W3(tree, xi).requests(150)):
        want = C.decide(tree, sem, r)
        items.append((n, A.PHI[want], {k.label(): [A.text(v) for v in b] for k, b in r.bags.items()}, r, want))
    st['xacml_itrust3_40'] = pack('xacml_itrust3_40', 'xacml-3.0', e, items, 'iTrust3-40 (2,560 rules); 150 requests W1 then 150 requests W3')

    res['seconds'] = round(time.time() - t0, 1)
    res['total_gzip_bytes'] = sum(sum(s['statistics']['gzip_bytes'].values()) for s in st.values())
    K.dump(OUT, res)
    print('stores', len(st), 'gzip bytes', res['total_gzip_bytes'], res['seconds'], 's')


if __name__ == '__main__':
    main()
