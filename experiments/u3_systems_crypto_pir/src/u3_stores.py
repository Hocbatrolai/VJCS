import sys; sys.dont_write_bytecode = True
r"""U3 stores: U1 / U2 engines -> wire v2 stores, signed manifests, transparency log, certificates.

Sources (all through the read-only U1 / U2 code):
  u1_sets()          13 XACML sets of U1 + iTrust3-20 + the five FACPL sets, k in {2, 16}
  u2_rebuilt()       the eight stores of the U2 package, rebuilt with the U2 code in the order
                     of export_u3_stores.py (same random streams), at k = 16 and, for the
                     experiments, k = 2; the k = 16 root hash must equal the packaged one
  golden()           the certificates and fixed cases of u1_golden_vectors.json

Test keys are derived from public labels (they sign experiment data only).
"""
import gzip
import hashlib
import json
import random
import time
from pathlib import Path

import u3_common as U
import u3_crypto as X
import u3_wire as W
import u3_ref as R

K, C, S, A = U.K, U.C, U.S, U.A


def seed(label):
    return hashlib.sha256(b'u3-test-key:' + label.encode('ascii')).digest()


PUB_SEED, LOG_SEED = seed('publisher'), seed('log')
WITNESSES = [('w%d.u3.example/witness' % i, seed('witness-%d' % i)) for i in (1, 2, 3)]
THRESHOLD = 2
ORIGIN = 'u3.example/policy-log'
PUB_PK, LOG_PK = X.ed_public(PUB_SEED), X.ed_public(LOG_SEED)
WIT_PKS = [(n, X.ed_public(s)) for n, s in WITNESSES]
RECORDED_AT = 1797120000            # 2026-12-13 00:00:00 UTC, the transaction time of the test epochs


def trust(transparency=True):
    return W.enc_trust({'publisher': PUB_PK, 'log': {'origin': ORIGIN, 'pk': LOG_PK, 'threshold': THRESHOLD,
                                                    'witnesses': WIT_PKS} if transparency else None})


class Log:
    """The transparency log of the publisher: manifests as leaves, checkpoints on demand."""

    def __init__(self, prefill=0):
        self.tree = X.Tree()
        self.time = RECORDED_AT
        for i in range(prefill):                  # earlier epochs of the same log: proofs are then not trivial
            self.tree.append(X.leaf_hash(b'earlier epoch %d' % i))

    def append(self, manifest):
        return self.tree.append(X.leaf_hash(manifest))

    def evidence(self, index, size=None, old=None, witnesses=WITNESSES):
        size = len(self.tree.leaves) if size is None else size
        cp = X.sign_checkpoint(ORIGIN, size, self.tree.root(size), LOG_SEED, witnesses, self.time)
        return {'checkpoint': cp, 'index': index, 'inclusion': self.tree.inclusion(index, size),
                'consistency': None if old is None else (old, self.tree.consistency(old, size))}


class Store2:
    """One policy store in wire v2."""

    def __init__(self, name, kind, k, hmode, pages_json, root_hdr, kids, xi, s1d=False, cap=0):
        self.name, self.kind, self.k, self.hmode, self.s1d, self.cap = name, kind, k, hmode, s1d, cap
        self.pages, self.hmap = W.transcode_pages(pages_json, [root_hdr['h']])
        self.root = dict(root_hdr, h=self.hmap[root_hdr['h']])
        self.kids, self.xi = list(kids), sorted(xi)
        self.entries = [W.key_entry(kid) for kid in kids]
        self.kidx = {kid: i for i, kid in enumerate(kids)}
        self._kt = None
        self.json_bytes = sum(len(p) for p in pages_json.values())
        self.json_max = max(len(p) for p in pages_json.values())

    @staticmethod
    def of_engine(e, name, kind, **kw):
        return Store2(name, kind, e.k, e.mode, e.raw, e.root_hdr, e.kid, e.xi_idx, **kw)

    def key_tree(self):
        if self._kt is None:
            self._kt = X.Tree([X.leaf_hash(W.enc_key(en), X.D_KEY) for en in self.entries])
        return self._kt

    def manifest(self, epoch=1, ob_mode=None, ri=False, km=False, obl=False, recorded_at=RECORDED_AT):
        fl = (W.F_S1D if self.s1d else 0) | (W.F_RI if ri else 0) | (W.F_OBL if obl else 0) | (W.F_KM if km else 0)
        m = {'store': self.name, 'epoch': epoch, 'recorded_at': recorded_at, 'k': self.k, 'hmode': self.hmode,
             'ob_mode': ob_mode, 'flags': fl, 'token_cap': self.cap, 'root': self.root, 'nkeys': len(self.entries),
             'keys': self.entries, 'xi': self.xi, 'xi_entries': {i: self.entries[i] for i in self.xi},
             'root_page': self.pages[self.root['h']] if ri else None}
        if km:
            m['keys_root'] = self.key_tree().root()
        return W.enc_manifest(m)

    def bundle(self, log=None, old=None, witnesses=WITNESSES, **kw):
        man = self.manifest(**kw)
        sig = X.ed_sign(PUB_SEED, W.SIGN_CONTEXT + man)
        tr = None
        if log is not None:
            tr = log.evidence(log.append(man), old=old, witnesses=witnesses)
        return W.enc_bundle(man, sig, tr)

    def cert(self, decision, page_pids, support_kids, ob_mode=None, obligations=(), km=False, ri=False, bags=None):
        """U1-level certificate (U1 page ids, key identifier strings) -> v2 bytes.  With km the
        support keys outside xi carry their entry and its inclusion proof; with ri the root page
        is left out (it travels in the manifest); bags: {kid: values} claimed by the prover."""
        rh = self.root['h']
        pages = [self.pages[self.hmap[p]] for p in page_pids if not (ri and self.hmap[p] == rh)]
        sup = []
        for kid in support_kids:
            i = self.kidx[kid]
            proof = None
            if km and i not in self.xi:
                proof = (self.entries[i], self.key_tree().inclusion(i))
            sup.append((i, proof, None if bags is None or kid not in bags else list(bags[kid])))
        return W.enc_cert({'decision': decision, 'ob_mode': ob_mode, 'obligations': [(o[0], o[1], tuple(tuple(p) for p in o[2]))
                                                                                   for o in obligations],
                           'pages': pages, 'support': sup})

    def shape(self):
        sizes = [len(p) for p in self.pages.values()]
        return {'n_pages': len(sizes), 'bytes': sum(sizes), 'b_max': max(sizes), 'keys': len(self.kids),
                'json_bytes': self.json_bytes, 'json_b_max': self.json_max}

    def write(self, folder, requests, log=None, policy_files=()):
        """Files for the Java / Rust side: pages.bin (h32 + page per record), requests.bin (decision byte +
        raw request), trust.bin, bundle*.bin (plain, root_inline, and the Merkle key table variants)."""
        folder = Path(folder)
        folder.mkdir(parents=True, exist_ok=True)
        W.write_records(folder / 'pages.bin', [h + p for h, p in sorted(self.pages.items())])
        W.write_records(folder / 'requests.bin', [bytes([W.STATES.index(d)]) + rq for d, rq in requests])
        (folder / 'trust.bin').write_bytes(trust(log is not None))
        out = {}
        for tag, kw in (('', {}), ('_ri', {'ri': True}), ('_km', {'km': True}), ('_km_ri', {'km': True, 'ri': True})):
            b = self.bundle(log, **kw)
            (folder / f'bundle{tag}.bin').write_bytes(b)
            out['bundle' + tag] = len(b)
        for src in policy_files:
            raw = Path(src).read_bytes()
            (folder / ('policy_' + Path(src).name)).write_bytes(raw)
        return out


# ------------------------------------------------------------------ raw requests
def raw_xacml(req):
    return W.enc_request({C.key_id(k): list(b) for k, b in req.bags.items()})


def raw_flat(ctx):
    return W.enc_request({k: list(v) for k, v in ctx.d.items()})


def raw_cedar(e, cctx):
    """principal / action / resource, the leaf predicates of every `cl` key of the store (evaluated by
    the Cedar expression evaluator of U2), and the slice of the entity hierarchy above the three entities."""
    import u2_cedar_oracle as CO
    rq, store = cctx.req, cctx.store
    attrs = {v: [CO.ent_str(getattr(rq, v))] for v in W.VARS}
    for key in e.keys:
        spec = K.spec_of(key)
        if spec[0] == 'cl':
            attrs['cl:' + spec[1]] = list(K.derive(spec, cctx))
    parents, todo = {}, [getattr(rq, v) for v in W.VARS]
    while todo:
        u = todo.pop()
        s = CO.ent_str(u)
        if s not in parents:
            ps = sorted(store.parents.get(u, ()), key=CO.ent_str)
            parents[s] = [CO.ent_str(p) for p in ps]
            todo.extend(ps)
    return W.enc_request(attrs, {u: p for u, p in parents.items() if p})


def check_derive(e, req, raw, keys=None):
    """Number of keys whose bag recomputed from the raw request by u3_ref.derive differs from
    the bag the U1 / U2 engine uses (as multisets), and the number compared."""
    attrs, parents = W.dec_request(raw)
    bad = n = 0
    for i in (range(len(e.keys)) if keys is None else keys):
        en = W.key_entry(e.kid[i])
        if en[0] == W.K_UNSUP:
            continue
        n += 1
        if R.bag_key(R.derive(en, attrs, parents)) != R.bag_key(e.bag(req, i)):
            bad += 1
    return bad, n


# ------------------------------------------------------------------ U1 sets
OB_SETS = ('kmarket-hier', 'gpms') + tuple(C.FACPL5)
E4_SETS = ('kmarket-hier', 'conference3', 'continue-a', 'gpms', 'itrust3-10')


def calibrate_s1d(e, reqs):
    """The S1H bit: True when S1D needs fewer pages than S1 on the first half of the requests."""
    half = reqs[:max(1, len(reqs) // 2)]
    a = sum(S.prove(e, r, 'S1')[2].pages for r in half)
    b = sum(S.prove(e, r, 'S1D')[2].pages for r in half)
    return b < a


def u1_set(name, k, n, ob_mode=None, strategy='S1', rule_l=False):
    """(engine, store, [(request, raw, decision, U1 certificate, obligations)])"""
    from u3_obl import use_rule_l
    tree, path, xi = C.load_set(name)
    e = C.Engine(tree, xi, k, 'ii')
    reqs = C.requests(tree, xi, n)
    st = Store2.of_engine(e, f'{name}@k{k}', 'xacml-3.0', s1d=calibrate_s1d(e, reqs[:60]))
    st.policy_path = path
    rows = []
    for r in reqs:
        if rule_l and ob_mode:
            run = S.Run(e, r)
            d = S.decide(run, strategy)
            use_rule_l(run.cut)
            obs = S.settle_obligations(run, d, ob_mode, strategy)
        else:
            d, obs, run, _ = S.prove(e, r, strategy, ob_mode)
        cert = e.certificate(run.cut, r, d, run.read, ob_mode, obs)
        rows.append((r, raw_xacml(r), d, cert, obs or []))
    return e, st, rows


def v2_cert(st, e, cert, **kw):
    return st.cert(cert['decision'], [A.page_hash(p) for p in cert['pages']], sorted(cert['support']), cert.get('ob_mode'),
                   cert.get('obligations') or (), **kw)


# ------------------------------------------------------------------ U2 stores, rebuilt
def u2_rebuilt(want=None, k2=True, log=print):
    """Yields (name, kind, {k: engine}, [(id, raw bytes, request object, expected decision)], policy files).
    The construction follows 02_u2_data/export_u3_stores.py statement by statement (same random
    streams); nothing is written into 02_u2_data."""
    import u2_iam as I
    import u2_iam_oracle as O
    import u2_cedar as XC2
    import u2_cedar_oracle as CO
    import u2_bitemporal as B
    import u2_workloads as WL
    P, D = A.P, A.D
    docs, _ = I.load_corpus('snapshot')
    names = sorted(docs)
    rng = random.Random(K.SEED + 41)
    w4 = I.W4(I.load_registry(), K.SEED + 42)

    def iam_items(gdocs, reqs):
        out = []
        for n, r in enumerate(reqs):
            cls = O.decide(gdocs, r)
            ctx = I.ctx_of(r)
            out.append((n, raw_flat(ctx), K.DReq(ctx), P if cls == 'Allow' else D))
        return out

    def ks(build):
        return {k: build(k) for k in ((16, 2) if k2 else (16,))}

    pick = rng.sample(names, 3)
    gdocs = [docs[n] for n in pick]
    tree = I.identity_tree('id3', gdocs, 'doc')
    items = iam_items(gdocs, w4.requests(gdocs, 60))
    if want is None or 'iam_identity_3_policies' in want:
        yield 'iam_identity_3_policies', 'aws-iam', ks(lambda k: I.engine(tree, k=k)), items, [json.dumps(gdocs).encode()]
    bundle, tot = [], 0
    for n in rng.sample(names, len(names)):
        if tot >= 300:
            break
        kk = len(I.stmts(docs[n]))
        if 0 < kk and tot + kk <= 400:
            bundle.append(n)
            tot += kk
    gdocs = [docs[n] for n in bundle]
    tree2 = I.identity_tree('bundle', gdocs, 'trie')
    items = iam_items(gdocs, w4.requests(gdocs, 120))
    if want is None or 'iam_bundle' in want:
        yield 'iam_bundle', 'aws-iam', ks(lambda k: I.engine(tree2, k=k)), items, [json.dumps(gdocs).encode()]
    idents = [('role/' + n, [docs[n]]) for n in names]
    items = []
    for n in range(600):
        nm = rng.choice(names)
        r = w4.requests([docs[nm]], 1, principal='role/' + nm)[0]
        cls = O.decide([docs[nm]], r)
        ctx = I.ctx_of(r)
        items.append((n, raw_flat(ctx), K.DReq(ctx), P if cls == 'Allow' else D))
    if want is None or 'iam_corpus_1729_identities' in want:
        tree3 = I.store_tree('corpus', idents, 'trie')
        yield ('iam_corpus_1729_identities', 'aws-iam', ks(lambda k: I.engine(tree3, k=k)), items,
               [json.dumps([docs[n] for n in names]).encode()])
    for cname in ('photoapp', 'tax_preparer', 'streaming_service'):
        if want is not None and 'cedar_' + cname not in want:
            continue
        case = XC2.Case(cname)
        ctree = XC2.policy_tree(cname, case.policies)
        engs = ks(lambda k: XC2.engine(ctree, k))
        items = []
        for n, r in enumerate([q for _, _, q in case.samples] + case.grid(150)):
            dec = CO.authorize(case.policies, r, case.store)[0]
            cctx = XC2.CedarCtx(case.store, r)
            items.append((n, raw_cedar(engs[16], cctx), K.DReq(cctx), P if dec == 'Allow' else D))
        yield 'cedar_' + cname, 'cedar', engs, items, [case.source.encode('utf-8')]
    if want is None or 'uci_asof_first_150000_events' in want:
        t0 = time.time()
        events, _ = B.load_uci()
        sub = events[:150000]
        store = B.IntervalStore('uci-150k', 'resource', 'subject')
        B.replay_uci(sub, 86400, store)
        logp = B.PairLog(sub)
        tfin = sub[-1][0]
        items = []
        pairs = sorted(logp.by_pair)
        for n in range(600):
            e0 = sub[rng.randrange(len(sub))]
            pair = (e0[3], e0[4]) if n % 4 else (rng.choice(pairs)[0], rng.choice(pairs)[1])
            v = e0[1] + rng.randrange(-86400, 7 * 86400)
            want_d = P if logp.state(pair, v, tfin) else D
            ctx = store.ctx(pair[0], v, pair[1])
            items.append((n, raw_flat(ctx), K.DReq(ctx), want_d))
        engs = {16: store.eng}
        if k2:
            le = store.eng
            engs[2] = K.Engine2(store.tree, le.xi, 2, 'ii', True, b'u2-live', 64, True, le.free_bases)
        log('uci rebuilt in %.1f s' % (time.time() - t0))
        yield 'uci_asof_first_150000_events', 'bitemporal-acl', engs, items, []
    if want is None or 'xacml_itrust3_40' in want:
        path = C.DATA / 'xacml_policies_xpa' / 'itrust3-40.xml'
        tree4 = C.compile_files([path], name='itrust3-40')
        xi = frozenset(k for k in tree4.keys if not k.selector and k.attr_id.endswith(('subject-id', 'action-id')))
        sem = K.CE.Semantics(tree4)
        items = []
        for n, r in enumerate(C.requests(tree4, xi, 150) + WL.W3(tree4, xi).requests(150)):
            items.append((n, raw_xacml(r), r, C.decide(tree4, sem, r)))
        yield 'xacml_itrust3_40', 'xacml-3.0', ks(lambda k: C.Engine(tree4, xi, k, 'ii')), items, [path.read_bytes()]


def packaged(name):
    """(index row, [request rows]) of one store of the U2 package (read-only)."""
    idx = U.load(U.U2 / 'results' / 'u2_benchmark_stores_for_u3.json')['stores'][name]
    rows = []
    with gzip.open(U.U2 / 'results' / idx['requests_file'], 'rt', encoding='utf-8') as g:
        for line in g:
            rows.append(json.loads(line))
    return idx, rows


# ------------------------------------------------------------------ golden vectors
def golden_certificates():
    """The 18 honest certificates of u1_golden_vectors.json with their forged variants, rebuilt at
    the U1 level exactly as export_golden_vectors.py derives them.
    Yields (entry, store, manifest JSON, view, U1 certificate, [(change, U1 certificate, recorded verdict)])."""
    g = U.load(U.U1 / 'results' / 'u1_golden_vectors.json')
    for en in g['certificates']:
        cj = en['certificate']
        cert = {'decision': cj['decision'], 'pages': [p.encode('utf-8') for p in cj['pages']],
                'support': {k: v.encode('utf-8') for k, v in cj['support'].items()}, 'ob_mode': cj['ob_mode'],
                'obligations': [(o[0], o[1], tuple(tuple(p) for p in o[2])) for o in cj['obligations']]}
        man = en['manifest']
        view = {k: tuple(A.dec(v) for v in b) for k, b in en['request_view'].items()}
        d, obs, mode = cert['decision'], cert['obligations'], en['mode']
        forged = {'decision flipped': dict(cert, decision=A.SWAP[d] if d in (A.P, A.D) else A.P),
                  'spurious obligation added': dict(cert, obligations=list(obs) + [('O', 'zz-forged', ())]),
                  'obligations stripped': dict(cert, obligations=[]),
                  'decision-only against a pinned manifest': dict(cert, ob_mode=None, obligations=[]),
                  'other witness semantics claimed': dict(cert, ob_mode='all' if mode != 'all' else 'first'),
                  'deepest page withheld': dict(cert, pages=cert['pages'][:-1]),
                  'last page tampered': None}
        out = []
        for f in en['forged']:
            out.append((f['change'], forged[f['change']], f['accepted']))
        yield en, man, view, cert, out


def raw_of_view(view_json):
    return W.enc_request({kid: [A.dec(v) for v in bag] for kid, bag in view_json.items()})
