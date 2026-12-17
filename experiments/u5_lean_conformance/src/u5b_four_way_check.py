import sys; sys.dont_write_bytecode = True
r"""U5b.3: direct four-way check  Lean 4 == Python == Java == Rust  under WIRE v2.1.

One list of certificates is given to four executables, and their verdict lines are compared
line by line (accept / reason code, decision, digest of the obligation list):

  Lean     lean/.lake/build/bin/u5_golden_check.exe fourway   (functions of the theorems:
           Index.V, Index.obligations, Page.faCheck), on the certificate at the level of U1
           (canonical JSON pages);
  Python   v21_verifiers/u3_ref_v21.py                        on the wire v2 bytes;
  Java     v21_verifiers/StandaloneVerifier.java, javac --release 21      "
  Rust     v21_verifiers/verifier.rs, rustc -O --edition 2021 (std only)  "

The two forms of a certificate are produced here from one U1-level object: the wire bytes by
the transcoder of U3 (u3_wire, u3_stores; read-only), the JSON form as U1 wrote it.  The
Lean executable therefore checks the trusted core (links, value set, obligations, the v2.1
page rule); signatures, transparency evidence and the binary decoders are outside it and are
compared among Python, Java and Rust only (U3, 46,917 checks).

Certificates
  golden      the 18 certificates of u1_golden_vectors.json and their 125 recorded forgeries;
  fixed       the fixed cases of U1 under first / fc / all, with seeded mutants of 13 families
              (decision, ob_add, ob_strip, ob_drop, ob_alter, decision_only, other_mode,
              drop_page, tamper_page, dup_page, foreign_page, support_drop, bag_forged), and
              rule L certificates under a manifest with and without the flag;
  sets        K-Market and GPMS (real policy sets of U1), fan-out 16;
  fa_exploit  first-applicable[R1 D+ob, R2 P, R3 D+ob, R4 P, R5 D+ob], the page with and
              without the `ordered` flag: the same stream also goes to the v2.0 verifiers of
              U3 (as shipped and rebuilt from the unchanged sources);
  pair        stores with two-key atoms (any-of-any): certificates, and for the Lean side the
              (B1) Pair vectors V(C), E(C), bag_free.

Outputs  results/u5b_four_way.json, results/u5b_pair_vectors.json; work/u5b/ (stream, cases)
Run      python -I -B -X utf8 src/u5b_four_way_check.py
"""
import collections
import json
import random
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))      # python -I hides the script folder

import u5b_common as B
import u5b_make_v21 as MK
import u1_cases as KC
from u3_obl import use_rule_l

C, S, A, W, ST, XM, R20, R21 = B.C, B.S, B.A, B.W, B.ST, B.XM, B.R20, B.R21
P, D = B.P, B.D
SEED = 20261213
MODES = ('first', 'fc', 'all')
STATES6 = list(W.STATES[:6])
FAMILIES = ('decision', 'ob_add', 'ob_strip', 'ob_drop', 'ob_alter', 'decision_only', 'other_mode', 'drop_page',
            'tamper_page', 'dup_page', 'foreign_page', 'support_drop', 'bag_forged')
XMLW = B.WORK / 'xml'
DOM4 = ['a', 'b', 'c', 'z']


def say(*a):
    print(*a, flush=True)


# ------------------------------------------------------------------ the two forms of a certificate
def obs_tuples(obs):
    return [(o[0], o[1], tuple(tuple(p) for p in o[2])) for o in obs or ()]


def u1_json(cert):
    """A U1 certificate as the golden file stores it (the form the Lean executable reads)."""
    return {'decision': cert['decision'], 'pages': [p.decode('utf-8') for p in cert['pages']],
            'support': {k: v.decode('utf-8') for k, v in cert['support'].items()}, 'ob_mode': cert.get('ob_mode'),
            'obligations': [[o[0], o[1], [list(p) for p in o[2]]] for o in cert.get('obligations') or ()]}


def v2_bytes(st, cert, bags=None):
    """The same certificate in wire v2.  A page that is not a page of the store (a tampered
    one) is encoded as it stands, with the child hashes of the store."""
    pages = []
    for p in cert['pages']:
        pid = A.page_hash(p)
        pages.append(st.pages[st.hmap[pid]] if pid in st.hmap else W.enc_page(json.loads(p), st.hmap))
    sup = [(st.kidx[kid], None, None if not bags or kid not in bags else list(bags[kid])) for kid in sorted(cert['support'])]
    return W.enc_cert({'decision': cert['decision'], 'ob_mode': cert.get('ob_mode'), 'obligations': obs_tuples(cert.get('obligations')),
                       'pages': pages, 'support': sup})


def view_json(e, req):
    return {e.kid[i]: [A.enc(v) for v in e.bag(req, i)] for i in range(len(e.keys))}


class Suite:
    """The frame stream of the wire verifiers and the case list of the Lean executable."""

    def __init__(self):
        self.frames = [W.frame('T', ST.trust(False))]
        self.meta = []                  # one entry per verdict line of the stream
        self.cases = []                 # the certificates, in stream order (Lean reads these)

    def store(self, st, manifest, mode, obl=False):
        self.frames.append(W.frame('B', st.bundle(None, ob_mode=mode, obl=obl)))
        self.meta.append({'kind': 'bundle', 'store': st.name})
        return {'st': st, 'manifest': manifest, 'rule_l': obl}

    def cert(self, h, group, family, cert, raw, view, bags=None, expect=None, tag=None):
        self.frames.append(W.frame('C', v2_bytes(h['st'], cert, bags), raw))
        self.meta.append({'kind': 'cert', 'case': len(self.cases), 'group': group, 'family': family, 'store': h['st'].name,
                          'expect': expect, 'tag': tag})
        self.cases.append({'id': len(self.cases), 'group': group, 'family': family, 'manifest': h['manifest'], 'view': view,
                           'certificate': u1_json(cert), 'rule_l': h['rule_l']})


def mutate(rng, fam, e, st, req, cert):
    """(U1 certificate, claimed bags) or None when the family does not apply."""
    c = dict(cert, pages=list(cert['pages']), support=dict(cert['support']), obligations=[list(o) for o in cert['obligations']])
    obs, mode, bags = c['obligations'], c['ob_mode'], None
    if fam == 'decision':
        c['decision'] = rng.choice([x for x in STATES6 if x != c['decision']])
    elif fam == 'ob_add':
        if mode is None:
            return None
        obs.append(['O', 'zz-forged', ()])
    elif fam == 'ob_strip':
        if not obs:
            return None
        c['obligations'] = []
    elif fam == 'ob_drop':
        if not obs:
            return None
        obs.pop(rng.randrange(len(obs)))
    elif fam == 'ob_alter':
        if not obs:
            return None
        obs[rng.randrange(len(obs))][1] += 'x'
    elif fam == 'decision_only':
        if mode is None:
            return None
        c['ob_mode'], c['obligations'] = None, []
    elif fam == 'other_mode':
        if mode is None:
            return None
        c['ob_mode'] = rng.choice([m for m in MODES if m != mode])
    elif fam == 'drop_page':
        if not c['pages']:
            return None
        c['pages'].pop(rng.randrange(len(c['pages'])))
    elif fam == 'tamper_page':
        if not c['pages']:
            return None
        i = rng.randrange(len(c['pages']))
        c['pages'][i] = tamper(c['pages'][i])
    elif fam == 'dup_page':
        if not c['pages']:
            return None
        c['pages'].append(rng.choice(c['pages']))
    elif fam == 'foreign_page':
        spare = [e.raw[p] for p in sorted(e.raw) if e.raw[p] not in c['pages']]
        if not spare:
            return None
        c['pages'].append(rng.choice(spare))
    elif fam == 'support_drop':
        if not c['support']:
            return None
        del c['support'][rng.choice(sorted(c['support']))]
    elif fam == 'bag_forged':
        if not c['support']:
            return None
        kid = rng.choice(sorted(c['support']))
        forged = tuple(e.bag(req, st.kidx[kid])) + ('zz-forged',)
        c['support'][kid] = A.support_page(kid, forged)
        bags = {kid: forged}
    return c, bags


def tamper(page):
    """One salt digit of a page changed: another hash, the same content."""
    i = page.index(b'"salt":"') + 8
    return page[:i] + (b'1' if page[i:i + 1] == b'0' else b'0') + page[i + 1:]


def honest_line(cert):
    return R20.line(W.OK, cert['decision'], obs_tuples(cert['obligations']) if cert['ob_mode'] else [])


def add_honest_and_mutants(suite, h, group, rng, e, st, req, cert, n_mut):
    raw, view = ST.raw_xacml(req), view_json(e, req)
    suite.cert(h, group, 'honest', cert, raw, view, expect=honest_line(cert))
    fams = list(FAMILIES)
    rng.shuffle(fams)
    done = 0
    for fam in fams:
        if done == n_mut:
            break
        m = mutate(rng, fam, e, st, req, cert)
        if m is not None:
            suite.cert(h, group, fam, m[0], raw, view, bags=m[1])
            done += 1


# ------------------------------------------------------------------ certificates
def part_golden(suite):
    """The 18 certificates of the golden file and their recorded forgeries."""
    for en, man, view, cert, forged in ST.golden_certificates():
        tree, _ = C.compile_xml(en['policy_xml'], 'golden_cert_' + en['case'], XMLW)
        e = C.Engine(tree, (), 2, 'ii')
        mode = en['mode']
        assert e.manifest(mode) == man, en['case']
        st = ST.Store2.of_engine(e, 'golden:' + en['case'] + '/' + mode, 'xacml-3.0')
        h = suite.store(st, man, mode)
        raw = ST.raw_of_view(en['request_view'])
        suite.cert(h, 'golden', 'honest', cert, raw, en['request_view'], expect=honest_line(cert))
        for change, fc, _rec in forged:
            if fc is None:                                   # 'last page tampered'
                fc = dict(cert, pages=cert['pages'][:-1] + [tamper(cert['pages'][-1])])
            suite.cert(h, 'golden', 'golden: ' + change, fc, raw, en['request_view'])


def part_fixed(suite, rng):
    """The fixed cases of U1 under the three semantics, with mutants; rule L on every third case."""
    for ci, (nm, (xml, reqs)) in enumerate(sorted(KC.cases().items())):
        tree, _ = C.compile_xml(xml, 'fixed_' + nm, XMLW)
        e = C.Engine(tree, (), 2, 'ii')
        for mode in MODES:
            st = ST.Store2.of_engine(e, f'fixed:{nm}/{mode}', 'xacml-3.0')
            h = suite.store(st, e.manifest(mode), mode)
            for r in reqs:
                d, obs, run, _ = S.prove(e, r, 'S1', mode)
                cert = e.certificate(run.cut, r, d, run.read, mode, obs)
                add_honest_and_mutants(suite, h, 'fixed', rng, e, st, r, cert, 2)
        if ci % 3 == 0:
            mode = MODES[(ci // 3) % 3]
            stl = ST.Store2.of_engine(e, f'fixed:{nm}/{mode}+L', 'xacml-3.0')
            hl = suite.store(stl, e.manifest(mode), mode, obl=True)
            hn = suite.store(ST.Store2.of_engine(e, f'fixed:{nm}/{mode}+L, manifest without the flag', 'xacml-3.0'),
                             e.manifest(mode), mode)
            for r in reqs:
                run = S.Run(e, r)
                d = S.decide(run, 'S1')
                use_rule_l(run.cut)
                obs = S.settle_obligations(run, d, mode, 'S1')
                cert = e.certificate(run.cut, r, d, run.read, mode, obs)
                suite.cert(hl, 'rule_L', 'honest', cert, ST.raw_xacml(r), view_json(e, r), expect=honest_line(cert))
                suite.cert(hn, 'rule_L', 'rule L certificate under a manifest without the flag', cert, ST.raw_xacml(r),
                           view_json(e, r))


def part_sets(suite, rng):
    """Real policy sets of U1 at fan-out 16."""
    for name, mode, n in (('kmarket-hier', 'first', 20), ('kmarket-hier', 'all', 20), ('gpms', 'all', 20), ('gpms', 'fc', 20)):
        e, st, rows = ST.u1_set(name, 16, n, mode)
        st.name = f'{name}@k16/{mode}'
        h = suite.store(st, e.manifest(mode), mode)
        for r, _raw, _d, cert, _obs in rows:
            add_honest_and_mutants(suite, h, 'sets', rng, e, st, r, cert, 2)


def ids(obs):
    return [o[1] for o in obs]


def part_fa_exploit(suite):
    """The five-rule first-applicable store of probe A, with and without the ordered flag."""
    def rob(rid, eff):
        return XM.rule(rid, eff, obs=[XM.ob('O', 'ob-' + rid, eff, ('src', rid))])

    xml = XM.doc(XM.policy('p', 'FA', [rob('R1', 'D'), XM.rule('R2', 'P'), rob('R3', 'D'), XM.rule('R4', 'P'), rob('R5', 'D')]))
    tree, _ = C.compile_xml(xml, 'u5b_fa5', XMLW)
    sem = C.CE.Semantics(tree)
    req = C.Request({})
    raw_req = ST.raw_xacml(req)
    rec = {'policy': 'first-applicable[R1: Deny + obligation, R2: Permit, R3: Deny + obligation, R4: Permit, '
                     'R5: Deny + obligation], fan-out 2; the cut seals the split page of R4, R5', 'stores': {}}
    ri_frames, ri_meta = [W.frame('T', ST.trust(False))], []
    for flagged in (True, False):
        e = C.Engine(tree, (), 2, 'ii')
        raw, root_hdr, root_pid = dict(e.raw), dict(e.root_hdr), e.root.child
        if not flagged:
            data = raw.pop(root_pid)
            assert data.count(b'"ord":1,') == 1
            data = data.replace(b'"ord":1,', b'', 1)
            root_pid = A.page_hash(data)
            raw[root_pid] = data
            root_hdr['h'] = root_pid
        atoms, pages = {}, {}
        for pid, data in raw.items():
            pages[pid] = A.parse_page(data, atoms)
        assert pages[root_pid].alg == 'FA' and pages[root_pid].ordered == flagged
        root = A.Slot(root_hdr)
        last = pages[root_pid].slots[-1]
        hidden = {last.child} | {s.child for s in pages[last.child].slots}
        opened = set(pages) - hidden
        tree.nodes[tree.root].ordered = flagged
        vals, tv = C.node_values(tree, sem, req, True)
        label = 'ordered flag set (as compiled)' if flagged else 'ordered flag removed'
        srec = rec['stores'][label] = {'page_is_ordered': flagged, 'modes': {}}
        for mode in MODES:
            ref_as_page = ids(C.ref_obligations(tree, vals, tv, req, mode))
            cut20 = A.Cut(pages, root)
            cut20.opened = set(opened)
            cut21 = R21.Cut21(pages, root)
            cut21.opened = set(opened)
            assert cut20.values() == {D}
            o20, hint20 = cut20.obligations(D, mode)
            o21, hint21 = cut21.obligations(D, mode)
            assert hint20 is None and hint21 is None
            srec['modes'][mode] = {'V': sorted(cut20.values()), 'walk_v20_returns': ids(o20), 'walk_v21_returns': ids(o21),
                                   'W_as_v20_reads_the_page': ref_as_page}
            lists = {'the list of the v2.0 walk': o20}
            if ids(o21) != ids(o20):
                lists['the list of the v2.1 walk'] = o21
            for obl in (False, True):
                st = ST.Store2(f'fa5/{label}/{mode}' + ('+L' if obl else ''), 'xacml-3.0', 2, 'ii', raw, root_hdr, e.kid, e.xi_idx)
                man = {'root': root_hdr, 'keys': e.kid, 'xi': [], 'ob_mode': mode}
                h = suite.store(st, man, mode, obl=obl)
                for what, obs in lists.items():
                    cert = {'decision': D, 'pages': [raw[p] for p in sorted(opened)], 'support': {}, 'ob_mode': mode,
                            'obligations': [list(o) for o in obs]}
                    suite.cert(h, 'fa_exploit', what, cert, raw_req, {},
                               tag={'flagged': flagged, 'mode': mode, 'rule_l': obl, 'claims': ids(obs)})
                if not obl:                                  # the root page inlined in the manifest (3 languages)
                    cert = {'decision': D, 'pages': [raw[p] for p in sorted(opened)], 'support': {}, 'ob_mode': mode,
                            'obligations': [list(o) for o in o20]}
                    ri_frames.append(W.frame('B', st.bundle(None, ob_mode=mode, ri=True)))
                    ri_meta.append({'kind': 'bundle', 'flagged': flagged, 'mode': mode})
                    cb = st.cert(D, [p for p in sorted(opened)], [], mode, obs_tuples([list(o) for o in o20]), ri=True)
                    ri_frames.append(W.frame('C', cb, raw_req))
                    ri_meta.append({'kind': 'cert', 'flagged': flagged, 'mode': mode})
    tree.nodes[tree.root].ordered = True
    return rec, b''.join(ri_frames), ri_meta


def aoa(fn, ka, kb, ma=False, mb=False):
    return XM.apply('any-of-any', f'<Function FunctionId="{XM.fn_urn(fn)}"/>', XM.des(ka, ma), XM.des(kb, mb))


def part_pair(suite, rng):
    """Stores with two-key atoms: the (B1) Pair vectors for Lean and certificates for all four."""
    k1, k2, k3, k4 = (XM.key('s', n) for n in ('k1', 'k2', 'k3', 'k4'))
    eq = 'string-equal'
    pols = {
        'pair alone, first-applicable': XM.policy('p', 'FA', [XM.rule('R1', 'P', cond=aoa(eq, k1, k2)), XM.rule('R2', 'D')]),
        'pair alone, deny-overrides, a third key matched': XM.policy('p', 'DO', [
            XM.rule('R1', 'D', cond=aoa(eq, k1, k2)), XM.rule('R2', 'P', tgt=XM.target([[XM.match(k3, 'a')]]))]),
        'pair with MustBePresent on both designators': XM.policy('p', 'FA', [
            XM.rule('R1', 'P', cond=aoa(eq, k1, k2, True, True)), XM.rule('R2', 'D')]),
        'pair with MustBePresent on one designator': XM.policy('p', 'PO', [
            XM.rule('R1', 'P', cond=aoa(eq, k1, k2, True, False)), XM.rule('R2', 'D')]),
        'two disjoint pairs': XM.policy('p', 'DO', [
            XM.rule('R1', 'D', cond=aoa(eq, k1, k2)), XM.rule('R2', 'D', cond=aoa(eq, k3, k4)), XM.rule('R3', 'P')]),
        'pair under a negation, permit-unless-deny': XM.policy('p', 'PUD', [
            XM.rule('R1', 'D', cond=XM.c_not(aoa(eq, k1, k2)))]),
        'NOT (B1): a key of the pair is matched again': XM.policy('p', 'FA', [
            XM.rule('R1', 'P', cond=aoa(eq, k1, k2)), XM.rule('R2', 'D', tgt=XM.target([[XM.match(k1, 'a')]])), XM.rule('R3', 'P')]),
        'NOT (B1): the two designators read the same key': XM.policy('p', 'FA', [
            XM.rule('R1', 'P', cond=aoa(eq, k1, k1)), XM.rule('R2', 'D')]),
        'NOT (B1): two pairs share a key': XM.policy('p', 'DO', [
            XM.rule('R1', 'D', cond=aoa(eq, k1, k2)), XM.rule('R2', 'D', cond=aoa(eq, k2, k3)), XM.rule('R3', 'P')]),
    }
    stores, stats = [], collections.Counter()
    for si, (name, pol) in enumerate(pols.items()):
        tree, _ = C.compile_xml(XM.doc(pol), f'u5b_pair_{si}', XMLW)
        sem = C.CE.Semantics(tree)
        fan = (2, 4)[si % 2]
        e = C.Engine(tree, (), fan, 'ii')
        assert any(a.kind == 'any_of_any' for a in e.atoms.values()), name
        dom = {key: DOM4 for key in list(tree.keys) + list(tree.ob_keys)}
        store = {'name': name, 'fan_out': fan, 'mode': 'ii', 'manifest': e.manifest(),
                 'pages': {pid: e.raw[pid].decode('utf-8') for pid in sorted(e.pages)}, 'cuts': []}
        st = ST.Store2.of_engine(e, 'pair:' + name, 'xacml-3.0')
        h = suite.store(st, e.manifest(), None)
        reqs = [C.Request({})] + XM.random_requests(rng, list(tree.keys), 5, values=('a', 'b', 'c', 'z'))
        for r in reqs:
            std = C.decide(tree, sem, r)
            cuts = [(set(e.pages), [])]
            for _ in range(5):
                cuts.append((set(e.pages) if rng.random() < 0.6 else random_opened(e, rng, 0.7),
                             [i for i in e.free if rng.random() < 0.4]))
            for opened, read in cuts:
                cut = S.make_cut(e, r, opened, read)
                status, exact, occ = S.exact_set(e, r, opened, read, dom)
                bf = S.bag_free(e, occ, dom)
                has_pair = any(o[0] == 'atom' and o[2].kind == 'any_of_any' for v in occ.values() for o in v)
                store['cuts'].append({
                    'request': {C.key_id(k): [A.enc(v) for v in b] for k, b in sorted(r.bags.items(), key=lambda kv: C.key_id(kv[0]))},
                    'opened': sorted(opened), 'read_keys': [e.kid[i] for i in read], 'V': sorted(cut.values()),
                    'E': sorted(exact), 'E_status': status, 'standard_value': std,
                    'key_read_once': S.key_read_once(occ), 'bag_free': bf, 'pair_occurrence_unread': has_pair})
                stats['cuts'] += 1
                stats['cuts with an unread two-key atom'] += has_pair
                stats['bag-free cuts with an unread two-key atom'] += has_pair and bf
                stats['bag-free cuts with an unread two-key atom and E = V'] += has_pair and bf and sorted(exact) == sorted(cut.values())
                stats['cuts with an unread two-key atom, not bag-free'] += has_pair and not bf
                stats['cuts with an unread two-key atom, not bag-free, E != V'] += has_pair and not bf and sorted(exact) != sorted(cut.values())
                stats['bag-free cuts, E != V'] += bf and sorted(exact) != sorted(cut.values())
                kro = S.key_read_once(occ)
                half = any(o[0] == 'atom' and o[2].kind == 'any_of_any' and any(x not in occ for x in o[2].keys)
                           for v in occ.values() for o in v)
                stats['key-read-once cuts'] += kro
                stats['key-read-once cuts that are not bag-free'] += kro and not bf
                stats['key-read-once, not bag-free: a two-key atom has one key read'] += kro and not bf and half
                stats['key-read-once, not bag-free, E != V'] += kro and not bf and sorted(exact) != sorted(cut.values())
                stats['key-read-once without a half-read pair, not bag-free'] += kro and not half and not bf
            # certificates: the one a prover finds, and every claim on the cut "all pages, no key read"
            d, _obs, run, _ = S.prove(e, r, 'S1', None)
            cert = e.certificate(run.cut, r, d, run.read, None, None)
            suite.cert(h, 'pair', 'honest', cert, ST.raw_xacml(r), view_json(e, r), expect=honest_line(cert))
            blind = S.make_cut(e, r, set(e.pages), [])
            vset = blind.values()
            for claim in (P, D, A.NA):
                cert = e.certificate(blind, r, claim, [], None, None)
                suite.cert(h, 'pair', 'claim on the cut that reads no key', cert, ST.raw_xacml(r), view_json(e, r),
                           expect=honest_line(cert) if vset == {claim} else str(W.R_VALUE))
        stores.append(store)
    return stores, dict(stats)


def random_opened(e, rng, p):
    opened, todo = set(), [e.root]
    while todo:
        s = todo.pop()
        if rng.random() < p:
            opened.add(s.child)
            todo += e.pages[s.child].slots
    return opened


# ------------------------------------------------------------------ main
def main():
    t0 = time.time()
    bad = MK.stale()
    if bad:
        raise SystemExit('v21_verifiers/ is not what src/u5b_make_v21.py generates: ' + ', '.join(bad))
    assert B.LEAN_EXE.exists(), 'build the Lean executable first (lake build)'
    say('building the verifiers')
    runners, prov = B.build_all(say)
    rng = random.Random(SEED)
    suite = Suite()
    say('certificates: golden'); part_golden(suite)
    say('certificates: fixed cases, mutants, rule L'); part_fixed(suite, rng)
    say('certificates: real sets'); part_sets(suite, rng)
    say('certificates: first-applicable exploit'); fa_rec, ri_stream, ri_meta = part_fa_exploit(suite)
    say('certificates: two-key atoms'); pair_stores, pair_stats = part_pair(suite, rng)

    stream = b''.join(suite.frames)
    sp, cp, lo = B.WORK / 'fourway.frames', B.WORK / 'u5b_fourway_cases.json', B.WORK / 'u5b_fourway_lean_out.json'
    sp.write_bytes(stream)
    (B.WORK / 'fa_exploit_root_inline.frames').write_bytes(ri_stream)
    cp.write_text(json.dumps({'cases': suite.cases, 'pair_stores': pair_stores}, ensure_ascii=False), encoding='utf-8', newline='\n')
    B.dump(B.RESULTS / 'u5b_pair_vectors.json', {'domain': DOM4, 'stats': pair_stats, 'stores': pair_stores})
    n_cert = len(suite.cases)
    say(f'{len(suite.meta)} verdict lines ({n_cert} certificates, {len(suite.meta) - n_cert} bundles), stream {len(stream)} bytes')

    lines, secs = {}, {}
    for name, R in (('python_v21', R21), ('python_v20', R20)):
        t = time.time()
        lines[name] = B.ref_lines(stream, R)
        secs[name] = round(time.time() - t, 2)
    for name, runner in runners.items():
        t = time.time()
        lines[name] = B.run_stream(runner, sp)
        secs[name] = round(time.time() - t, 2)
    t = time.time()
    code, lean_stdout, lean = B.run_lean(cp, lo)
    secs['lean'] = round(time.time() - t, 2)
    say(lean_stdout.strip())
    cert_idx = [i for i, m in enumerate(suite.meta) if m['kind'] == 'cert']
    bundle_idx = [i for i, m in enumerate(suite.meta) if m['kind'] == 'bundle']

    def cert_lines(name):
        assert len(lines[name]) == len(suite.meta), (name, len(lines[name]))
        return [lines[name][i] for i in cert_idx]

    V21 = {'lean_v21': lean['lines_v21'], 'python_v21': cert_lines('python_v21'), 'java_v21': cert_lines('java_v21'),
           'rust_v21': cert_lines('rust_v21')}
    V20 = {'lean_v20': lean['lines_v20'], 'python_v20': cert_lines('python_v20')}
    V20.update({n: cert_lines(n) for n in runners if 'v20' in n})
    assert all(len(v) == n_cert for v in list(V21.values()) + list(V20.values()))
    cmeta = [suite.meta[i] for i in cert_idx]

    def disagreements(table):
        names = list(table)
        return [{'case': i, 'group': cmeta[i]['group'], 'family': cmeta[i]['family'], 'store': cmeta[i]['store'],
                 **{n: table[n][i] for n in names}}
                for i in range(n_cert) if len({table[n][i] for n in names}) != 1]

    dis21, dis20 = disagreements(V21), disagreements(V20)
    bundles_ok = all(lines[n][i] == '0' for n in lines for i in bundle_idx)
    ref21 = V21['python_v21']
    exploit = [i for i in range(n_cert) if cmeta[i]['group'] == 'fa_exploit' and not cmeta[i]['tag']['flagged']]
    changed = [i for i in range(n_cert) if V20['python_v20'][i] != ref21[i]]
    expect_bad = [i for i in range(n_cert) if cmeta[i]['expect'] is not None and ref21[i] != cmeta[i]['expect']]

    groups = collections.OrderedDict()
    for i, m in enumerate(cmeta):
        g = groups.setdefault(m['group'], collections.OrderedDict())
        f = g.setdefault(m['family'], {'certificates': 0, 'accepted': 0, 'rejected': 0, 'reason_codes': collections.Counter()})
        f['certificates'] += 1
        if ref21[i].startswith('0 '):
            f['accepted'] += 1
        else:
            f['rejected'] += 1
            f['reason_codes'][ref21[i]] += 1
    for g in groups.values():
        for f in g.values():
            f['reason_codes'] = dict(sorted(f['reason_codes'].items(), key=lambda kv: int(kv[0])))
    honest = [i for i, m in enumerate(cmeta) if m['family'] == 'honest']
    mutants = [i for i, m in enumerate(cmeta) if m['group'] in ('golden', 'fixed', 'sets') and m['family'] != 'honest']

    # the exploit table: what every implementation says about the certificate with the list of the v2.0 walk
    ex_rows = []
    for i in range(n_cert):
        m = cmeta[i]
        if m['group'] != 'fa_exploit':
            continue
        row = dict(m['tag'], claim=m['family'])
        row.update({n: V20[n][i] for n in V20})
        row.update({n: V21[n][i] for n in V21})
        ex_rows.append(row)
    key = [r for r in ex_rows if not r['flagged'] and r['mode'] == 'all' and r['claim'] == 'the list of the v2.0 walk']
    v20_fooled = all(r[n].startswith('0 D ') for r in key for n in V20)
    v21_rejects = all(r[n] == str(W.R_PAGE_PARSE) for r in ex_rows if not r['flagged'] for n in V21)
    flagged_same = all(len({r[n] for n in list(V20) + list(V21)}) == 1 and r['python_v21'].startswith('0 D ')
                       for r in ex_rows if r['flagged'])
    ri = {}
    for name, R in (('python_v21', R21), ('python_v20', R20)):
        ri[name] = B.ref_lines(ri_stream, R)
    for name, runner in runners.items():
        ri[name] = B.run_stream(runner, B.WORK / 'fa_exploit_root_inline.frames')
    ri_rows = [dict(m, **{n: ri[n][i] for n in ri}) for i, m in enumerate(ri_meta)]
    ri_ok = all((r[n] == ('0' if r['kind'] == 'bundle' else r['python_v20'])) if 'v20' in n or r['flagged'] else
                (r[n] == (str(W.R_MANIFEST) if r['kind'] == 'bundle' else str(W.R_NO_EPOCH)))
                for r in ri_rows for n in ri)
    ri_v20_fooled = all(r[n].startswith('0 D ') for r in ri_rows if r['kind'] == 'cert' and not r['flagged'] and r['mode'] == 'all'
                        for n in ri if 'v20' in n)

    pair_ok = code == 0 and lean['pair']['mismatches'] == 0 and lean['pair_headers']['mismatches'] == 0
    kro_ok = (lean['pair_key_read_once_not_bag_free'] == pair_stats['key-read-once cuts that are not bag-free']
              and lean['pair_key_read_once_not_bag_free_inexact'] == pair_stats['key-read-once, not bag-free, E != V']
              and pair_stats['key-read-once cuts that are not bag-free']
              == pair_stats['key-read-once, not bag-free: a two-key atom has one key read']
              and pair_stats['key-read-once without a half-read pair, not bag-free'] == 0
              and pair_stats['key-read-once, not bag-free, E != V'] > 0)
    checks = {
        'v21_verifiers/ is generated from the U3 sources': not bad,
        'every bundle is accepted by every wire verifier': bundles_ok,
        'four-way agreement under WIRE v2.1 (Lean, Python, Java, Rust), line by line': not dis21,
        'agreement under WIRE v2.0 (Lean prediction, Python, Java, Rust; U3 binaries as shipped and rebuilt)': not dis20,
        'every honest certificate is accepted with the expected line': not expect_bad and all(ref21[i].startswith('0 ') for i in honest),
        'no regression: v2.0 and v2.1 differ on the unflagged first-applicable store only': set(changed) <= set(exploit) and bool(changed),
        'exploit: every v2.0 verifier accepts the list of the v2.0 walk on the unflagged store under `all`': v20_fooled and bool(key),
        'exploit: every v2.1 verifier rejects every certificate of the unflagged store (R_PAGE_PARSE)': v21_rejects,
        'exploit: with the flag, v2.0 and v2.1 accept the same line': flagged_same,
        'exploit, root page inlined: v2.1 rejects the manifest (R_MANIFEST), v2.0 accepts': ri_ok and ri_v20_fooled,
        '(B1) Pair vectors: Lean = Python on V, E, bag_free; every bag-free cut has E = V': pair_ok and pair_stats['bag-free cuts, E != V'] == 0
        and pair_stats['bag-free cuts with an unread two-key atom'] == pair_stats['bag-free cuts with an unread two-key atom and E = V']
        and pair_stats['bag-free cuts with an unread two-key atom'] > 0,
        'key-read-once is not bag-free exactly when a two-key atom has one key read; E != V occurs there (Lean = Python)': kro_ok,
    }
    ok = all(checks.values())
    doc = {
        'tool': 'src/u5b_four_way_check.py', 'seed': SEED, 'verdict': 'PASS' if ok else 'FAIL', 'checks': checks,
        'provenance': dict(prov, lean=lean['lean'], lean_cases_sha256=lean['cases_sha256'],
                           v21_manifest=json.loads((B.V21 / 'v21_manifest.json').read_text(encoding='utf-8'))),
        'counts': {'verdict_lines': len(suite.meta), 'bundles': len(bundle_idx), 'certificates': n_cert,
                   'honest_certificates': len(honest), 'mutants_of_golden_fixed_sets': len(mutants),
                   'mutants_rejected': sum(1 for i in mutants if not ref21[i].startswith('0 ')),
                   'mutants_still_valid': sum(1 for i in mutants if ref21[i].startswith('0 ')),
                   'stream_bytes': len(stream), 'implementations_v21': list(V21), 'implementations_v20': list(V20)},
        'disagreements_v21': dis21[:20], 'disagreements_v21_count': len(dis21),
        'disagreements_v20': dis20[:20], 'disagreements_v20_count': len(dis20),
        'lines_changed_by_v21': {'count': len(changed), 'all_on_the_unflagged_first_applicable_store': set(changed) <= set(exploit)},
        'groups': groups,
        'fa_exploit': dict(fa_rec, certificates=ex_rows, root_page_inlined=ri_rows),
        'pair': {'stats': pair_stats, 'lean': lean['pair'], 'lean_headers': lean['pair_headers'], 'stores': len(pair_stores),
                 'vectors': 'results/u5b_pair_vectors.json'},
        'seconds': dict(secs, total=round(time.time() - t0, 1)),
        'scope': 'The Lean executable reads the certificate at the level of U1 (canonical JSON pages) and checks links, the '
                 'value set, the obligations and the v2.1 page rule; the wire bytes of the same certificate are produced by '
                 'the transcoder of U3.  Signatures, transparency evidence and the binary decoders are compared among Python, '
                 'Java and Rust only.',
    }
    B.dump(B.RESULTS / 'u5b_four_way.json', doc)
    for k, v in checks.items():
        say(('  ok   ' if v else '  FAIL ') + k)
    say(f'certificates {n_cert} | honest {len(honest)} | mutants {len(mutants)} (rejected {doc["counts"]["mutants_rejected"]}) | '
        f'disagreements v2.1 {len(dis21)}, v2.0 {len(dis20)} | lines changed by v2.1: {len(changed)}')
    say('pair:', pair_stats)
    say('seconds:', doc['seconds'])
    say('U5B_FOUR_WAY ' + ('PASS' if ok else 'FAIL'))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
