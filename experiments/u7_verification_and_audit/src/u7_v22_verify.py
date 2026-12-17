import sys; sys.dont_write_bytecode = True
r"""U7 phase 7A: the experimental check of WIRE v2.2 on the three verifiers (Python, Java 21, Rust std).

    python -I -B -X utf8 src/u7_v22_verify.py [quick]

Parts (every bundle goes to the Python reference and to the Java and Rust verifiers; v2.0 and v2.1 run on the
same bytes with the anchors of v2.1, v2.2 with the anchors of v2.2):
  A  Finding K of U5c replayed: two signed manifests of epoch 7 logged at leaves 7 and 8 of one log under a
     checkpoint cosigned by 3 of 3 witnesses (threshold 2).  The ten configurations of U5c (and the Java / Rust
     ones with a pin) accept both; every v2.2 configuration accepts leaf 7 and refuses leaf 8 with R_POSITION.
     The order swapped, v2.2 accepts the manifest at leaf 7 again.  A v2.1 verifier refuses v2.2 anchors.
  B  The A4 campaign of U3 on positional logs (leaf i holds epoch epoch0 + i) over the 118 fixed cases of U1 and
     five real policy sets, extended by the family "second manifest also logged at a shifted leaf index" (the
     publisher signs a second manifest for the epoch and logs it 1, 2 or 3 leaves later, with and without a pin)
     and its mirror "second manifest logged first".  Every family of U3 is regenerated on the same bundles.
  C  The quorum rule on a grid n = 0..5 trusted witnesses, t = 0..6, f = 0..3, plus one key under two names and
     an exact duplicate entry.
  D  A forked log with one corrupt witness that cosigns both branches.
  E  The four-way check of U5b on the same 2,422 certificates (Lean executable rebuilt by u7_lean_rebuild.py,
     Python, Java and Rust v2.2), first on the stream of U5b, then with every bundle rewritten to Profile T
     (positional log, three cosignatures).
  F  The transparency suite of U3 (inclusion, consistency, pins, forks, rollback) on its honest log, whose leaf
     i holds epoch i + 1, with v2.2 anchors epoch0 = 1.
Output: results/u7_v22_verification.json (results/u7_v22_verification_quick.json with `quick`).
"""
import collections
import concurrent.futures as cf
import json
import random
import shutil
import subprocess
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))      # python -I hides the script folder

import u7_common as B  # noqa: E402
import u7_make_v22 as MK  # noqa: E402

C, S, A, W, X, ST, M, XM = B.C, B.S, B.A, B.W, B.X, B.ST, B.M, B.XM
R20, R21, R22 = B.R20, B.R21, B.R22
OK, R_POSITION, R_QUORUM = W.OK, B.R_POSITION, B.R_QUORUM
SEED = 20261214
QUICK = 'quick' in sys.argv[1:]
WORK = B.WORK
STREAMS = WORK / 'streams'
XMLW = WORK / 'xml'
OUT = B.RESULTS / ('u7_v22_verification_quick.json' if QUICK else 'u7_v22_verification.json')
SETS = ('kmarket-hier', 'gpms', 'continue-a', 'conference3', 'itrust3-10')
CHANGES = [k for k in M.MANIFEST_CHANGES if k != 'epoch']      # a second manifest of the SAME epoch
EPOCH0S = (0, 1, 7, 1000, 2 ** 33)
LEAN_EXE = B.U7 / 'work' / 'lean_copy' / '.lake' / 'build' / 'bin' / ('u5_golden_check' + B.EXE)
U5B_WORK = B.U5 / 'work' / 'u5b'
OLD = ('python_v20', 'python_v21', 'java_v20', 'java_v21', 'rust_v20', 'rust_v21')
NEW = ('python_v22', 'java_v22', 'rust_v22')


def say(*a):
    print(*a, flush=True)


# ------------------------------------------------------------------ streams
class Stream:
    """A frame stream given to every implementation: T frames carry the anchors of v2.1 and of v2.2."""

    def __init__(self, name):
        self.name, self.items, self.meta = name, [], []

    def trust(self, t21, t22):
        self.items.append(('T', t21, t22))

    def pin(self, pin):
        self.items.append(('P', pin))

    def bundle(self, data, **meta):
        self.items.append(('B', data))
        self.meta.append(dict(meta, kind='bundle'))

    def cert(self, data, raw, **meta):
        self.items.append(('C', data, raw))
        self.meta.append(dict(meta, kind='cert'))

    def render(self, ver):
        out = []
        for it in self.items:
            if it[0] == 'T':
                out.append(W.frame('T', it[2] if ver == 'v22' else it[1]))
            elif it[0] == 'P':
                out.append(B.pin_frame(it[1]))
            elif it[0] == 'B':
                out.append(W.frame('B', it[1]))
            else:
                out.append(W.frame('C', it[1], it[2]))
        return b''.join(out)


def ref_job(path, which):
    """Worker of the process pool: verdict lines of a Python reference on a stream file."""
    R = {'v20': R20, 'v21': R21, 'v22': R22}[which]
    return B.ref_lines(Path(path).read_bytes(), R)


class Runner:
    def __init__(self, runners, pool):
        self.runners, self.pool = runners, pool

    def run(self, streams, java_rust=None, python=('v20', 'v21', 'v22')):
        """{stream name: {implementation: lines}} for a list of Stream objects."""
        STREAMS.mkdir(parents=True, exist_ok=True)
        jobs, out = [], {}
        for s in streams:
            out[s.name] = {}
            for ver in ('v21', 'v22'):
                p = STREAMS / f'{s.name}_{ver}.frames'
                p.write_bytes(s.render(ver))
            for which in python:
                ver = 'v22' if which == 'v22' else 'v21'
                jobs.append((s.name, 'python_' + which, self.pool.submit(ref_job, str(STREAMS / f'{s.name}_{ver}.frames'), which)))
            for name, runner in self.runners.items():
                if java_rust is not None and name not in java_rust:
                    continue
                ver = 'v22' if name.endswith('v22') else 'v21'
                out[s.name][name] = B.run_stream(runner, STREAMS / f'{s.name}_{ver}.frames')
        for sname, name, fut in jobs:
            out[sname][name] = fut.result()
        for s in streams:
            for name, lines in out[s.name].items():
                assert len(lines) == len(s.meta), (s.name, name, len(lines), len(s.meta))
        return out


def honest_positional(st, epoch0, before, **kw):
    """(log, manifest, signature, evidence, bundle): the manifest of epoch epoch0 + before is the leaf `before`."""
    log = ST.Log(prefill=before)
    man = st.manifest(epoch=epoch0 + before, **kw)
    sig = B.sign(man)
    idx = log.append(man)
    assert idx == before
    tr = B.evidence(log, idx)
    return log, man, sig, tr, W.enc_bundle(man, sig, tr)


def small_store(label, effect):
    """The store of probe B of U5c: a first-applicable policy of two rules, the first one's effect varies."""
    xml = XM.doc(XM.policy('u5c_' + label, 'FA', [XM.rule('r1', effect), XM.rule('r2', 'D')]))
    tree, _ = C.compile_xml(xml, 'u7_split_' + label, XMLW)
    e = C.Engine(tree, (), 16)
    return ST.Store2.of_engine(e, 'u5c/split-view', 'xacml-3.0')


# ------------------------------------------------------------------ A: Finding K replayed
def part_a(run):
    log = ST.Log(prefill=7)
    epoch = 7
    sa, sb = small_store('A', 'P'), small_store('B', 'D')
    man_a, man_b = sa.manifest(epoch=epoch), sb.manifest(epoch=epoch)
    assert man_a != man_b
    sig_a, sig_b = B.sign(man_a), B.sign(man_b)
    ia, ib = log.append(man_a), log.append(man_b)
    old = 7
    pin = (old, log.tree.root(old))
    tr_a, tr_b = log.evidence(ia, old=old), log.evidence(ib, old=old)
    bun_a, bun_b = W.enc_bundle(man_a, sig_a, tr_a), W.enc_bundle(man_b, sig_b, tr_b)
    t21, t22 = B.trust21(), B.trust22(epoch0=0, max_faulty=0)
    s_nopin, s_pin = Stream('a_split_view_no_pin'), Stream('a_split_view_pinned')
    for s, p in ((s_nopin, None), (s_pin, pin)):
        s.trust(t21, t22)
        s.pin(p)
        s.bundle(bun_a, leaf=ia, manifest='A')
        s.bundle(bun_b, leaf=ib, manifest='B')
    # the order of the two manifests swapped: B is the first logged
    log2 = ST.Log(prefill=7)
    jb, ja = log2.append(man_b), log2.append(man_a)
    s_swap = Stream('a_split_view_swapped')
    s_swap.trust(t21, t22)
    s_swap.bundle(W.enc_bundle(man_a, sig_a, log2.evidence(ja)), leaf=ja, manifest='A')
    s_swap.bundle(W.enc_bundle(man_b, sig_b, log2.evidence(jb)), leaf=jb, manifest='B')
    # anchors with a wrong epoch0: nothing is accepted (fail closed)
    s_e0 = Stream('a_split_view_wrong_epoch0')
    s_e0.trust(t21, B.trust22(epoch0=1))
    s_e0.bundle(bun_a, leaf=ia, manifest='A')
    s_e0.bundle(bun_b, leaf=ib, manifest='B')
    # a v2.1 verifier given the anchors of v2.2 (a stream that sends v2.2 anchors to everybody)
    s_fc = Stream('a_v22_anchors_to_v21_verifiers')
    s_fc.trust(t22, t22)
    s_fc.bundle(bun_a, leaf=ia, manifest='A')
    lines = run.run([s_nopin, s_pin, s_swap, s_e0, s_fc])
    ln = {k: {impl: [int(x) for x in v] for impl, v in d.items()} for k, d in lines.items()}
    configs_old = {f'{impl}, no pin': ln['a_split_view_no_pin'][impl] for impl in ln['a_split_view_no_pin'] if not impl.endswith('v22')}
    configs_old.update({f'{impl}, pinned at the older checkpoint': ln['a_split_view_pinned'][impl]
                        for impl in ln['a_split_view_pinned'] if not impl.endswith('v22')})
    configs_new = {f'{impl}, no pin': ln['a_split_view_no_pin'][impl] for impl in ln['a_split_view_no_pin'] if impl.endswith('v22')}
    configs_new.update({f'{impl}, pinned at the older checkpoint': ln['a_split_view_pinned'][impl]
                        for impl in ln['a_split_view_pinned'] if impl.endswith('v22')})
    u5c_ten = [k for k in configs_old if (k.startswith('python') or k.endswith('no pin'))]
    res = {'epoch': epoch, 'leaf_index_A': ia, 'leaf_index_B': ib, 'log_size': len(log.tree.leaves),
           'witnesses': len(ST.WITNESSES), 'threshold': ST.THRESHOLD, 'epoch0': 0, 'max_faulty': 0,
           'manifest_A_sha256': X.sha256(man_a).hex(), 'manifest_B_sha256': X.sha256(man_b).hex(),
           'verdicts_v20_v21': configs_old, 'verdicts_v22': configs_new,
           'configurations_of_u5c': len(u5c_ten), 'configurations_old_total': len(configs_old),
           'configurations_v22': len(configs_new),
           'old_accept_both_everywhere': all(v == [OK, OK] for v in configs_old.values()),
           'v22_accept_A_reject_B_everywhere': all(v == [OK, R_POSITION] for v in configs_new.values()),
           'swapped_order': {impl: v for impl, v in ln['a_split_view_swapped'].items()},
           'swapped_v22_accepts_leaf7_only': all(ln['a_split_view_swapped'][i] == [R_POSITION, OK] for i in ln['a_split_view_swapped']
                                                 if i.endswith('v22')),
           'wrong_epoch0': {impl: v for impl, v in ln['a_split_view_wrong_epoch0'].items() if impl.endswith('v22')},
           'wrong_epoch0_v22_rejects_both': all(v == [R_POSITION, R_POSITION] for i, v in ln['a_split_view_wrong_epoch0'].items()
                                                if i.endswith('v22')),
           'v22_anchors_given_to_older_verifiers': {impl: v for impl, v in ln['a_v22_anchors_to_v21_verifiers'].items()},
           'older_verifiers_refuse_v22_anchors': all(v == [W.R_TRUST] for i, v in ln['a_v22_anchors_to_v21_verifiers'].items()
                                                     if not i.endswith('v22')),
           'v22_reason_code_on_leaf_8': sorted({v[1] for v in configs_new.values()})}
    return res


# ------------------------------------------------------------------ B: the A4 campaign on positional logs
def a4_stores():
    out = []
    for nm, (xml, _reqs) in sorted(C.KC.cases().items()) if hasattr(C, 'KC') else sorted(__import__('u1_cases').cases().items()):
        tree, _ = C.compile_xml(xml, 'u7_fixed_' + nm, XMLW)
        e = C.Engine(tree, (), 2, 'ii')
        out.append(('fixed', ST.Store2.of_engine(e, f'fixed:{nm}', 'xacml-3.0')))
        if QUICK and len(out) >= 12:
            break
    for name in SETS[:2] if QUICK else SETS:
        try:
            e, st, _rows = ST.u1_set(name, 16, 2)
        except Exception as ex:                       # a set that this checkout cannot load is reported, not hidden
            out.append(('missing', name + ': ' + type(ex).__name__))
            continue
        out.append(('set', st))
    return out


def add_split_families(s, st, epoch0, before, honest_man, honest_sig):
    """The new family of U7 and its mirror, with and without a pin, for every change of the manifest."""
    n = 0
    for ch in CHANGES:
        man2, sig2 = M.resign(honest_man, M.MANIFEST_CHANGES[ch], ST.PUB_SEED)   # the publisher equivocates
        assert W.dec_manifest(man2)['epoch'] == W.dec_manifest(honest_man)['epoch']
        for shift in (1, 2, 3):
            log = ST.Log(prefill=before)
            assert log.append(honest_man) == before
            for j in range(shift - 1):
                log.tree.append(X.leaf_hash(b'filler leaf %d' % j))
            i2 = log.append(man2)
            assert i2 == before + shift
            for pinned in (False, True):
                old = before + 1 if pinned else None
                s.pin((old, log.tree.root(old)) if pinned else None)
                s.bundle(W.enc_bundle(man2, sig2, log.evidence(i2, old=old)), family='split view: second manifest logged at a shifted leaf',
                         change=ch, shift=shift, pinned=pinned, expect21=OK, expect22=R_POSITION, pair=True)
                s.bundle(W.enc_bundle(honest_man, honest_sig, log.evidence(before, old=old)),
                         family='split view: the first manifest under the same checkpoint', change=ch, shift=shift, pinned=pinned,
                         expect21=OK, expect22=OK, pair=True)
                n += 2
        log = ST.Log(prefill=before)
        assert log.append(man2) == before
        assert log.append(honest_man) == before + 1
        for pinned in (False, True):
            old = before if pinned else None
            s.pin((old, log.tree.root(old)) if pinned else None)
            s.bundle(W.enc_bundle(man2, sig2, log.evidence(before, old=old)), family='split view mirrored: second manifest logged first',
                     change=ch, shift=0, pinned=pinned, expect21=OK, expect22=OK, pair=True)
            s.bundle(W.enc_bundle(honest_man, honest_sig, log.evidence(before + 1, old=old)),
                     family='split view mirrored: first manifest logged one leaf later', change=ch, shift=1, pinned=pinned,
                     expect21=OK, expect22=R_POSITION, pair=True)
            n += 2
    s.pin(None)
    return n


def part_b(run, rng):
    stores = a4_stores()
    missing = [x[1] for x in stores if x[0] == 'missing']
    stores = [x for x in stores if x[0] != 'missing']
    streams, n_per = [], 10
    for ci in range(0, len(stores), n_per):
        s = Stream(f'b_a4_{ci // n_per:03d}')
        for si, (grp, st) in enumerate(stores[ci:ci + n_per]):
            k = ci + si
            epoch0, before = EPOCH0S[k % len(EPOCH0S)], 3 + (k * 7) % 11
            log, man, sig, tr, bundle = honest_positional(st, epoch0, before)
            s.trust(B.trust21(), B.trust22(epoch0=epoch0))
            s.bundle(bundle, family='honest', store=st.name, group=grp, expect21=OK, expect22=OK)
            nb = 12 if grp == 'fixed' else 40
            for fam, b in M.bundle_mutants(rng, bundle, 6 if QUICK else nb, st, log, ST.PUB_SEED):
                s.bundle(b, family='u3: ' + fam, store=st.name, group=grp)
            add_split_families(s, st, epoch0, before, man, sig)
        streams.append(s)
    say(f'  B: {len(stores)} stores in {len(streams)} streams, {sum(len(s.meta) for s in streams)} bundles')
    lines = run.run(streams)
    fams = collections.OrderedDict()
    regress, accepted21_rejected22, rejected21_accepted22, code_changes = [], 0, 0, collections.Counter()
    disagree_v22, disagree_old = 0, 0
    pairs_ok = pairs = 0
    for s in streams:
        L = lines[s.name]
        for i, m in enumerate(s.meta):
            v = {impl: int(L[impl][i]) for impl in L}
            new = {v[x] for x in NEW}
            old21 = {v['python_v21'], v['java_v21'], v['rust_v21']}
            if len(new) != 1:
                disagree_v22 += 1
            if len(old21) != 1 or len({v['python_v20'], v['java_v20'], v['rust_v20']}) != 1:
                disagree_old += 1
            c21, c22 = v['python_v21'], v['python_v22']
            fam = m['family'].split(': ', 1)[-1] if m['family'].startswith('u3: ') else m['family']
            fam = ('u3 ' + fam) if m['family'].startswith('u3: ') else fam
            f = fams.setdefault(fam, {'bundles': 0, 'v21_accepted': 0, 'v22_accepted': 0, 'v22_codes': collections.Counter(),
                                      'v21_codes': collections.Counter(), 'as_expected_v21': 0, 'as_expected_v22': 0})
            f['bundles'] += 1
            f['v21_accepted'] += c21 == OK
            f['v22_accepted'] += c22 == OK
            f['v21_codes'][str(c21)] += 1
            f['v22_codes'][str(c22)] += 1
            if 'expect21' in m:
                f['as_expected_v21'] += c21 == m['expect21']
                f['as_expected_v22'] += c22 == m['expect22']
            if c21 != c22:
                code_changes[f'{c21}->{c22}'] += 1
                is_split = m['family'].startswith('split view')
                if c21 == OK and c22 != OK:
                    accepted21_rejected22 += 1
                    if not (is_split and c22 == R_POSITION):
                        regress.append(dict(m, v21=c21, v22=c22))
                elif c22 == OK and c21 != OK:
                    rejected21_accepted22 += 1
                    regress.append(dict(m, v21=c21, v22=c22))
                elif not (c21 == W.R_INCLUSION and c22 == R_POSITION):
                    regress.append(dict(m, v21=c21, v22=c22))
        # every pair (honest, second) of one epoch in one log: v2.2 accepts exactly one
        pm = [i for i, m in enumerate(s.meta) if m.get('pair')]
        for a, b in zip(pm[0::2], pm[1::2]):
            pairs += 1
            acc = [int(L[x][a]) == OK for x in NEW] + [int(L[x][b]) == OK for x in NEW]
            one = all(int(L[x][a]) == OK for x in NEW) != all(int(L[x][b]) == OK for x in NEW)
            pairs_ok += one and len(set(acc[:3])) == 1 and len(set(acc[3:])) == 1
    for f in fams.values():
        f['v21_codes'] = dict(sorted(f['v21_codes'].items(), key=lambda kv: int(kv[0])))
        f['v22_codes'] = dict(sorted(f['v22_codes'].items(), key=lambda kv: int(kv[0])))
    shifted = fams.get('split view: second manifest logged at a shifted leaf', {})
    mirrored = fams.get('split view mirrored: first manifest logged one leaf later', {})
    return {'stores': len(stores), 'stores_fixed_cases': sum(1 for g, _ in stores if g == 'fixed'),
            'stores_real_sets': sum(1 for g, _ in stores if g == 'set'), 'sets_missing': missing,
            'epoch0_values': list(EPOCH0S), 'bundles': sum(len(s.meta) for s in streams), 'families': fams,
            'new_family': 'split view: second manifest logged at a shifted leaf',
            'new_family_bundles': shifted.get('bundles', 0),
            'new_family_v21_accepted': shifted.get('v21_accepted', 0),
            'new_family_v22_rejected': shifted.get('bundles', 0) - shifted.get('v22_accepted', 0),
            'new_family_v22_codes': shifted.get('v22_codes', {}),
            'mirrored_family_v22_rejected': mirrored.get('bundles', 0) - mirrored.get('v22_accepted', 0),
            'mirrored_family_bundles': mirrored.get('bundles', 0),
            'pairs_of_one_epoch': pairs, 'pairs_where_v22_accepts_exactly_one': pairs_ok,
            'v21_to_v22_code_changes': dict(code_changes), 'accepted_by_v21_refused_by_v22': accepted21_rejected22,
            'refused_by_v21_accepted_by_v22': rejected21_accepted22, 'regressions': regress[:20],
            'regression_count': len(regress), 'disagreements_v22_three_languages': disagree_v22,
            'disagreements_v20_v21_three_languages': disagree_old}


# ------------------------------------------------------------------ C: the quorum rule
def part_c(run):
    st = small_store('Q', 'P')
    epoch0, before = 3, 4
    s = Stream('c_quorum')
    grid = []
    for n in range(0, 6):
        wits = B.ALL_WITNESSES[:n]
        log, man, sig, _tr, _b = honest_positional(st, epoch0, before)
        size = len(log.tree.leaves)
        tr = {'checkpoint': B.checkpoint_with(log, size, wits), 'index': before, 'inclusion': log.tree.inclusion(before, size),
              'consistency': None}
        bundle = W.enc_bundle(man, sig, tr)
        for t in range(0, 7):
            for f in range(0, 4):
                exp22 = R_QUORUM if n + f >= 2 * t else (W.R_WITNESS if n < t else OK)
                exp21 = W.R_WITNESS if n < t else OK
                s.trust(B.trust21(wits, t), B.trust22(epoch0, f, wits, t))
                s.bundle(bundle, n=n, t=t, f=f, expect21=exp21, expect22=exp22, case='grid')
                grid.append((n, t, f))
    # one witness key under two names: v2.1 counts it twice
    w1n, w1s = ST.WITNESSES[0]
    alias = [ST.WITNESSES[0], ST.WITNESSES[1], ('w1-alias.u3.example/witness', w1s)]
    log, man, sig, _tr, _b = honest_positional(st, epoch0, before)
    size = len(log.tree.leaves)
    one_key = [ST.WITNESSES[0], ('w1-alias.u3.example/witness', w1s)]       # only the holder of w1's key cosigns
    tr = {'checkpoint': B.checkpoint_with(log, size, one_key), 'index': before, 'inclusion': log.tree.inclusion(before, size),
          'consistency': None}
    s.trust(B.trust21(alias, 2), B.trust22(epoch0, 0, alias, 2))
    s.bundle(W.enc_bundle(man, sig, tr), case='one key under two names, cosigned by that key alone', expect21=OK, expect22=R_QUORUM)
    dup = list(ST.WITNESSES) + [ST.WITNESSES[0]]
    tr = {'checkpoint': B.checkpoint_with(log, size, ST.WITNESSES), 'index': before, 'inclusion': log.tree.inclusion(before, size),
          'consistency': None}
    s.trust(B.trust21(dup, 2), B.trust22(epoch0, 0, dup, 2))
    s.bundle(W.enc_bundle(man, sig, tr), case='an entry listed twice counts once', expect21=OK, expect22=OK)
    lines = run.run([s])['c_quorum']
    rows, bad21, bad22, agree = [], 0, 0, 0
    for i, m in enumerate(s.meta):
        v = {impl: int(lines[impl][i]) for impl in lines}
        ok22 = all(v[x] == m['expect22'] for x in NEW)
        ok21 = all(v[x] == m['expect21'] for x in ('python_v21', 'java_v21', 'rust_v21'))
        bad22 += not ok22
        bad21 += not ok21
        agree += len({v[x] for x in NEW}) == 1
        if m['case'] != 'grid':
            rows.append(dict(m, verdicts=v))
    refused = sum(1 for (n, t, f) in grid if n + f >= 2 * t)
    v21_accepts_v22_refuses = sum(1 for (n, t, f) in grid if n >= t and n + f >= 2 * t)
    return {'grid_configurations': len(grid), 'grid': 'n = 0..5 trusted witnesses (all cosign), t = 0..6, f = 0..3',
            'refused_by_rule_2_2a': refused, 'accepted_by_v21_refused_by_v22': v21_accepts_v22_refuses,
            'v22_as_expected_all': bad22 == 0, 'v21_as_expected_all': bad21 == 0, 'v22_three_languages_agree': agree == len(s.meta),
            'special_cases': rows, 'checks': len(s.meta)}


# ------------------------------------------------------------------ D: a fork with one corrupt witness
def part_d(run):
    sa, sb = small_store('FA', 'P'), small_store('FB', 'D')
    epoch0, before = 0, 5
    la, ma, ga, _t, _b = honest_positional(sa, epoch0, before)
    lb = ST.Log(prefill=before)
    mb = sb.manifest(epoch=epoch0 + before)
    gb = B.sign(mb)
    assert lb.append(mb) == before
    w1, w2, w3 = ST.WITNESSES
    size = before + 1
    bun_a = W.enc_bundle(ma, ga, {'checkpoint': B.checkpoint_with(la, size, [w1, w2]), 'index': before,
                                  'inclusion': la.tree.inclusion(before, size), 'consistency': None})
    bun_b = W.enc_bundle(mb, gb, {'checkpoint': B.checkpoint_with(lb, size, [w2, w3]), 'index': before,
                                  'inclusion': lb.tree.inclusion(before, size), 'consistency': None})
    s = Stream('d_fork')
    cases = []
    for t, f in ((2, 0), (2, 1), (3, 0), (3, 1)):
        s.trust(B.trust21(None, t), B.trust22(epoch0, f, None, t))
        s.bundle(bun_a, t=t, f=f, branch='A')
        s.bundle(bun_b, t=t, f=f, branch='B')
        cases.append((t, f))
    lines = run.run([s])['d_fork']
    out = []
    for k, (t, f) in enumerate(cases):
        v = {impl: [int(lines[impl][2 * k]), int(lines[impl][2 * k + 1])] for impl in lines}
        out.append({'threshold': t, 'max_faulty': f, 'quorum_rule_holds': 3 + f < 2 * t, 'verdicts': v,
                    'v22_agree': len({tuple(v[x]) for x in NEW}) == 1, 'v22': v['python_v22'], 'v21': v['python_v21']})
    return {'description': 'two branches of the log hold different manifests of epoch 5 at leaf 5; witness 2 cosigns both, '
                           'witness 1 only branch A, witness 3 only branch B (3 trusted witnesses)', 'cases': out}


# ------------------------------------------------------------------ E: the four-way check of U5b
def kinds_of(data):
    return [chr(rec[0]) for rec in B.split_frames(data) if chr(rec[0]) in 'BC']


def profile_t(data, ver, epoch0=0):
    """The stream of U5b with every bundle given transparency evidence on a positional log."""
    out = []
    for rec in B.split_frames(data):
        k, p = chr(rec[0]), B.parts(rec)
        if k == 'T':
            out.append(W.frame('T', B.trust22(epoch0) if ver == 'v22' else B.trust21()))
        elif k == 'B':
            b = W.dec_bundle(p[0])
            assert b['tr'] is None
            e = W.dec_manifest(b['manifest'])['epoch']
            log = ST.Log(prefill=e - epoch0)
            idx = log.append(b['manifest'])
            out.append(W.frame('B', W.enc_bundle(b['manifest'], b['sig'], log.evidence(idx))))
        else:
            out.append(W.frame(k, *p))
    return b''.join(out)


def part_e(runners, pool):
    fw = WORK / 'fourway'
    fw.mkdir(parents=True, exist_ok=True)
    src_frames, src_cases = U5B_WORK / 'fourway.frames', U5B_WORK / 'u5b_fourway_cases.json'
    shutil.copyfile(src_frames, fw / 'fourway.frames')
    shutil.copyfile(src_cases, fw / 'cases.json')
    data = (fw / 'fourway.frames').read_bytes()
    kinds = kinds_of(data)
    cert_idx = [i for i, k in enumerate(kinds) if k == 'C']
    bundle_idx = [i for i, k in enumerate(kinds) if k == 'B']
    t0 = time.time()
    lean_out = fw / 'lean_out.json'
    r = subprocess.run([str(LEAN_EXE), 'fourway', str(fw / 'cases.json'), str(lean_out)], capture_output=True)
    lean = json.loads(lean_out.read_text(encoding='utf-8'))
    lean_secs = round(time.time() - t0, 1)
    res = {'certificates': len(cert_idx), 'bundles': len(bundle_idx), 'lean_exit': r.returncode, 'lean_seconds': lean_secs,
           'stream_sha256': B.sha(fw / 'fourway.frames'), 'cases_sha256': B.sha(fw / 'cases.json'),
           'source': '05_u5_lean_core/work/u5b (read-only copies)'}
    variants = {'u5b_stream': {'v21': data, 'v22': data}}
    variants['profile_T'] = {'v21': profile_t(data, 'v21'), 'v22': profile_t(data, 'v22')}
    for vname, d in variants.items():
        paths = {}
        for ver, blob in d.items():
            p = fw / f'{vname}_{ver}.frames'
            p.write_bytes(blob)
            paths[ver] = p
        futs = {'python_v22': pool.submit(ref_job, str(paths['v22']), 'v22'),
                'python_v21': pool.submit(ref_job, str(paths['v21']), 'v21')}
        lines = {}
        for name in ('java_v22', 'rust_v22', 'java_v21', 'rust_v21'):
            lines[name] = B.run_stream(runners[name], paths['v22' if name.endswith('v22') else 'v21'])
        for name, f in futs.items():
            lines[name] = f.result()
        cl = {name: [ls[i] for i in cert_idx] for name, ls in lines.items()}
        four = {'lean_v21': lean['lines_v21'], 'python_v22': cl['python_v22'], 'java_v22': cl['java_v22'], 'rust_v22': cl['rust_v22']}
        n = len(cert_idx)
        assert all(len(v) == n for v in four.values())
        dis = [i for i in range(n) if len({four[k][i] for k in four}) != 1]
        same21 = all(lines[a] == lines[b] for a, b in (('python_v21', 'python_v22'), ('java_v21', 'java_v22'), ('rust_v21', 'rust_v22')))
        res[vname] = {'four_way_disagreements': len(dis), 'disagreement_examples': dis[:10],
                      'v22_lines_equal_v21_lines_every_implementation': same21,
                      'bundles_accepted_everywhere': all(lines[k][i] == '0' for k in lines for i in bundle_idx),
                      'accepted_certificates': sum(1 for x in cl['python_v22'] if x.startswith('0 ')),
                      'rejected_certificates': sum(1 for x in cl['python_v22'] if not x.startswith('0 ')),
                      'stream_bytes_v22': len(d['v22'])}
    res['equal_to_u5b_record'] = False
    rec = json.loads((B.U5 / 'results' / 'u5b_four_way.json').read_text(encoding='utf-8'))
    res['u5b_record_certificates'] = rec['counts']['certificates']
    res['equal_to_u5b_record'] = rec['counts']['certificates'] == len(cert_idx)
    return res


# ------------------------------------------------------------------ F: the transparency suite of U3
def part_f(run):
    """The honest and forked histories of U3 (run_u31_build_and_crosscheck.part_transparency, copied): leaf i of
    the honest log holds the manifest of epoch i + 1, so the anchors of v2.2 take epoch0 = 1."""
    e, st, _rows = ST.u1_set('kmarket-hier', 16, 2)
    nmax = 12 if QUICK else 40
    honest, fork = ST.Log(), ST.Log()
    mans = [st.manifest(epoch=i + 1) for i in range(nmax)]
    for i, man in enumerate(mans):
        honest.append(man)
        fork.append(man if i < 3 else st.manifest(epoch=1000 + i))
    s = Stream('f_transparency')
    s.trust(B.trust21(), B.trust22(epoch0=1))

    def bundle(log, i, size, old=None, wit=ST.WITNESSES):
        man = mans[i]
        return W.enc_bundle(man, B.sign(man), log.evidence(i, size, old, wit))

    def add(fam, pin, b, want):
        s.pin(pin)
        s.bundle(b, family=fam, expect=want)

    for n in range(1, nmax + 1):
        for i in sorted({0, n // 2, n - 1}):
            add('inclusion_honest', None, bundle(honest, i, n), OK)
        for m in range(1, n + 1):
            pin = (m, honest.tree.root(m))
            add('consistency_honest', pin, bundle(honest, n - 1, n, m), OK)
            if m > 3:
                add('consistency_pin_from_a_forked_history', (m, fork.tree.root(m)), bundle(honest, n - 1, n, m), W.R_CONSISTENCY)
            add('consistency_proof_missing', pin, bundle(honest, n - 1, n), W.R_CONSISTENCY)
            if m < n:
                add('consistency_proof_for_another_size', pin, bundle(honest, n - 1, n, m - 1 if m > 1 else m + 1), W.R_CONSISTENCY)
                add('rollback_to_a_smaller_tree', (n, honest.tree.root(n)), bundle(honest, m - 1, m, m), W.R_CONSISTENCY)
        if n > 3:
            add('inclusion_in_a_forked_tree', None,
                W.enc_bundle(mans[n - 1], B.sign(mans[n - 1]), fork.evidence(n - 1, n)), W.R_INCLUSION)
            add('fork_with_one_witness', None, bundle(honest, n - 1, n, wit=ST.WITNESSES[:1]), W.R_WITNESS)
            # U7: the manifest of another epoch presented at this leaf (index of the bundle points elsewhere)
            add('manifest_of_another_epoch_at_this_leaf', None,
                W.enc_bundle(mans[n - 2], B.sign(mans[n - 2]), dict(honest.evidence(n - 1, n))), None)
    lines = run.run([s])['f_transparency']
    by = collections.OrderedDict()
    for i, m in enumerate(s.meta):
        v = {impl: int(lines[impl][i]) for impl in lines}
        row = by.setdefault(m['family'], {'cases': 0, 'expected_code_v21': m['expect'], 'v21_as_expected': 0, 'v22_equal_v21': 0,
                                          'v22_three_languages_agree': 0, 'v22_codes': collections.Counter()})
        row['cases'] += 1
        row['v21_as_expected'] += m['expect'] is None or v['python_v21'] == m['expect']
        row['v22_equal_v21'] += v['python_v22'] == v['python_v21']
        row['v22_three_languages_agree'] += len({v[x] for x in NEW}) == 1
        row['v22_codes'][str(v['python_v22'])] += 1
    for r in by.values():
        r['v22_codes'] = dict(r['v22_codes'])
    honest_fams = ('inclusion_honest', 'consistency_honest')
    return {'cases': len(s.meta), 'families': by, 'epoch0': 1,
            'honest_accepted_by_v22': all(by[f]['v22_codes'] == {'0': by[f]['cases']} for f in honest_fams),
            'v22_equal_v21_outside_the_new_family': all(r['v22_equal_v21'] == r['cases'] for f, r in by.items()
                                                        if f != 'manifest_of_another_epoch_at_this_leaf'),
            'v22_three_languages_agree': all(r['v22_three_languages_agree'] == r['cases'] for r in by.values())}


# ------------------------------------------------------------------ main
def main():
    t0 = time.time()
    bad = MK.stale()
    if bad:
        raise SystemExit('v22_verifiers/ is not what src/u7_make_v22.py generates: ' + ', '.join(bad))
    assert LEAN_EXE.exists(), 'run src/u7_lean_rebuild.py first'
    say('building the verifiers')
    runners, prov = B.build_all(say)
    rng = random.Random(SEED)
    with cf.ProcessPoolExecutor(max_workers=12) as pool:
        run = Runner(runners, pool)
        doc = {'tool': 'src/u7_v22_verify.py', 'seed': SEED, 'quick': QUICK, 'provenance': prov,
               'v22_manifest': json.loads((B.V22 / 'v22_manifest.json').read_text(encoding='utf-8'))}
        say('A: finding K replayed'); doc['A_split_view_replay'] = part_a(run)
        say('B: the A4 campaign on positional logs'); doc['B_a4_campaign'] = part_b(run, rng)
        say('C: the quorum rule'); doc['C_quorum'] = part_c(run)
        say('D: a fork with one corrupt witness'); doc['D_fork_corrupt_witness'] = part_d(run)
        say('E: the four-way check of U5b'); doc['E_four_way'] = part_e(runners, pool)
        say('F: the transparency suite of U3'); doc['F_transparency'] = part_f(run)
    a, b, c, d, e, f = (doc[k] for k in ('A_split_view_replay', 'B_a4_campaign', 'C_quorum', 'D_fork_corrupt_witness',
                                         'E_four_way', 'F_transparency'))
    dcase = {(x['threshold'], x['max_faulty']): x for x in d['cases']}
    checks = {
        'v22_verifiers/ is generated from the v2.1 sources': not bad,
        'A: every v2.0 / v2.1 configuration accepts both manifests of epoch 7 (finding K reproduced)': a['old_accept_both_everywhere'],
        'A: every v2.2 configuration accepts leaf 7 and refuses leaf 8 with R_POSITION (30)': a['v22_accept_A_reject_B_everywhere']
        and a['v22_reason_code_on_leaf_8'] == [R_POSITION],
        'A: order swapped, v2.2 accepts the manifest at leaf 7 only': a['swapped_v22_accepts_leaf7_only'],
        'A: v2.0 / v2.1 verifiers refuse the anchors of v2.2 (R_TRUST, fail closed)': a['older_verifiers_refuse_v22_anchors'],
        'B: the new family is refused by v2.2 in every bundle (R_POSITION), accepted by v2.1': b['new_family_bundles'] > 0
        and b['new_family_v22_rejected'] == b['new_family_bundles'] and b['new_family_v21_accepted'] == b['new_family_bundles']
        and set(b['new_family_v22_codes']) == {str(R_POSITION)},
        'B: in every pair of manifests of one epoch, v2.2 accepts exactly one (three languages)':
            b['pairs_of_one_epoch'] > 0 and b['pairs_where_v22_accepts_exactly_one'] == b['pairs_of_one_epoch'],
        'B: no regression (v2.1 -> v2.2 changes only R_INCLUSION -> R_POSITION and the split-view acceptances)': b['regression_count'] == 0
        and b['refused_by_v21_accepted_by_v22'] == 0,
        'B: the three languages agree (v2.2, and v2.0 / v2.1)': b['disagreements_v22_three_languages'] == 0
        and b['disagreements_v20_v21_three_languages'] == 0,
        'C: rule 2.2-a refuses exactly the anchors with |trusted| + f >= 2t, in three languages': c['v22_as_expected_all']
        and c['v21_as_expected_all'] and c['v22_three_languages_agree'],
        'D: one corrupt witness splits the view under f = 0, rule 2.2-a refuses f = 1 with t = 2, t = 3 needs all witnesses':
            dcase[(2, 0)]['v22'] == [OK, OK] and dcase[(2, 1)]['v22'] == [R_QUORUM, R_QUORUM]
            and dcase[(3, 1)]['v22'] == [W.R_WITNESS, W.R_WITNESS] and all(x['v22_agree'] for x in d['cases']),
        'E: four-way agreement (Lean, Python v2.2, Java v2.2, Rust v2.2) on the stream of U5b': e['lean_exit'] == 0
        and e['u5b_stream']['four_way_disagreements'] == 0 and e['equal_to_u5b_record'],
        'E: four-way agreement with every bundle in Profile T (positional log, three cosignatures)':
            e['profile_T']['four_way_disagreements'] == 0 and e['profile_T']['bundles_accepted_everywhere'],
        'E: v2.2 prints the same lines as v2.1 on both streams (0 regression)': e['u5b_stream']['v22_lines_equal_v21_lines_every_implementation']
        and e['profile_T']['v22_lines_equal_v21_lines_every_implementation'],
        'F: the transparency suite of U3 gives the same verdicts under v2.2 (epoch0 = 1), honest cases accepted':
            f['honest_accepted_by_v22'] and f['v22_equal_v21_outside_the_new_family'] and f['v22_three_languages_agree'],
    }
    doc['checks'] = checks
    doc['verdict'] = 'PASS' if all(checks.values()) else 'FAIL'
    doc['seconds'] = round(time.time() - t0, 1)
    B.dump(OUT, doc)
    for k, v in checks.items():
        say(('  ok   ' if v else '  FAIL ') + k)
    say(f'A4 bundles {b["bundles"]}, new family {b["new_family_bundles"]} (refused by v2.2: {b["new_family_v22_rejected"]}), '
        f'pairs {b["pairs_of_one_epoch"]}, four-way certificates {e["certificates"]}, seconds {doc["seconds"]}')
    say('U7_V22_VERIFICATION ' + doc['verdict'])
    return 0 if doc['verdict'] == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main())
