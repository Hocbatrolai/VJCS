import sys; sys.dont_write_bytecode = True
r"""U5c vectors for the Lean executable (`u5_golden_check u5c <vectors> <out>`): reference answers
of the Python code of U1 and U3 (imported READ-ONLY; work files under 05_u5_lean_core/work/u5c)
for the eight results that U5c mechanises.

  cnf      Theorem 3(a): random CNF formulas (and four with an empty clause), both gadgets of
           u1_reductions.cnf_gadget compiled by U1; satisfiability by brute force, V(C) and E(C)
           (exact_set) on the cut that opens every page and reads no key.
  vc       Theorem 3(b): random graphs and stars; the vertex cover number (brute force) and the
           optimum of MIN-CERT on the flat gadget (u1_search.optimal_cut, fan-out 16).
  qsat     Theorem 3(b*): random ∃∀-DNF formulas; truth by brute force, and whether a cut of
           n + 2 elements with E(C) = {P} exists (u1_reductions.semantic_min_cert).
  dp       Theorem 3(c) / Proposition 9: random stores (fan-out 2 and 4) with requests and key
           sets; the fewest opened pages (u1_search.min_index_pages) and lb_idx.
  merkle   the RFC 9162 trees of u3_crypto (SHA-256, domain bytes): roots, inclusion and
           consistency proofs, and the verdicts of the iterative verifiers of U3 on honest
           and mutated proofs.
  padding  Theorem 2 / Corollaries 3 and 4: the power-of-two rule of U3 (run_u33_pir.pow2) and
           the frame length of WIRE_SPEC §11.
  trie     the epoch proposition: event streams on a canonical 4-ary trie of depth 3, roots of
           the full rebuild after every epoch for three epoch schedules (a Python reference).

Deterministic (fixed seeds).  Output: results/u5c_vectors.json
Run:    python -I -B -X utf8 src/u5c_make_vectors.py [out.json]
"""
import hashlib
import itertools
import json
import math
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent
U5 = HERE.parent
PROJECT = U5.parent
U1 = PROJECT / '01_u1_theory_compiler'
U3 = PROJECT / '03_u3_systems'
WORK = U5 / 'work' / 'u5c'
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else U5 / 'results' / 'u5c_vectors.json'
sys.path.insert(0, str(U1 / 'src'))
sys.path.insert(1, str(U3 / 'src'))
assert U5 in WORK.parents
WORK.mkdir(parents=True, exist_ok=True)

import u1_algebra as A  # noqa: E402
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
import u1_xml as X  # noqa: E402
import u1_reductions as R  # noqa: E402
import u3_crypto as Y  # noqa: E402   (hashing and RFC 9162 trees only; imports nothing of U1 / U2)

DN = {A.P: 'P', A.D: 'D', A.NA: 'NA', A.IP: 'IP', A.ID: 'ID', A.IDP: 'IDP'}


def nm(v):
    return DN.get(v, str(v))


def bags(req):
    return {C.key_id(k): [A.enc(v) for v in b] for k, b in sorted(req.bags.items(), key=lambda kv: C.key_id(kv[0]))}


# ------------------------------------------------------------------ Theorem 3(a)
def part_cnf():
    rng = random.Random(3001)
    insts = []
    for _ in range(36):
        n = rng.randint(2, 4)
        cls = [[rng.choice((1, -1)) * v for v in rng.sample(range(1, n + 1), rng.randint(1, min(3, n)))]
               for _ in range(rng.randint(2, 7))]
        insts.append((cls, n))
    insts += [([[]], 1), ([[1], []], 1), ([[1, 2], [-1], []], 2), ([[1], [-1]], 1)]
    out = []
    for i, (cls, n) in enumerate(insts):
        row = {'clauses': [[[abs(l) - 1, l > 0] for l in cl] for cl in cls], 'n': n, 'sat': R.brute_sat(cls, n)}
        for form in (False, True):
            xml, ks = R.cnf_gadget(cls, n, form)
            tree, _ = C.compile_xml(xml, f'u5c_cnf_{i}_{int(form)}', WORK)
            e = C.Engine(tree, (), 16)
            req = C.Request({})
            st, E, _ = S.exact_set(e, req, set(e.pages), (), {k: ['t'] for k in tree.keys})
            V = S.make_cut(e, req, set(e.pages), ()).values()
            row['tree' if form else 'condition'] = {'E_status': st, 'E': sorted(nm(x) for x in E), 'V': sorted(nm(x) for x in V)}
        out.append(row)
    return out


# ------------------------------------------------------------------ Theorem 3(b)
def part_vc():
    rng = random.Random(3002)
    graphs = []
    for _ in range(28):
        n = rng.randint(3, 7)
        alle = list(itertools.combinations(range(n), 2))
        graphs.append((rng.sample(alle, rng.randint(2, min(9, len(alle)))), n))
    graphs += [([(i + 1, 0) for i in range(5)], 6), ([(0, 1), (1, 2), (2, 3), (3, 0)], 4)]
    out = []
    for i, (edges, n) in enumerate(graphs):
        tau = R.min_vertex_cover(edges, n)
        xml, ks, req = R.vc_gadget(edges, n)
        tree, _ = C.compile_xml(xml, f'u5c_vc_{i}', WORK)
        e = C.Engine(tree, (), 16)
        pages, opened, read = S.optimal_cut(e, req)
        base = S.min_index_pages(e, req, e.free)[0]
        out.append({'n': n, 'edges': [list(x) for x in edges], 'tau': tau, 'opt': pages, 'index_pages': base,
                    'decision': nm(C.decide(tree, C.CE.Semantics(tree), req))})
    return out


# ------------------------------------------------------------------ Theorem 3(b*)
def part_qsat():
    rng = random.Random(3003)
    out = []
    shapes = ((1, 1), (2, 1), (1, 2), (2, 2), (3, 1))
    tries = 0
    while len(out) < 30 and tries < 400:
        tries += 1
        n, m = shapes[tries % len(shapes)]
        terms = [[rng.choice((1, -1)) * v for v in rng.sample(range(1, n + m + 1), rng.randint(1, min(3, n + m)))]
                 for _ in range(rng.randint(1, 5))]
        truth = R.brute_qsat2(terms, n, m)
        g = R.qsat_gadget(terms, n, m)
        row = {'n': n, 'm': m, 'terms': [[['x', abs(l) - 1, l > 0] if abs(l) <= n else ['y', abs(l) - n - 1, l > 0]
                                          for l in t] for t in terms], 'truth': truth, 'gadget': g is not None}
        if g is not None:
            xml, (pk, nk, yk), req, bound = g
            tree, _ = C.compile_xml(xml, f'u5c_qsat_{len(out)}', WORK)
            e = C.Engine(tree, (), 16)
            total, opened, read, tried = R.semantic_min_cert(e, req, A.P, bound, {k: ['t', 'c'] for k in tree.keys})
            row.update({'bound': bound, 'semantic_total': total, 'cuts_tried': tried,
                        'decision': nm(C.decide(tree, C.CE.Semantics(tree), req))})
        out.append(row)
    return out


# ------------------------------------------------------------------ Theorem 3(c), Proposition 9
def random_opened(e, rng, p):
    opened, todo = set(), [e.root]
    while todo:
        s = todo.pop()
        if rng.random() < p:
            opened.add(s.child)
            todo += e.pages[s.child].slots
    return opened


def part_dp():
    rng = random.Random(3004)
    out = []
    for it in range(16):
        xml, keys = X.random_policy(rng, depth=rng.choice((1, 2)), width=rng.choice((3, 4)), n_keys=3)
        tree, _ = C.compile_xml(xml, f'u5c_dp_{it}', WORK)
        k = (2, 4)[it % 2]
        e = C.Engine(tree, (), k, 'ii')
        store = {'fan_out': k, 'manifest': e.manifest(), 'pages': {pid: e.raw[pid].decode('utf-8') for pid in sorted(e.pages)},
                 'cases': []}
        for r in X.random_requests(rng, keys, 3):
            lb = S.min_index_pages(e, r, e.free)
            for size in range(len(e.free) + 1):
                for q in itertools.combinations(e.free, size):
                    got = S.min_index_pages(e, r, q)
                    store['cases'].append({'request': bags(r), 'read_keys': [e.kid[i] for i in q],
                                           'min_pages': None if got is None else got[0],
                                           'decision': None if got is None else nm(got[2]),
                                           'lb_idx': None if lb is None else lb[0]})
        out.append(store)
    return out


# ------------------------------------------------------------------ RFC 9162
def part_merkle():
    rng = random.Random(3005)
    out = []
    for n in list(range(1, 34)) + [64, 65, 100]:
        data = [bytes(rng.randrange(256) for _ in range(rng.randint(0, 12))) for _ in range(n)]
        tree = Y.Tree([Y.leaf_hash(d) for d in data])
        root = tree.root()
        row = {'data': [d.hex() for d in data], 'leaf_hashes': [h.hex() for h in tree.leaves], 'root': root.hex(),
               'inclusion': [], 'consistency': [], 'mutants': []}
        ms = range(n) if n <= 33 else rng.sample(range(n), 12)
        for m in ms:
            p = tree.inclusion(m)
            row['inclusion'].append({'m': m, 'path': [h.hex() for h in p],
                                     'verifies': Y.verify_inclusion(m, n, tree.leaves[m], p, root)})
            if p:
                q = list(p)
                j = rng.randrange(len(q))
                q[j] = bytes([q[j][0] ^ 1]) + q[j][1:]
                row['mutants'].append({'kind': 'inclusion', 'm': m, 'path': [h.hex() for h in q],
                                       'verifies': Y.verify_inclusion(m, n, tree.leaves[m], q, root)})
                row['mutants'].append({'kind': 'inclusion', 'm': m, 'path': [h.hex() for h in p[:-1]],
                                       'verifies': Y.verify_inclusion(m, n, tree.leaves[m], p[:-1], root)})
            if n > 1:
                m2 = (m + 1) % n
                row['mutants'].append({'kind': 'inclusion_index', 'm': m, 'claimed': m2, 'path': [h.hex() for h in p],
                                       'verifies': Y.verify_inclusion(m2, n, tree.leaves[m], p, root)})
        ms2 = range(1, n + 1) if n <= 33 else sorted(rng.sample(range(1, n + 1), 12))
        for m in ms2:
            p = tree.consistency(m)
            old = tree.root(m)
            row['consistency'].append({'m': m, 'old_root': old.hex(), 'proof': [h.hex() for h in p],
                                       'verifies': Y.verify_consistency(m, n, old, root, p)})
            if p:
                q = list(p)
                j = rng.randrange(len(q))
                q[j] = bytes([q[j][0] ^ 1]) + q[j][1:]
                row['mutants'].append({'kind': 'consistency', 'm': m, 'old_root': old.hex(), 'proof': [h.hex() for h in q],
                                       'verifies': Y.verify_consistency(m, n, old, root, q)})
        out.append(row)
    return out


# ------------------------------------------------------------------ Theorem 2
def pow2(n):
    """run_u33_pir.pow2 of U3, verbatim: the padded page count of the measured profile."""
    return 1 if n <= 1 else 2 ** math.ceil(math.log2(n))


def part_padding():
    rows = []
    for s in range(0, 600):
        rows.append({'s': s, 'pow2': pow2(s), 'pow2_int': 1 if s <= 1 else 1 << (s - 1).bit_length(),
                     'frame_bytes_bmax_4096': pow2(s) * 4096 + 64})
    return {'rows': rows, 'header_bytes': 64}


# ------------------------------------------------------------------ the epoch proposition
def trie_root(st, k, depth):
    """The canonical trie of the Lean model: a leaf hashes 0x03 ‖ value, a node 0x01 ‖ its k children."""
    def h(d, p):
        if d == 0:
            return hashlib.sha256(b'\x03' + bytes(st.get(tuple(p), b''))).digest()
        return hashlib.sha256(b'\x01' + b''.join(h(d - 1, p + [i]) for i in range(k))).digest()
    return h(depth, [])


def part_trie():
    rng = random.Random(3006)
    k, depth = 4, 3
    out = []
    for it in range(6):
        events = []
        for _ in range(rng.randint(20, 60)):
            key = [rng.randrange(k) for _ in range(depth)]
            events.append([key, [rng.randrange(256) for _ in range(rng.randint(0, 4))]])
        sched = {}
        for per in (1, 5, 1000):
            st, roots, dirty = {}, [], []
            for b in range(0, len(events), per):
                batch = events[b:b + per]
                changed = {tuple(e[0]) for e in batch}
                for key, v in batch:
                    st[tuple(key)] = v
                pre = {()} | {c[:j + 1] for c in changed for j in range(depth)}
                roots.append(trie_root(st, k, depth).hex())
                dirty.append(len(pre))
            sched[str(per)] = {'roots': roots, 'dirty': dirty}
        out.append({'k': k, 'depth': depth, 'events': events, 'schedules': sched})
    return out


def main():
    out = {'meta': {'tool': 'u5c_make_vectors.py', 'u1': 'u1_reductions / u1_search / u1_compiler (read-only)',
                    'u3': 'u3_crypto (read-only)'},
           'cnf': part_cnf(), 'vc': part_vc(), 'qsat': part_qsat(), 'dp': part_dp(), 'merkle': part_merkle(),
           'padding': part_padding(), 'trie': part_trie()}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(out, sort_keys=True, ensure_ascii=False, separators=(',', ':')) + '\n', encoding='utf-8',
                   newline='\n')
    print('cnf', len(out['cnf']), 'vc', len(out['vc']), 'qsat', len(out['qsat']), 'dp stores', len(out['dp']),
          'dp cases', sum(len(s['cases']) for s in out['dp']), 'merkle trees', len(out['merkle']), 'trie streams', len(out['trie']))


if __name__ == '__main__':
    main()
