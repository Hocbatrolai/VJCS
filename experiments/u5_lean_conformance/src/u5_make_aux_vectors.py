import sys; sys.dont_write_bytecode = True
r"""U5 auxiliary vectors for the Lean executable `u5_golden_check`.

The golden vectors of U1 store the Theorem 7 cases and the two counterexample policies as
XML only.  The Lean checker works on pages, so this script compiles them with the U1
compiler (imported READ-ONLY; work files go to 05_u5_lean_core/work/aux) and stores the
pages next to independent reference answers:

  theorem7_stores  pages and manifest of every case of `theorem7` (the rows are in the golden file)
  prop6_cex        pages of the two policies of `proposition6.counterexample_item2`
  theorem4         random stores with sample cuts: V(C), E(C) by enumeration, bag_free, key_read_once
  rule_l           cuts with the answer of the U1 obligation test (u1_algebra.Cut) and of the
                   rule-L test of U3 (u3_obl.CutL), on the fixed cases and on random stores
  closure          closure-bag vectors (prefix tokens of the PX key; ancestors of a hierarchy)
  tier             scripted batch traces with round trips per number of inlined levels

Everything is deterministic (fixed seeds, sorted keys).
Output: results/u5_aux_vectors.json
Run:    python -I -B -X utf8 src/u5_make_aux_vectors.py
"""
import json
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent
U5 = HERE.parent
PROJECT = U5.parent
U1 = PROJECT / '01_u1_theory_compiler'
U3 = PROJECT / '03_u3_systems'
WORK = U5 / 'work' / 'aux'
OUT = U5 / 'results' / 'u5_aux_vectors.json'
sys.path.insert(0, str(U1 / 'src'))
sys.path.insert(1, str(U3 / 'src'))

import u1_algebra as A  # noqa: E402
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
import u1_cases as K  # noqa: E402
import u1_xml as X  # noqa: E402
import u3_obl as O  # noqa: E402
from u1_algebra import NA, P, D  # noqa: E402

assert U5 in WORK.parents


def bags(req):
    return {C.key_id(k): [A.enc(v) for v in b] for k, b in sorted(req.bags.items(), key=lambda kv: C.key_id(kv[0]))}


def inst(xs):
    return [[k, i, [list(p) for p in a]] for k, i, a in xs]


def store_of(e):
    return {'manifest': e.manifest(), 'pages': {pid: e.raw[pid].decode('utf-8') for pid in sorted(e.pages)}}


def part_theorem7():
    out = {}
    for nm, (xml, _reqs) in K.cases().items():
        tree, _ = C.compile_xml(xml, 'u5_case_' + nm, WORK)
        e = C.Engine(tree, (), 2, 'ii')
        out[nm] = store_of(e)
    return out


def part_prop6():
    km, ka = X.key('s', 'missing'), X.key('s', 'a')
    out = {}
    for alg in ('PO', 'DUP'):
        xml = X.doc(X.pset('s', alg, [X.policy('p', 'FA', [X.rule('r', 'P', tgt=X.target([[X.match(ka, 'x')]]))])],
                           tgt=X.target([[X.match(km, 'm', True)]])))
        tree, _ = C.compile_xml(xml, 'u5_p6_' + alg, WORK)
        e = C.Engine(tree, (), 2, 'ii')
        req = C.Request({ka: ('a',)})
        cut = S.make_cut(e, req, set(e.pages), [e.kidx[ka]])
        st = store_of(e)
        st.update({'request': bags(req), 'read_keys': [C.key_id(ka)], 'opened': sorted(e.pages),
                   'V': sorted(cut.values()), 'standard_value': C.decide(tree, C.CE.Semantics(tree), req)})
        out[alg] = st
    return out


def random_opened(e, rng, p):
    opened, todo = set(), [e.root]
    while todo:
        s = todo.pop()
        if rng.random() < p:
            opened.add(s.child)
            todo += e.pages[s.child].slots
    return opened


def part_theorem4():
    """Same layout as the `theorem1` section of the golden file, on other stores (k = 2 and 4)."""
    rng = random.Random(20261213)
    out = []
    for it in range(24):
        xml, keys = X.random_policy(rng, depth=rng.choice((1, 2)), width=rng.choice((3, 4)), n_keys=3)
        tree, _ = C.compile_xml(xml, f'u5_t4_{it}', WORK)
        sem = C.CE.Semantics(tree)
        k = (2, 4)[it % 2]
        e = C.Engine(tree, (), k, 'ii')
        dom = {key: ['a', 'b', 'c', 'z'] for key in list(tree.keys) + list(tree.ob_keys)}
        store = {'fan_out': k, 'mode': 'ii', 'manifest': e.manifest(),
                 'pages': {pid: e.raw[pid].decode('utf-8') for pid in sorted(e.pages)}, 'cuts': []}
        for r in X.random_requests(rng, keys, 3):
            d = C.decide(tree, sem, r)
            for _ in range(5):
                opened = random_opened(e, rng, 0.65)
                read = [i for i in e.free if rng.random() < 0.5]
                cut = S.make_cut(e, r, opened, read)
                status, exact, occ = S.exact_set(e, r, opened, read, dom)
                store['cuts'].append({
                    'request': bags(r), 'opened': sorted(opened), 'read_keys': [e.kid[i] for i in read],
                    'V': sorted(cut.values()), 'E': sorted(exact), 'E_status': status, 'standard_value': d,
                    'key_read_once': S.key_read_once(occ), 'bag_free': S.bag_free(e, occ, dom)})
        out.append(store)
    return out


def ob_answer(e, req, opened, read, d, mode, rule_l):
    cut = S.make_cut(e, req, opened, read)
    if rule_l:
        O.use_rule_l(cut)
    obs, hint = cut.obligations(d, mode)
    return None if hint is not None else inst(obs)


def rule_l_records(e, store_ref, reqs, rng, n_random):
    recs = []
    for r in reqs:
        for mode in ('first', 'fc', 'all'):
            d, obs, run, _ = S.prove(e, r, 'S1', mode)
            if d not in (P, D):
                continue
            cuts = [(set(run.cut.opened), list(run.read))]
            for _ in range(n_random):
                cuts.append((random_opened(e, rng, 0.8), [i for i in e.free if rng.random() < 0.7]))
            cuts.append((set(e.pages), list(e.free)))
            for opened, read in cuts:
                cut = S.make_cut(e, r, opened, read)
                if cut.values() != {d}:
                    continue
                recs.append({'store': store_ref, 'request': bags(r), 'mode': mode, 'opened': sorted(opened),
                             'read_keys': [e.kid[i] for i in read], 'decision': d,
                             'u1': ob_answer(e, r, opened, read, d, mode, False),
                             'rule_l': ob_answer(e, r, opened, read, d, mode, True)})
    return recs


def part_rule_l():
    rng = random.Random(20261214)
    stores, recs = [], []
    for nm, (xml, reqs) in K.cases().items():
        tree, _ = C.compile_xml(xml, 'u5_case_' + nm, WORK)
        e = C.Engine(tree, (), 2, 'ii')
        recs += rule_l_records(e, 'case:' + nm, reqs, rng, 2)
    for it in range(60):
        # few expressions: many subtrees have a hasOb bit 0, which is where rule L differs from the U1 test
        xml, keys = X.random_policy(rng, depth=rng.choice((1, 2, 2)), width=rng.choice((3, 4, 5)), n_keys=3,
                                    p_ob=rng.choice((0.1, 0.2, 0.35, 0.6)))
        tree, _ = C.compile_xml(xml, f'u5_rl_{it}', WORK)
        k = (2, 2, 4)[it % 3]
        e = C.Engine(tree, (), k, 'ii')
        st = store_of(e)
        st['fan_out'] = k
        stores.append(st)
        recs += rule_l_records(e, len(stores) - 1, X.random_requests(rng, keys, 4), rng, 8)
    return {'stores': stores, 'records': recs}


# ------------------------------------------------------------------ closure bags (Lemma U2.1)
def px_bag(x):
    """Tokens of the PX key (WIRE_SPEC section 5): '=x' and '^p' for every prefix p of x."""
    return ['=' + x] + ['^' + x[:i] for i in range(len(x) + 1)]


def tok_matches(t, x):
    return x == t[1:] if t[0] == '=' else x.startswith(t[1:])


def part_closure():
    rng = random.Random(20261215)
    alphabet = 'ab:*sđ3'
    words = [''.join(rng.choice(alphabet) for _ in range(rng.randint(0, 7))) for _ in range(60)]
    px = []
    for x in words:
        pats = []
        for _ in range(rng.randint(1, 4)):
            base = rng.choice(words + [x, x])
            cutlen = rng.randint(0, len(base))
            pats.append(('^' + base[:cutlen]) if rng.random() < 0.7 else ('=' + base))
        cap = rng.randint(0, 3)
        coarse = [t if t[0] == '=' else '^' + t[1:1 + cap] for t in pats]
        px.append({'x': x, 'bag': px_bag(x), 'patterns': pats,
                   'some_pattern_matches': any(tok_matches(t, x) for t in pats),
                   'coarse_patterns': coarse, 'some_coarse_pattern_matches': any(tok_matches(t, x) for t in coarse)})
    anc = []
    for _ in range(30):
        n = rng.randint(3, 9)
        parents = {str(i): sorted({str(rng.randrange(i)) for _ in range(rng.randint(0, 2))}) if i else []
                   for i in range(n)}                     # parents have smaller numbers: a DAG

        def up(x):
            seen, todo = {x}, [x]
            while todo:
                for p in parents[todo.pop()]:
                    if p not in seen:
                        seen.add(p)
                        todo.append(p)
            return seen

        for _ in range(3):
            x = str(rng.randrange(n))
            groups = sorted({str(rng.randrange(n)) for _ in range(rng.randint(1, 3))})
            anc.append({'parents': parents, 'depth_bound': n, 'x': x, 'ancestors': sorted(up(x), key=int),
                        'groups': groups, 'in_some_group': any(g in up(x) for g in groups)})
    return {'px': px, 'ancestors': anc}


# ------------------------------------------------------------------ tier law
def part_tier():
    rng = random.Random(20261216)
    out = []
    for _ in range(60):
        n = rng.randint(3, 14)
        depth = rng.randint(1, 5)
        level = [0] + [rng.randint(1, depth) for _ in range(n - 1)]
        batches = [sorted(rng.sample(range(n), rng.randint(1, min(4, n)))) for _ in range(rng.randint(0, 7))]
        rts = []
        for L in range(depth + 3):
            cache = {i for i in range(n) if level[i] < L}
            rt = 0
            for b in batches:                               # the run of the enforcement point
                if any(i not in cache for i in b):
                    rt += 1                                 # one network round trip for this batch
            rts.append(rt)
        deepest = [max(level[i] for i in b) for b in batches]
        out.append({'level': level, 'batches': batches, 'round_trips_by_L': rts,
                    'profile': [sum(1 for x in deepest if x == l) for l in range(depth + 3)]})
    return out


def build():
    return {'meta': {'what': 'U5 auxiliary vectors', 'compiler': '01_u1_theory_compiler/src (read-only)',
                     'rule_l': '03_u3_systems/src/u3_obl.py (read-only)'},
            'theorem7_stores': part_theorem7(), 'prop6_cex': part_prop6(), 'theorem4': part_theorem4(),
            'rule_l': part_rule_l(), 'closure': part_closure(), 'tier': part_tier()}


def main():
    doc = build()
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else OUT
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(doc, ensure_ascii=False, indent=1, sort_keys=False), encoding='utf-8', newline='\n')
    rl = doc['rule_l']['records']
    print('aux vectors:', out.name, out.stat().st_size, 'bytes')
    print(' theorem7 stores', len(doc['theorem7_stores']), '| theorem4 stores', len(doc['theorem4']), 'cuts',
          sum(len(s['cuts']) for s in doc['theorem4']), '| rule L records', len(rl),
          'U1 fails / L succeeds', sum(1 for r in rl if r['u1'] is None and r['rule_l'] is not None),
          '| closure', len(doc['closure']['px']), '+', len(doc['closure']['ancestors']), '| tier', len(doc['tier']))
    print(' theorem4: bag_free', sum(1 for s in doc['theorem4'] for c in s['cuts'] if c['bag_free']),
          'E != V', sum(1 for s in doc['theorem4'] for c in s['cuts'] if c['E'] != c['V']),
          'bag_free and E != V', sum(1 for s in doc['theorem4'] for c in s['cuts'] if c['bag_free'] and c['E'] != c['V']))


if __name__ == '__main__':
    main()
