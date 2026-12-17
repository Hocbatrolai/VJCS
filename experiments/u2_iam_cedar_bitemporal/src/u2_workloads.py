import sys; sys.dont_write_bytecode = True
r"""Request workloads of U2 for the XACML policy sets.

W1  the Milestone 1 / U1 workload: every attribute drawn independently, Zipf-like marginals
    taken from one column of the Amazon access log (u1_compiler.requests; unchanged).
W2  joint tuples: a request is one real row of the Amazon log (32,769 employees, nine
    attributes) carried into the attribute domains of the policy by a rank-preserving map.
    For a policy key K with W1 weights w_K over its domain and its Amazon column c(K), the
    value x of the row is sent to the domain value whose interval of the W1 distribution
    function contains the midpoint of the interval of x in the distribution function of the
    column (both ordered by decreasing frequency).  Hence
       * the marginal of every key follows the W1 marginal as closely as a step map allows,
       * every functional dependency between columns survives (a function of a function),
       * dependence between keys is that of the real employees (an empirical copula).
    Missing and two-valued bags are added exactly as in W1 (same probabilities).
W3  role-consistent requests for a policy tree: pick a rule, make the targets on its path
    true (and, with probability q, its condition), then fill the remaining attributes as in
    W1.  Subject role, action and resource section thus come from one real rule instead of
    three independent draws, which is what "a user with a role asks for something this role
    is about" means.  Generic over trees; used for GPMS, where W1 is 93.9 % NotApplicable.
"""
import bisect
import csv
import math
import random
from collections import Counter

import u2_common as K
from u2_common import T, F

C, XC, CE, WM = K.C, K.XC, K.CE, K.WM
COLS = {'access-subject': ['ROLE_TITLE', 'ROLE_DEPTNAME', 'ROLE_ROLLUP_2', 'ROLE_ROLLUP_1', 'ROLE_FAMILY_DESC', 'ROLE_CODE', 'MGR_ID'],
        'action': ['ROLE_FAMILY', 'ROLE_FAMILY_DESC'],
        'resource': ['RESOURCE', 'ROLE_ROLLUP_2', 'ROLE_DEPTNAME'],
        '': ['MGR_ID', 'ROLE_ROLLUP_1']}
_ROWS = None


def amazon_rows():
    """The 32,769 rows of the Amazon employee access log (sealed data set, read only)."""
    global _ROWS
    if _ROWS is None:
        with open(WM.AMAZON_CSV, newline='', encoding='utf-8') as fh:
            _ROWS = list(csv.DictReader(fh))
    return _ROWS


def add_ob_keys(tree, reqs, seed, p_miss):
    """Values for the keys only obligation expressions mention (same rule as u1_compiler.requests)."""
    if not tree.ob_keys:
        return reqs
    rng = random.Random(seed * 31 + 7)
    over = C.selector_overlaps(tree)
    for r in reqs:
        for k in tree.ob_keys:
            if rng.random() >= p_miss:
                r.bags[k] = (f'v{rng.randrange(3)}:{k.label()}'[:60],)
        for a, bs in over.items():
            more = tuple(v for b in bs for v in r.bags.get(b, ()))
            if more:
                r.bags[a] = r.bags.get(a, ()) + more
    return reqs


class W2:
    def __init__(self, tree, xi, seed=C.SEED):
        self.tree, self.xi, self.seed = tree, frozenset(xi), seed
        self.dom = WM.domains(tree)
        w = WM.value_weights(tree, self.dom, 'zipf', seed)
        rows = amazon_rows()
        col_cdf = {}
        for c in WM.AMAZON_COLUMNS:
            cnt = Counter(r[c] for r in rows)
            acc, m = 0.0, {}
            for val, n in sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0])):
                m[val] = (acc + n / 2) / len(rows)
                acc += n
            col_cdf[c] = m
        used = Counter()
        self.col, self.map = {}, {}
        for k in sorted(tree.keys):
            if not self.dom[k]:
                continue
            cat = WM._cat(k)
            cols = COLS.get(cat, COLS[''])
            c = self.col[k] = cols[used[cat] % len(cols)]
            used[cat] += 1
            order = sorted(range(len(self.dom[k])), key=lambda i: (-w[k][i], i))
            tot = sum(w[k]) or 1.0
            cdf, acc = [], 0.0
            for i in order:
                acc += w[k][i] / tot
                cdf.append(acc)
            vals = [self.dom[k][i] for i in order]
            self.map[k] = {x: vals[min(len(vals) - 1, bisect.bisect_right(cdf, mid))] for x, mid in col_cdf[c].items()}

    def requests(self, n, p_miss=C.MAIN_P, extra=True):
        rows, rng = amazon_rows(), random.Random(self.seed * 104729 + 2)
        out = []
        for _ in range(n):
            row, other = rng.choice(rows), rng.choice(rows)
            bags = {}
            for k, m in self.map.items():
                free = k in self.xi
                if not free and rng.random() < p_miss:
                    continue
                v = m[row[self.col[k]]]
                v2 = m[other[self.col[k]]]
                bags[k] = (v, v2) if (not free and v2 != v and rng.random() < p_miss / 2) else (v,)
            out.append(CE.Request(bags))
        return add_ob_keys(self.tree, out, self.seed, p_miss) if extra else out


def dependence(reqs, keys, pairs=40, seed=1):
    """Mean normalised mutual information over sampled key pairs, and distinct joint tuples."""
    rng = random.Random(seed)
    keys = [k for k in keys if len({r.bag(k) for r in reqs}) > 1]
    sample = [tuple(rng.sample(keys, 2)) for _ in range(pairs)] if len(keys) >= 2 else []
    nmi = []
    n = len(reqs)
    for a, b in sample:
        ca, cb, cab = Counter(r.bag(a) for r in reqs), Counter(r.bag(b) for r in reqs), Counter((r.bag(a), r.bag(b)) for r in reqs)
        h = lambda c: -sum(x / n * math.log2(x / n) for x in c.values())  # noqa: E731
        ha, hb = h(ca), h(cb)
        if min(ha, hb) > 0:
            nmi.append((ha + hb - h(cab)) / min(ha, hb))
    return {'mean_normalised_mutual_information': round(sum(nmi) / len(nmi), 4) if nmi else None, 'key_pairs': len(nmi),
            'distinct_requests': len({r.signature() for r in reqs})}


# ------------------------------------------------------------------ W3
class W3:
    def __init__(self, tree, xi, seed=C.SEED, q_cond=0.8, p_miss=C.MAIN_P):
        self.tree, self.xi, self.q, self.p_miss = tree, frozenset(xi), q_cond, p_miss
        self.rng = random.Random(seed * 15485863 + 3)
        self.dom = WM.domains(tree)
        self.w = WM.value_weights(tree, self.dom, 'zipf', seed)
        self.seed = seed
        self.parent = {c: nid for nid, n in tree.nodes.items() for c in getattr(n, 'children', ())}
        self.rules = sorted(nid for nid, n in tree.nodes.items() if isinstance(n, XC.RuleNode))
        self.pred = [a.element_predicate() for a in tree.atoms]

    def _pick(self, k, ok):
        vals = [v for v in self.dom.get(k, ()) if ok(v)]
        return self.rng.choice(vals) if vals else None

    def _atom(self, a, bags, want):
        k = a.keys[0]
        p = self.pred[a.aid]
        if a.kind == 'any_of_any':
            k1 = a.keys[1]
            if want:
                v = (bags.get(k) or bags.get(k1) or ('u1',))[0]
                bags.setdefault(k, (v,))
                bags.setdefault(k1, (v,))
            else:
                bags.setdefault(k, ('u1',))
                bags.setdefault(k1, ('u2',))
            return
        if a.kind in ('cmp1', 'bool1'):
            if k not in bags:
                v = self._pick(k, lambda x: bool(p(x)) == want)
                if v is None and a.kind == 'bool1':
                    v = want
                if v is not None:
                    bags[k] = (v,)
            return
        cur = bags.get(k, ())
        if want:
            if any(p(x) for x in cur):
                return
            v = a.consts[0] if (a.kind in ('is_in', 'member') or a.fn in XC.EQUALITY) else self._pick(k, p)
            if v is None:
                return
            if not cur:
                bags[k] = (v,)
            elif k not in self.xi:
                bags[k] = cur + (v,)                   # a bag may satisfy two matches at once
        elif not cur:
            v = self._pick(k, lambda x: not p(x))
            if v is not None:
                bags[k] = (v,)

    def _sat(self, f, bags, want=True):
        if f is None or f[0] == 'T':
            return
        tag = f[0]
        if tag == 'A':
            self._atom(self.tree.atoms[f[1]], bags, want)
        elif tag == 'not':
            self._sat(f[1], bags, not want)
        elif (tag == 'and') == want:
            for p in f[2]:
                self._sat(p, bags, want)
        else:
            self._sat(self.rng.choice(f[2]), bags, want)

    def request(self):
        rng, tree = self.rng, self.tree
        rid = rng.choice(self.rules)
        chain, nid = [], rid
        while nid is not None:
            chain.append(nid)
            nid = self.parent.get(nid)
        bags = {}
        for nid in reversed(chain):
            self._sat(tree.nodes[nid].target, bags)
        rule = tree.nodes[rid]
        if rule.condition is not None and rng.random() < self.q:
            self._sat(rule.condition, bags)
        for k in tree.keys:
            if k in bags or not self.dom[k]:
                continue
            if k not in self.xi and rng.random() < self.p_miss:
                continue
            bags[k] = (rng.choices(self.dom[k], weights=self.w[k])[0],)
        return CE.Request(bags)

    def requests(self, n, extra=True):
        out = [self.request() for _ in range(n)]
        return add_ob_keys(self.tree, out, self.seed, self.p_miss) if extra else out


# ------------------------------------------------------------------ measurement
ONLINE = ('B0', 'S0', 'S1', 'S1D', 'S2')


def measure(tree, sem, e, reqs, offline=True, opt=True, check=True):
    """Per-request page counts of the online provers (and CERT*, OPT), decisions checked
    against the tree-level reference semantics.  Returns (rows, summary)."""
    S = K.S
    rows, decs, wrong = [], Counter(), 0
    for r in reqs:
        runs = {'B0': S.run_b0(e, r)}
        d = None
        for s in ONLINE[1:]:
            dd, _, run, _ = S.prove(e, r, s)
            assert d in (None, dd)
            d, runs[s] = dd, run
        if check:
            wrong += d != C.decide(tree, sem, r, e.ob)
        decs[K.A.PHI[d]] += 1
        row = {s: run.pages for s, run in runs.items()}
        row['bytes_S1'] = runs['S1'].footprint()['bytes']
        row['rounds_S2'] = runs['S2'].rounds
        if offline:
            best = min((S.shrink(e, r, runs[s].cut.opened, runs[s].read, d) for s in ('S1', 'S1D')),
                       key=lambda oq: len(oq[0]) + len(oq[1]))
            row['CERT*'] = len(best[0]) + len(best[1])
            if opt:
                cand = sorted(set().union(*(set(runs[s].read) for s in ('B0', 'S0', 'S1', 'S1D'))))
                o = S.optimal_cut(e, r, row['CERT*'], cand if len(e.free) > 8 else None)
                row['OPT'] = row['CERT*'] if o[1] is None else o[0]
        rows.append(row)
    n = len(rows)
    cols = [c for c in ('B0', 'S0', 'S1', 'S1D', 'S2', 'CERT*', 'OPT') if c in rows[0]]
    summ = {'requests': n, 'decisions': dict(decs), 'wrong_decisions': wrong,
            'mean_pages': {c: round(sum(x[c] for x in rows) / n, 3) for c in cols},
            'mean_bytes_S1': round(sum(x['bytes_S1'] for x in rows) / n, 1),
            'mean_rounds_S2': round(sum(x['rounds_S2'] for x in rows) / n, 3)}
    return rows, summ


def s1h(rows_calib, rows_eval):
    """The manifest bit: S1D if it used fewer pages than S1 on the calibration rows.  Returns
    the bit and the mean pages of S1, S1D, S1H and the better of the two on the evaluation rows."""
    use_d = sum(x['S1D'] for x in rows_calib) < sum(x['S1'] for x in rows_calib)
    n = max(1, len(rows_eval))
    m1, md = sum(x['S1'] for x in rows_eval) / n, sum(x['S1D'] for x in rows_eval) / n
    mh = md if use_d else m1
    return {'bit_S1D': bool(use_d), 'S1': round(m1, 3), 'S1D': round(md, 3), 'S1H': round(mh, 3),
            'best': round(min(m1, md), 3), 'S1H_is_best': abs(mh - min(m1, md)) < 1e-9,
            'regret_pages': round(mh - min(m1, md), 3)}
