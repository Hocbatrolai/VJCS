import sys; sys.dont_write_bytecode = True
r"""U1 provers, optimal cuts and exactness tests.

Online provers (no hindsight; every one stops by the same test V(C) = {d}, so Theorem 1
carries soundness whatever they select):

  S0   Select of the paper (Milestone 1), ported to the page-level evaluator;
  S1   constraint-first: before a sealed slot is opened, read an unread key its header constrains;
  S1D  S1 with a decision-first root: the root page is opened before any header key is read;
  S2   batched: one round fetches the whole ambiguous frontier;
  doc=True  document-order pick at DO / PO vertices (the witness the 'first' obligation
            semantics needs is then found on the way).

Offline (a prover that holds the whole store, Profile V):

  shrink        greedy deletion: an inclusion-minimal sub-cut, polynomial time;
  optimal_cut   OPT-abs: the tree dynamic programme for a fixed key set (Theorem 3(c)),
                minimised over key subsets;
  lower_bound   LB = fewest index pages when every key is known + fewest support keys that
                fix the decision semantically.

Exactness: exact_test enumerates completions of a cut; key_read_once is the U0 condition,
bag_free the sharper one of Theorem 4 (atom-level read-once plus private witnesses).
"""
import itertools
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import u1_algebra as A  # noqa: E402
import u1_compiler as C  # noqa: E402
from u1_algebra import NA, P, D, T, F, U, ALGS  # noqa: E402

SUBSET_CAP, PRODUCT_CAP = 4096, 60000


class Run:
    """One request against one engine: the growing cut and the order of its pages."""
    __slots__ = ('e', 'req', 'cut', 'read', 'trace', 'rounds')

    def __init__(self, e, req):
        self.e, self.req, self.cut = e, req, e.cut(req)
        self.read, self.trace, self.rounds = [], [], 0

    def read_key(self, i):
        if self.cut.read(i, self.e.bag(self.req, i)):
            self.read.append(i)
            self.trace.append(('S', i))
            return True
        return False

    def open(self, pid):
        if self.cut.open(pid):
            self.trace.append(('N', pid))
            return True
        return False

    def do(self, act):
        return self.open(act[1].child) if act[0] == 'open' else self.read_key(act[1])

    @property
    def pages(self):
        return len(self.cut.opened) + len(self.read)

    def footprint(self):
        pol, total = self.e.cert_bytes(self.cut, self.req, self.read)
        return {'pages': self.pages, 'index': len(self.cut.opened), 'support': len(self.read),
                'policy_bytes': pol, 'bytes': total, 'padded_bytes': self.e.padded_bytes(self.pages)}


# ------------------------------------------------------------------ Select
def next_key(cut, f):
    """First unread key of the first undecided part of a formula, in document order."""
    if f is None or f[0] == 'T':
        return None
    tag = f[0]
    if tag == 'A':
        for k in f[1].keys:
            if k not in cut.known:
                return k
        return None
    if tag == 'not':
        return next_key(cut, f[1])
    if len(cut.fset(f)) == 1:
        return None
    for p in f[1]:
        if len(cut.fset(p)) > 1:
            k = next_key(cut, p)
            if k is not None:
                return k
    return None


def f5_key(cut, pg):
    for d in (P, D):
        st = cut.f5_status(pg, d)
        if isinstance(st, int):
            return st
    return None


def pick(alg, sets, doc=False):
    if alg.name == 'FA':
        for i, s in enumerate(sets):
            if s != {NA}:
                return i if len(s) > 1 else None
        return None
    cands = [i for i, s in enumerate(sets) if len(s) > 1]
    if not cands:
        return None
    if alg.name == 'OOA' or doc:
        return cands[0]
    return max(cands, key=lambda i: (max(alg.rank(x) for x in sets[i]), -i))


def select(run, s, palg, doc=False):
    """Next action below slot s: ('open', slot) | ('read', key index) | None."""
    cut = run.cut
    if s.child not in cut.opened:
        return 'open', s
    pg = cut.pages[s.child]
    if pg.kind == 'r':
        k = None
        tvs = cut.fset(pg.target)
        if len(tvs) > 1:
            cvs = cut.fset(pg.cond) if pg.cond is not None else (None,)
            if len({frozenset(A.rule_value(t, c, pg.effect) for c in cvs) for t in tvs}) > 1:
                k = next_key(cut, pg.target)
        if k is None:
            k = next_key(cut, pg.cond)
        if k is None:
            k = f5_key(cut, pg)
        if k is None:
            k = next_key(cut, pg.target)
        return None if k is None else ('read', k)
    alg = ALGS[pg.alg]
    sets = [cut.slot_set(x, pg.alg) for x in pg.slots]
    if pg.kind == 'p':
        tvs = cut.fset(pg.target)
        if len(tvs) > 1:
            k = None
            if palg == 'OOA':
                k = next_key(cut, pg.target)
            else:
                cset = frozenset(alg.final(x) for x in A.fold_sets(alg, sets))
                if len({frozenset(A.table7(t, c) for c in cset) for t in tvs}) > 1:
                    k = next_key(cut, pg.target)
            if k is not None:
                return 'read', k
    i = pick(alg, sets, doc)
    if i is not None:
        r = select(run, pg.slots[i], pg.alg, doc)
        if r is not None:
            return r
    if pg.kind == 'p':
        k = f5_key(cut, pg)
        if k is None:
            k = next_key(cut, pg.target)
        if k is not None:
            return 'read', k
    for j, x in enumerate(pg.slots):
        if j != i and len(sets[j]) > 1:
            r = select(run, x, pg.alg, doc)
            if r is not None:
                return r
    return None


def any_progress(run, s):
    cut = run.cut
    if s.child not in cut.opened:
        return 'open', s
    pg = cut.pages[s.child]
    for k in sorted(pg.keys):
        if k not in cut.known:
            return 'read', k
    for x in pg.slots:
        r = any_progress(run, x)
        if r is not None:
            return r
    return None


def _constraint_first(run, act, root_first=False):
    if act[0] == 'open' and not (root_first and act[1] is run.e.root):
        for k in act[1].con_keys():
            if k not in run.cut.known:
                return 'read', k
    return act


def _frontier(run, s, palg, acts, doc):
    cut = run.cut
    if s.child not in cut.opened:
        ks = [k for k in s.con_keys() if k not in cut.known]
        acts.update(('read', k) for k in ks) if ks else acts.add(('open', s))
        return
    pg = cut.pages[s.child]
    if pg.kind == 'r':
        a = select(run, s, palg, doc)
        if a is not None:
            acts.add(a)
        return
    if pg.kind == 'p' and len(cut.fset(pg.target)) > 1:
        k = next_key(cut, pg.target)
        if k is not None:
            acts.add(('read', k))
    alg = ALGS[pg.alg]
    for x in pg.slots:
        ss = cut.slot_set(x, pg.alg)
        if len(ss) > 1:
            _frontier(run, x, pg.alg, acts, doc)
        if alg.name == 'FA' and alg.unit not in ss:
            break                    # later slots of a first-applicable list cannot matter yet


def decide(run, strategy='S1', doc=False, max_steps=200000):
    """Grow the cut until V(C) is a singleton; returns the decision."""
    cut, root = run.cut, run.e.root
    for _ in range(max_steps):
        vs = cut.values()
        if len(vs) == 1:
            return next(iter(vs))
        if strategy == 'S2':
            acts = set()
            _frontier(run, root, None, acts, doc)
            if not acts:
                acts = {select(run, root, None, doc)}
            run.rounds += 1
            for act in sorted(acts, key=lambda a: (a[0], a[1] if a[0] == 'read' else a[1].child)):
                run.do(act)
            continue
        act = select(run, root, None, doc)
        if act is None:
            raise RuntimeError('no progress possible: the abstract evaluator is inconsistent')
        if strategy != 'S0':
            act = _constraint_first(run, act, strategy == 'S1D')
        run.do(act)
        run.rounds += 1
    raise RuntimeError('step budget exhausted')


def settle_obligations(run, d, mode, strategy='S1', bits=True, doc=False):
    """Grow the cut until the obligations of decision d are fixed; returns them."""
    cut = run.cut
    if d not in (P, D):
        return []
    while True:
        obs, hint = cut.obligations(d, mode, bits)
        if hint is None:
            return obs
        if hint[0] == 'refine':
            act = select(run, hint[1], hint[2], doc) or any_progress(run, hint[1])
            if act is None:
                raise RuntimeError('obligations cannot be fixed')
        else:
            act = hint
        if strategy != 'S0':
            act = _constraint_first(run, act)
        if not run.do(act):
            raise RuntimeError('no progress while fixing obligations')
        run.rounds += 1


def prove(e, req, strategy='S1', ob_mode=None, bits=True, doc=False):
    """(decision, obligations or None, run, pages when the decision was fixed)."""
    run = Run(e, req)
    d = decide(run, strategy, doc)
    at_decision = run.pages
    obs = settle_obligations(run, d, ob_mode, strategy, bits, doc) if ob_mode else None
    return d, obs, run, at_decision


def run_b0(e, req):
    """Exhaustive baseline: every header-compatible page (header checks use the request
    attributes only), every key those pages mention."""
    run = Run(e, req)
    cut, xi = run.cut, set(e.xi_idx)

    def bad(cons):
        return any(k in xi and cut.known.get(k) and vals.isdisjoint(cut.known[k]) for k, vals in cons)

    def visit(s):
        if bad(s.own) or (s.lift and bad(s.lift) and len(s.lmask) == 1):
            return
        run.open(s.child)
        pg = e.pages[s.child]
        if pg.kind != 's':
            for a in A.formula_atoms(pg.target):
                for k in a.keys:
                    run.read_key(k)
            if cut.fset(pg.target) == {F}:
                return
            if pg.kind == 'r' and cut.fset(pg.target) == {T}:
                for a in A.formula_atoms(pg.cond):
                    for k in a.keys:
                        run.read_key(k)
            for o in pg.obs:
                for _, x in o[3]:
                    if x[0] == '1' or (x[0] == 'd' and x[2]):
                        run.read_key(x[1])
        for x in pg.slots:
            visit(x)

    visit(e.root)
    return run


def b0_levels(run):
    """Round trips of B0 fetching one index level per batch, plus one for support pages."""
    lv = 1 + max((run.e.depth[p] for p in run.cut.opened), default=-1)
    return lv + (1 if run.read else 0)


# ------------------------------------------------------------------ cuts as data, shrinking
def make_cut(e, req, opened, read):
    cut = e.cut(req)
    cut.opened = set(opened)
    for i in read:
        cut.known[i] = e.bag(req, i)
    return cut


def holds(e, req, opened, read, d, ob_mode=None, obs=None, bits=True):
    """Is (opened, read) a certificate of decision d (and of the obligations obs)?"""
    cut = make_cut(e, req, opened, read)
    if cut.values() != {d}:
        return False
    if ob_mode and d in (P, D):
        o, hint = cut.obligations(d, ob_mode, bits)
        return hint is None and o == obs
    return True


def shrink(e, req, opened, read, d, ob_mode=None, obs=None, bits=True):
    """Greedy deletion in two orders; returns the smaller inclusion-minimal (opened, read).
    V(C) only grows when a page leaves the cut, so one pass per order suffices."""
    def ok(o, r):
        return holds(e, req, o, r, d, ob_mode, obs, bits)

    def drop_keys(o, r):
        for i in list(reversed(r)):
            t = [x for x in r if x != i]
            if ok(o, t):
                r = t
        return o, r

    def drop_pages(o, r):
        o = set(o)
        for pid in sorted(o, key=lambda p: -e.depth[p]):
            if any(s.child in o for s in e.pages[pid].slots):
                continue
            if ok(o - {pid}, r):
                o.discard(pid)
        return o, r

    a = drop_pages(*drop_keys(set(opened), list(read)))
    b = drop_keys(*drop_pages(set(opened), list(read)))
    return a if len(a[0]) + len(a[1]) <= len(b[0]) + len(b[1]) else b


# ------------------------------------------------------------------ OPT-abs (tree programme)
def _add(opts, s, c, w):
    if c < opts.get(s, (1 << 30,))[0]:
        opts[s] = (c, w)


def _prune(opts):
    kept = []
    for s, cw in sorted(opts.items(), key=lambda kv: (kv[1][0], len(kv[0]))):
        if not any(s2 <= s and c2[0] <= cw[0] for s2, c2 in kept):
            kept.append((s, cw))
    return dict(kept)


def _dp(e, cut, s, palg):
    """{contribution set of slot s: (fewest opened pages below and at s, those pages)}."""
    if cut.violated(s.own):
        return {frozenset({NA if palg is None else ALGS[palg].unit}): (0, ())}
    lv = bool(s.lift) and cut.violated(s.lift)
    opts = {(s.lmask if lv else s.mask): (0, ())}
    if lv and cut.naive:
        return opts
    pg = e.pages[s.child]
    if pg.kind == 'r':
        _add(opts, A.contribution(cut.page_info(pg), palg, 'r'), 1, (s.child,))
        return _prune(opts)
    alg = ALGS[pg.alg]
    cur = {frozenset({alg.unit}): (0, ())}
    for x in pg.slots:
        nxt = {}
        m = _dp(e, cut, x, pg.alg)
        for s1, (c1, w1) in cur.items():
            for s2, (c2, w2) in m.items():
                _add(nxt, frozenset(alg.op(a, b) for a in s1 for b in s2), c1 + c2, w1 + w2)
        cur = _prune(nxt)
    for states, (c, w) in cur.items():
        _add(opts, A.contribution(cut.page_info(pg, [states]), palg, pg.kind), c + 1, w + (s.child,))
    return _prune(opts)


def min_index_pages(e, req, read):
    """Fewest opened index pages that fix the value once the keys in `read` are known:
    (count, pages, decision), or None when no cut over these keys is decided."""
    cut = make_cut(e, req, (), read)
    best = None
    for s, (c, w) in _dp(e, cut, e.root, None).items():
        if len(s) == 1 and (best is None or c < best[0]):
            best = (c, w, next(iter(s)))
    return best


def optimal_cut(e, req, upper=None, candidates=None):
    """OPT-abs: (pages, opened, read).  Exact over every key subset, or over the subsets of
    `candidates` (then an upper bound on OPT-abs).  `upper` bounds the search from above."""
    free = list(e.free if candidates is None else candidates)
    best = (len(e.pages) + len(free) + 1 if upper is None else upper + 1, None, None)
    for size in range(len(free) + 1):
        if size >= best[0]:
            break
        for q in itertools.combinations(free, size):
            r = min_index_pages(e, req, q)
            if r is not None and size + r[0] < best[0]:
                best = (size + r[0], set(r[1]), list(q))
    return best


def lower_bound(e, sem, req, d, dom, vary=None):
    """(index part, support part).  Index: fewest opened pages when every key is known.
    Support: fewest keys whose actual bags fix the decision over all single-valued or
    empty bags of the other keys in `vary` (default: every free policy key)."""
    lbp = min_index_pages(e, req, e.free)[0]
    tree = e.tree
    free = [e.keys[i] for i in (e.free if vary is None else vary) if e.keys[i] in dom]
    for size in range(len(free) + 1):
        for q in itertools.combinations(free, size):
            rest = [k for k in free if k not in q]
            fixed = True
            for assign in itertools.product(*[[()] + [(v,) for v in dom[k]] for k in rest]):
                bags = dict(req.bags)
                for k, b in zip(rest, assign):
                    if b:
                        bags[k] = b
                    else:
                        bags.pop(k, None)
                if C.decide(tree, sem, C.Request(bags), e.ob) != d:
                    fixed = False
                    break
            if fixed:
                return lbp, size
    return lbp, len(free)


# ------------------------------------------------------------------ exactness (Theorem 4)
def occurrences(e, cut):
    """Occurrences of unread keys the value of the cut can depend on:
    ('atom', page, Atom) and ('f5', page, form) in opened pages, ('sealed', slot, S) for
    header constraints of sealed slots.  A constraint of an opened slot is implied by the
    atoms and the sealed constraints below it and is not a separate occurrence."""
    occ = {}

    def add(k, x):
        if k not in cut.known:
            occ.setdefault(k, []).append(x)

    holders = [e.root]
    for pid in sorted(cut.opened):
        pg = e.pages[pid]
        for a in A.formula_atoms(pg.target) + A.formula_atoms(pg.cond):
            for k in a.keys:
                add(k, ('atom', pid, a))
        for o in pg.obs:
            for _, x in o[3]:
                if x[0] == '1' or (x[0] == 'd' and x[2]):
                    add(x[1], ('f5', pid, x[0]))
        holders += pg.slots
    for s in holders:
        if s.child not in cut.opened:
            for k, vals in s.own + s.lift:
                add(k, ('sealed', s, vals))
    return occ


def element_pred(a):
    """p with: atom true iff some element of the bag satisfies p (None for any-of-any)."""
    c = a.consts
    if a.kind == 'match':
        f = A.PRED[a.fn]
        return lambda x: bool(f(c[0], x))
    if a.kind == 'cmp1':
        f = A.PRED[a.fn]
        return (lambda x: bool(f(c[0], x))) if a.cf else (lambda x: bool(f(x, c[0])))
    if a.kind == 'is_in':
        return lambda x: x == c[0]
    if a.kind == 'member':
        return lambda x: x in c
    if a.kind == 'bool1':
        return lambda x: x is True
    return None


def key_domain(e, dom, i):
    return list(dom.get(e.keys[i], ())) or ['o1', 'o2']


def _rep_bags(occs, values):
    preds, sets, pair, single = [], [], False, False
    for o in occs:
        if o[0] == 'atom':
            p = element_pred(o[2])
            if p is None:
                pair = True
            else:
                preds.append(p)
                single |= o[2].kind in ('cmp1', 'bool1')
        elif o[0] == 'f5':
            single = True
        else:
            sets.append(o[2])
    groups = {}
    for v in values:
        sig = (v,) if pair else tuple(p(v) for p in preds) + tuple(v in s for s in sets)
        groups.setdefault(sig, v)
    reps = list(groups.values())
    approx = (1 << len(reps)) > SUBSET_CAP
    bags = [()]
    for r in range(1, (2 if approx else len(reps)) + 1):
        bags += [tuple(c) for c in itertools.combinations(reps, r)]
    if single:
        bags += [(v, v) for v in reps]
    return bags, approx


def exact_set(e, req, opened, read, dom, stop_at=7, cap=PRODUCT_CAP):
    """E(C) by enumeration of the bags of the unread keys: (status, values, occurrences).
    status 'exact' | 'approx' (some key had too many value regions: bags of at most two)
    | 'capped' (more than cap completions; values is then a subset of E(C)).
    Enumeration ends early once stop_at distinct values were seen."""
    base = make_cut(e, req, opened, read)
    occ = occurrences(e, base)
    keys = sorted(occ)
    reps, approx, total = [], False, 1
    for k in keys:
        b, ap = _rep_bags(occ[k], key_domain(e, dom, k))
        approx |= ap
        reps.append(b)
        total *= len(b)
    seen = set()
    known0 = {i: e.bag(req, i) for i in range(len(e.keys))}
    actual = tuple(known0[k] for k in keys)
    for assign in itertools.chain([actual], itertools.islice(itertools.product(*reps), cap)):
        cut = A.Cut(e.pages, e.root, base.naive)
        cut.opened = base.opened
        cut.known = dict(known0)
        cut.known.update(zip(keys, assign))
        seen |= cut.values()
        if len(seen) >= stop_at:
            break
    status = 'capped' if total > cap else ('approx' if approx else 'exact')
    return status, frozenset(seen), occ


def key_read_once(occ):
    """The U0 condition: every unread key has at most one occurrence."""
    return all(len(v) <= 1 for v in occ.values())


def bag_free(e, occ, dom):
    """The condition of Theorem 4.  For every unread key, either
      (single) one occurrence in opened pages and no sealed constraint, or one existential
               atom without MustBePresent and any sealed constraints; or
      (free)   the occurrences in opened pages are pairwise distinct existential atoms
               without MustBePresent, each with a private witness value, and every sealed
               constraint set holds, for every atom a, a value that satisfies no atom but a.
    A two-key atom needs both keys unread and free of any other occurrence."""
    for k, v in occ.items():
        atoms = [o[2] for o in v if o[0] == 'atom']
        f5 = [o for o in v if o[0] == 'f5']
        sealed = [o[2] for o in v if o[0] == 'sealed']
        if not atoms and not f5:
            continue                                   # only sealed constraints: the empty bag
        if any(a.kind == 'any_of_any' for a in atoms):
            a = atoms[0]
            if len(v) != 1 or a.keys[0] == a.keys[1] or any(x not in occ or len(occ[x]) != 1 for x in a.keys):
                return False
            continue
        existential = all(a.kind in ('match', 'is_in', 'member') and not any(a.mbp) for a in atoms)
        if len(atoms) + len(f5) == 1:
            if sealed and not (atoms and existential):
                return False
            continue
        if f5 or not existential or len({a.sig for a in atoms}) < len(atoms):
            return False
        preds = [element_pred(a) for a in atoms]
        cands = list(key_domain(e, dom, k)) + [c for a in atoms for c in a.consts]

        def private(i, pool):
            return any(preds[i](x) and not any(p(x) for j, p in enumerate(preds) if j != i) for x in pool)

        def tolerant(i, pool):
            return any(not any(p(x) for j, p in enumerate(preds) if j != i) for x in pool)

        if not all(private(i, cands) for i in range(len(atoms))):
            return False
        if not all(tolerant(i, s) for s in sealed for i in range(len(atoms))):
            return False
    return True
