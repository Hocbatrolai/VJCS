import sys; sys.dont_write_bytecode = True
r"""Reduction gadgets of Theorem 3 and brute-force solvers to check them.

  cnf_gadget    CNF-SAT  ->  complement of EXACT-STOP  (a fully opened cut with no key read has
                E(C) = {Deny} iff the formula is unsatisfiable).  Two forms: one rule whose
                Condition is the formula, and a target-only tree PO / DO / FA without any
                Condition.
  vc_gadget     VERTEX COVER -> abstract MIN-CERT (deny-overrides policy, one Deny rule per edge;
                the two tests of an edge sit in the Condition, or in the Target of the rule).
  qsat_gadget   QSAT_2 (exists X forall Y, 3-DNF) -> SEMANTIC-MIN-CERT (one first-applicable
                policy of two rules).
  semantic_min_cert   brute-force search for a smallest exactly decided cut (small instances).

A literal is a non-zero integer: +i is x_i, -i its negation (variables are numbered from 1).
"""
import itertools
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import u1_compiler as C  # noqa: E402
from u1_xml import key, match, target, is_in, c_not, c_and, c_or, rule, policy, pset, doc  # noqa: E402


def _and(parts):
    return parts[0] if len(parts) == 1 else c_and(*parts)


def _or(parts):
    return parts[0] if len(parts) == 1 else c_or(*parts)


# ------------------------------------------------------------------ (a) CNF-SAT -> co-EXACT-STOP
def cnf_gadget(clauses, n, tree_form=False):
    """(policy text, keys).  Request: every key absent from the cut; x_i is "t in bag(k_i)".
    The policy evaluates to Permit on a completion iff the completion satisfies the CNF."""
    ks = [key('s', f'x{i}') for i in range(1, n + 1)]
    if not tree_form:
        lit = lambda l: is_in(ks[abs(l) - 1], 't') if l > 0 else c_not(is_in(ks[abs(l) - 1], 't'))  # noqa: E731
        cond = _and([_or([lit(l) for l in cl]) for cl in clauses])
        return doc(policy('phi', 'FA', [rule('sat', 'P', cond=cond), rule('unsat', 'D')])), ks
    count = itertools.count()

    def lit(l):
        t = target([[match(ks[abs(l) - 1], 't')]])
        first, rest = ('P', 'D') if l > 0 else ('D', 'P')
        i = next(count)
        return policy(f'L{i}', 'FA', [rule(f'L{i}a', first, tgt=t), rule(f'L{i}b', rest)])

    return doc(pset('phi', 'DO', [pset(f'C{j}', 'PO', [lit(l) for l in cl]) for j, cl in enumerate(clauses)])), ks


def brute_sat(clauses, n):
    return any(all(any((l > 0) == bits[abs(l) - 1] for l in cl) for cl in clauses)
               for bits in itertools.product((False, True), repeat=n))


# ------------------------------------------------------------------ (b) VERTEX COVER -> MIN-CERT
def vc_gadget(edges, n, in_target=False):
    """(policy text, keys, request).  Deny rule e = (u, v) fires iff "c" is in both bags; the
    request holds {"z"} for every vertex key, so every Deny rule is NotApplicable and the
    decision is Permit.  A cut certifies Permit iff it opens every Deny rule and reads, for
    every edge, one of its two keys: the read keys form a vertex cover.
    in_target=True puts the two tests in the Target of the rule: the slot of the rule then
    carries the own constraints (k_u, {c}) and (k_v, {c}), a read key seals it to the unit and
    no rule page is opened; in the flat layout (fan-out above the number of rules) the
    optimum is one page plus a smallest vertex cover."""
    ks = [key('s', f'v{i}') for i in range(n)]
    if in_target:
        rules = [rule(f'e{j}', 'D', tgt=target([[match(ks[u], 'c'), match(ks[v], 'c')]]))
                 for j, (u, v) in enumerate(edges)]
    else:
        rules = [rule(f'e{j}', 'D', cond=c_and(is_in(ks[u], 'c'), is_in(ks[v], 'c')))
                 for j, (u, v) in enumerate(edges)]
    xml = doc(policy('vc', 'DO', rules + [rule('permit', 'P')]))
    return xml, ks, C.Request({k: ('z',) for k in ks})


def min_vertex_cover(edges, n):
    for size in range(n + 1):
        for cover in itertools.combinations(range(n), size):
            s = set(cover)
            if all(u in s or v in s for u, v in edges):
                return size
    return n


# ------------------------------------------------------------------ (b*) QSAT_2 -> SEMANTIC-MIN-CERT
def qsat_gadget(terms, n, m):
    """exists x_1..x_n forall y_1..y_m: OR of terms, each term a list of literals over
    variables 1..n (the x's) and n+1..n+m (the y's).  Returns (policy text, keys, request,
    bound K), or None when no term is free of a complementary pair of y literals (then the
    formula is false and the instance is mapped to a fixed negative instance by the caller).

    Keys p_i, n_i per x_i and y_j per y.  Literal x_i is "t in p_i", literal not-x_i is
    "t in n_i" (both positive), y_j is "t in y_j", not-y_j its negation.  The rule permits iff
        AND_i not("c" in p_i and "c" in n_i)   and   OR_terms AND_literals.
    The request holds p_i = n_i = {"t"} and y bags that satisfy one consistent term.
    A cut of n + 2 pages decides Permit on every completion iff it opens the policy page and
    the Permit rule and reads exactly one key of every pair so that the chosen x assignment
    makes the formula true for every y."""
    pk = [key('s', f'p{i}') for i in range(1, n + 1)]
    nk = [key('s', f'n{i}') for i in range(1, n + 1)]
    yk = [key('r', f'y{j}') for j in range(1, m + 1)]

    def lit(l):
        v = abs(l)
        if v <= n:
            return is_in(pk[v - 1] if l > 0 else nk[v - 1], 't')
        a = is_in(yk[v - n - 1], 't')
        return a if l > 0 else c_not(a)

    good = None
    for t in terms:
        ys = {l for l in t if abs(l) > n}
        if not any(-l in ys for l in ys):
            good = ys
            break
    if good is None:
        return None
    guards = [c_not(c_and(is_in(pk[i], 'c'), is_in(nk[i], 'c'))) for i in range(n)]
    cond = _and(guards + [_or([_and([lit(l) for l in t]) for t in terms])])
    xml = doc(policy('qsat', 'FA', [rule('permit', 'P', cond=cond), rule('deny', 'D')]))
    bags = {k: ('t',) for k in pk + nk}
    for l in good:
        if l > 0:
            bags[yk[l - n - 1]] = ('t',)
    return xml, (pk, nk, yk), C.Request(bags), n + 2


def brute_qsat2(terms, n, m):
    def phi(x, y):
        val = lambda l: (x[abs(l) - 1] if abs(l) <= n else y[abs(l) - n - 1]) == (l > 0)  # noqa: E731
        return any(all(val(l) for l in t) for t in terms)
    return any(all(phi(x, y) for y in itertools.product((False, True), repeat=m))
               for x in itertools.product((False, True), repeat=n))


def semantic_min_cert(e, req, d, K, dom, cap=1 << 20):
    """Smallest cut with E(C) = {d} and at most K pages, by brute force over the parent-closed
    page sets and the key subsets: (pages, opened, read, cuts tried), pages None if none."""
    import u1_search as S
    closed = [frozenset()]
    frontier = [frozenset()]
    while frontier:
        nxt = []
        for o in frontier:
            slots = [e.root] + [x for pid in o for x in e.pages[pid].slots]
            for x in slots:
                if x.child not in o:
                    o2 = o | {x.child}
                    if o2 not in closed and len(o2) <= K:
                        closed.append(o2)
                        nxt.append(o2)
        frontier = nxt
    tried = 0
    for total in range(K + 1):
        for o in closed:
            if len(o) > total:
                continue
            for q in itertools.combinations(range(len(e.keys)), total - len(o)):
                if set(q) & set(e.xi_idx):
                    continue
                tried += 1
                st, vals, _ = S.exact_set(e, req, set(o), q, dom, stop_at=2, cap=cap)
                if st == 'exact' and vals == {d}:
                    return total, set(o), list(q), tried
    return None, None, None, tried
