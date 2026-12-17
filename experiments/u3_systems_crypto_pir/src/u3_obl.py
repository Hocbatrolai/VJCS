import sys; sys.dont_write_bytecode = True
r"""U3 obligation test with suffix look-ahead (rule L), a sharpening of the test of Theorem 7.

The U1 test (u1_algebra.Cut._ob) walks the children of a policy vertex in document order.
At a child u that cannot contribute obligations for the decision d (no expression for d
below it -- hasOb bit 0 -- or d not among its possible values) but whose abstract value may
or may not end the walk (some, not all, of its states are walk-absorbing), U1 asks the
prover to refine u.  That refinement is wasted whenever no later child can contribute
either: whether the walk stops at u or runs on, the same multiset is collected.

Rule L.  At such a child u, scan the later units v in document order:
    v can contribute (maybe(v))          -> the outcome depends on u: refine u (as U1);
    v surely ends the walk               -> the outcome is fixed: stop;
    otherwise                            -> next v;
    no unit left                         -> the outcome is fixed: stop.

Soundness (Theorem 7').  Let the walk have reached u with the multiset `out`.  In every
completion of the cut u contributes nothing (it is not `maybe`).  If u is absorbing the walk
ends with `out`.  If not, the walk visits the later units up to the first absorbing one; by
the scan each of them is not `maybe`, i.e. contributes nothing in any completion (its
hasOb bit is a signed static fact, or d is outside its abstract value set, which contains
its true value by Theorem 1).  So every completion yields `out`.  Rule L accepts every cut
the U1 test accepts, with the same result, and never asks for more.  []

`maybe` is computed for the later units exactly as the main loop does; the first-carrier
semantics 'fc' never reaches this branch and is unchanged.

Only the test changes: no header field is added (the two hasOb bits per slot are what the
scan reads).  A manifest announces the rule with one flag bit (WIRE_SPEC, OBL), so a
verifier never applies it to a store whose owner did not sign for it.
"""
import u1_algebra as A
from u1_algebra import NA, OB_BIT, ALGS, FC_ALGS, contrib_of, gamma_injective_at


class CutL(A.Cut):
    """u1_algebra.Cut with rule L in the obligation walk; everything else is inherited."""

    def _status(self, u, pg, alg, d, cd, inj, bits):
        """(ks, absorb flags, maybe, sure) of unit u, as the U1 walk computes them."""
        ks = self.slot_set(u, pg.alg)
        absorb = [alg.walk_abs(x) for x in ks]
        carrier = bool(u.ob[OB_BIT[d]]) if bits else True
        if u.kind == 's':
            maybe = carrier and (cd in ks if alg.walk_abs(cd) else ks != {alg.unit})
            sure = False
        elif u.child in self.opened:
            vs = frozenset({NA}) if self.violated(u.own) else self.info(u.child)[2]
            maybe, sure = carrier and d in vs, vs == {d}
        else:
            maybe, sure = carrier and cd in ks, inj and ks == {cd}
        return ks, absorb, maybe, sure

    def _ob(self, s, d, mode, bits):
        if bits and not s.ob[OB_BIT[d]]:
            return [], None
        if s.child not in self.opened:
            return None, ('open', s)
        pg = self.pages[s.child]
        out, hint = self._own(pg, d)
        if hint or pg.kind == 'r':
            return out, hint
        alg = ALGS[pg.alg]
        first = mode != 'all' or pg.ordered
        cd = contrib_of(alg, d)
        inj = gamma_injective_at(alg, d)
        fc = mode == 'fc' and pg.rc and pg.alg in FC_ALGS and alg.walk_abs(cd)
        units = list(self._units(pg))
        for i, u in enumerate(units):
            if fc:
                c = self._carries(u, d, bits)
                if c is None:
                    return None, ('open', u)
                if not c:
                    continue
            ks, absorb, maybe, sure = self._status(u, pg, alg, d, cd, inj, bits)
            if not maybe:
                if first and not fc and any(absorb):
                    if all(absorb):
                        break
                    fixed = True                      # rule L: does any later unit matter?
                    for v in units[i + 1:]:
                        _, ab2, maybe2, _ = self._status(v, pg, alg, d, cd, inj, bits)
                        if maybe2:
                            fixed = False
                            break
                        if ab2 and all(ab2):
                            break
                    if fixed:
                        break
                    return None, ('refine', u, pg.alg)
                continue
            if u.kind == 's':
                return None, ('open', u)
            if not sure:
                return None, ('refine', u, pg.alg)
            sub, hint = self._ob(u, d, mode, bits)
            if hint:
                return None, hint
            out += sub
            if fc or (first and all(absorb)):
                break
        return out, None


def use_rule_l(cut):
    """Switch an existing u1_algebra.Cut to rule L (same state, other obligation walk)."""
    cut.__class__ = CutL
    return cut
