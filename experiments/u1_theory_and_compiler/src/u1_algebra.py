import sys; sys.dont_write_bytecode = True
r"""U1 algebra and certificate checker (stand-alone: needs json, hashlib and datetime only).

This module is the trusted computing base of a policy enforcement point.  It holds

  * the six decision values and the ten combining-algorithm families of XACML 3.0 as
    monoid folds (DO, PO, FA, OOA, DUP, PUD and the four legacy forms);
  * the bag semantics of atoms and Kleene formulas;
  * the canonical page format (parse_page) and the abstract evaluation of a cut
    (class Cut): sealed slots contribute through their header
        own  constraints  -> violation forces the unit of the parent's fold,
        lift constraints  -> violation forces the header's lifted mask (Lemma 5, fix (ii)),
        mask              -> otherwise;
  * obligation and advice collection under three witness semantics ('first': document
    order, Balana; 'fc': first carrier, AuthzForce; 'all'), with the Obligation-Indeterminate
    rule F5 and the two hasOb bits of every header (Theorem 7);
  * verify(): the checker of a certificate against a signed manifest.

Nothing here imports the compiler or the Milestone 1 code, so a Java or Rust verifier can
be compared with it byte for byte (see results/u1_golden_vectors.json).
"""
import hashlib
import json
from datetime import date

T, F, U = 'T', 'F', 'U'
NA, P, D, IP, ID, IDP = 'NA', 'P', 'D', 'IP', 'ID', 'IDP'
V6 = (NA, P, D, IP, ID, IDP)
PHI = {NA: 'NA', P: 'P', D: 'D', IP: 'I', ID: 'I', IDP: 'I'}
PSI = {NA: NA, P: IP, D: ID, IP: IP, ID: ID, IDP: IDP}
SWAP = {NA: NA, P: D, D: P, IP: ID, ID: IP, IDP: IDP}
OB_BIT = {P: 0, D: 1}
TF, TFU = frozenset({T, F}), frozenset({T, F, U})
NOT3 = {T: F, F: T, U: U}


def and3(a, b):
    return F if (a == F or b == F) else (U if (a == U or b == U) else T)


def or3(a, b):
    return T if (a == T or b == T) else (U if (a == U or b == U) else F)


# ------------------------------------------------------------------ the deny-overrides lattice
# NA < IP < P < IDP < D and NA < ID < IDP (XACML 3.0, Appendix C.2); permit-overrides is its mirror.
_UP = {NA: {NA, IP, ID, P, IDP, D}, IP: {IP, P, IDP, D}, ID: {ID, IDP, D}, P: {P, IDP, D},
       IDP: {IDP, D}, D: {D}}


def _join(a, b):
    c = _UP[a] & _UP[b]
    return next(v for v in V6 if v in c and c <= _UP[v])


JOIN_DO = {(a, b): _join(a, b) for a in V6 for b in V6}
JOIN_PO = {(a, b): SWAP[JOIN_DO[SWAP[a], SWAP[b]]] for a in V6 for b in V6}
RANK_DO = {NA: 0, IP: 1, ID: 2, P: 3, IDP: 4, D: 5}
RANK_PO = {NA: 0, ID: 1, IP: 2, D: 3, IDP: 4, P: 5}


class Alg:
    """A combining algorithm as a fold: unit, associative op, contribution gamma of a child
    value, finalisation, absorbing states, and a rank that only orders the search."""
    __slots__ = ('name', 'unit', 'op', 'gamma', 'final', 'absorbing', 'rank', 'walk_abs')

    def __init__(self, name, unit, op, gamma, final, absorbing, rank, walk_abs=None):
        self.name, self.unit, self.op, self.gamma = name, unit, op, gamma
        self.final, self.absorbing, self.rank = final, absorbing, rank
        self.walk_abs = walk_abs or absorbing      # "this child ends a document-order evaluation"


def _same(x):
    return x


def _chain(name, chain, gmap, top):
    pos = {v: i for i, v in enumerate(chain)}
    return Alg(name, chain[0], lambda a, b: a if pos[a] >= pos[b] else b,
               lambda v: gmap.get(v, v), _same, lambda s: s == top, pos.__getitem__)


def _ooa_op(a, b):
    return b if a == 'N' else a if b == 'N' else 'E'


ALGS = {
    'DO': Alg('DO', NA, lambda a, b: JOIN_DO[a, b], _same, _same, lambda s: s == D, RANK_DO.__getitem__),
    'PO': Alg('PO', NA, lambda a, b: JOIN_PO[a, b], _same, _same, lambda s: s == P, RANK_PO.__getitem__),
    'FA': Alg('FA', NA, lambda a, b: a if a != NA else b, _same, _same, lambda s: s != NA,
              lambda s: 0 if s == NA else 1),
    # only-one-applicable: states N (none applicable), 1:v (exactly one, value v), E (error)
    'OOA': Alg('OOA', 'N', _ooa_op, None, lambda s: NA if s == 'N' else IDP if s == 'E' else s[2:],
               lambda s: s == 'E', lambda s: {'N': 0, '1': 1, 'E': 2}[s[0]], lambda s: s != 'N'),
    # deny-unless-permit and permit-unless-deny: the PO / DO fold followed by a collapse (Proposition 6)
    'DUP': Alg('DUP', NA, lambda a, b: JOIN_PO[a, b], _same, lambda s: P if s == P else D,
               lambda s: s == P, RANK_PO.__getitem__),
    'PUD': Alg('PUD', NA, lambda a, b: JOIN_DO[a, b], _same, lambda s: D if s == D else P,
               lambda s: s == D, RANK_DO.__getitem__),
    # legacy identifiers (XACML 3.0 Appendix C.10-C.13) as maxima over chains
    'LDO_R': _chain('LDO_R', (NA, IP, P, IDP, D), {ID: IDP}, D),
    'LPO_R': _chain('LPO_R', (NA, ID, D, IDP, P), {IP: IDP}, P),
    'LDO_P': _chain('LDO_P', (NA, P, D), {IP: D, ID: D, IDP: D}, D),
    'LPO_P': _chain('LPO_P', (NA, IDP, D, P), {IP: IDP, ID: IDP}, P),
}
NA_STRICT = {n: a.final(a.unit) == NA for n, a in ALGS.items()}


def contrib_of(alg, d):
    """Contribution of a child whose value is the effect d (target true under OOA)."""
    return '1:' + d if alg.name == 'OOA' else alg.gamma(d)


def gamma_injective_at(alg, d):
    """Does a contribution gamma(d) identify the child value d?  (Fails for legacy policy
    deny-overrides, which sends every Indeterminate to D.)"""
    return alg.name == 'OOA' or [v for v in V6 if alg.gamma(v) == alg.gamma(d)] == [d]


def fold_sets(alg, sets):
    """Abstract fold: every state reachable by choosing one element of each set."""
    acc = {alg.unit}
    op = alg.op
    for s in sets:
        acc = {op(a, b) for a in acc for b in s}
    return frozenset(acc)


def rule_value(tv, cv, effect):
    """XACML 3.0 Table 4; cv is None when the rule has no condition."""
    if tv == F:
        return NA
    if tv == U:
        return PSI[effect]
    if cv is None or cv == T:
        return effect
    return NA if cv == F else PSI[effect]


def table7(tv, c):
    """XACML 3.0 Tables 6-7 (policy and policy-set evaluation)."""
    return NA if tv == F else (c if tv == T else PSI[c])


def contribution(info, palg, kind):
    """Contribution set of a vertex to its parent's fold.  info = (tvs, vT, vset) for a rule
    or policy (vT: values when the target holds) or a state set for a split vertex."""
    if kind == 's':
        return info
    tvs, vT, vset = info
    if palg is None:
        return vset
    if palg == 'OOA':
        out = set()
        if F in tvs:
            out.add('N')
        if U in tvs:
            out.add('E')
        if T in tvs:
            out |= {'1:' + v for v in vT}
        return frozenset(out)
    g = ALGS[palg].gamma
    return frozenset(g(v) for v in vset)


# ------------------------------------------------------------------ typed values and atoms
def enc(v):
    """Typed attribute value -> JSON (str, bool, int, float pass; dates are tagged)."""
    return ['date', v.isoformat()] if isinstance(v, date) else v


def dec(j):
    return date.fromisoformat(j[1]) if isinstance(j, list) else j


def text(v):
    if v is True or v is False:
        return 'true' if v else 'false'
    return v.isoformat() if isinstance(v, date) else str(v)


def _eq(a, b):
    return a == b


PRED = {n: _eq for n in ('string-equal', 'boolean-equal', 'integer-equal', 'double-equal', 'date-equal',
                         'anyURI-equal', 'dateTime-equal', 'time-equal')}
PRED['string-equal-ignore-case'] = lambda a, b: a.lower() == b.lower()
for _t in ('integer', 'double', 'date', 'string'):
    PRED[_t + '-greater-than'] = lambda a, b: a > b
    PRED[_t + '-less-than'] = lambda a, b: a < b
    PRED[_t + '-greater-than-or-equal'] = lambda a, b: a >= b
    PRED[_t + '-less-than-or-equal'] = lambda a, b: a <= b


class Atom:
    """kind match | cmp1 | is_in | member | any_of_any | bool1 over one or two key indices."""
    __slots__ = ('kind', 'fn', 'consts', 'keys', 'mbp', 'cf', 'static', 'sig')

    def __init__(self, j, sig):
        self.kind, self.fn = j[1], j[2]
        self.consts = tuple(dec(c) for c in j[3])
        self.keys, self.mbp, self.cf = tuple(j[4]), tuple(j[5]), bool(j[6])
        self.sig = sig
        self.static = TFU if (self.kind in ('cmp1', 'bool1') or any(self.mbp)) else TF

    def eval(self, known):
        k, c = self.kind, self.consts
        b = known[self.keys[0]]
        if k == 'any_of_any':
            b1 = known[self.keys[1]]
            if (not b and self.mbp[0]) or (not b1 and self.mbp[1]):
                return U
            f = PRED[self.fn]
            return T if any(f(x, y) for x in b for y in b1) else F
        if k in ('cmp1', 'bool1'):
            if len(b) != 1:
                return U                    # designator error or one-and-only on |bag| != 1
            if k == 'bool1':
                return T if b[0] is True else F
            f = PRED[self.fn]
            return T if (f(c[0], b[0]) if self.cf else f(b[0], c[0])) else F
        if not b:
            return U if self.mbp[0] else F
        if k == 'match':
            f = PRED[self.fn]
            return T if any(f(c[0], x) for x in b) else F
        if k == 'is_in':
            return T if c[0] in b else F
        if k == 'member':
            return T if any(x in c for x in b) else F
        raise ValueError(k)


TRUE = ('T',)


def _formula(j, atoms):
    if j is True or j is None:
        return TRUE if j is True else None
    tag = j[0]
    if tag == 'a':
        sig = json.dumps(j, separators=(',', ':'))
        a = atoms.get(sig)
        if a is None:
            a = atoms[sig] = Atom(j, sig)
        return ('A', a)
    if tag == 'not':
        return ('not', _formula(j[1], atoms))
    return (tag, tuple(_formula(p, atoms) for p in j[1:]))


def formula_atoms(f, out=None):
    """Atom occurrences of a formula, repetitions kept, in document order."""
    out = [] if out is None else out
    if f is None or f[0] == 'T':
        return out
    if f[0] == 'A':
        out.append(f[1])
    elif f[0] == 'not':
        formula_atoms(f[1], out)
    else:
        for p in f[1]:
            formula_atoms(p, out)
    return out


# ------------------------------------------------------------------ pages
class Slot:
    __slots__ = ('child', 'kind', 'mask', 'own', 'lift', 'lmask', 'ob')

    def __init__(self, j):
        self.child, self.kind = j['h'], j['k']
        self.mask = frozenset(j['m'])
        self.own = tuple((k, frozenset(dec(v) for v in vs)) for k, vs in j.get('own', ()))
        self.lift = tuple((k, frozenset(dec(v) for v in vs)) for k, vs in j.get('lift', ()))
        self.lmask = frozenset(j.get('lm', ()))
        self.ob = tuple(j.get('ob', (0, 0)))

    def con_keys(self):
        return [k for k, _ in self.own] + [k for k, _ in self.lift]


class Page:
    __slots__ = ('pid', 'kind', 'alg', 'ordered', 'rc', 'effect', 'target', 'cond', 'obs', 'slots', 'keys', 'size')


FC_ALGS = ('DO', 'PO', 'DUP', 'PUD')      # rule-combining algorithms with the first-carrier rule


def canonical(body):
    return json.dumps(body, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode('utf-8')


def page_hash(data):
    return hashlib.sha256(data).hexdigest()


def parse_page(data, atoms):
    """Canonical page bytes -> Page; atoms is an interning table shared by one store."""
    j = json.loads(data.decode('utf-8'))
    pg = Page()
    pg.pid, pg.size = page_hash(data), len(data)
    pg.kind = j['kind']
    pg.alg, pg.ordered, pg.rc = j.get('alg'), bool(j.get('ord', 0)), bool(j.get('rc', 0))
    pg.effect = j.get('effect')
    pg.target = _formula(j.get('target', True), atoms) if pg.kind != 's' else TRUE
    pg.cond = _formula(j.get('cond'), atoms)
    pg.obs = tuple((o[0], o[1], o[2], tuple((a[0], tuple(a[1])) for a in o[3])) for o in j.get('ob', ()))
    pg.slots = tuple(Slot(s) for s in j.get('slots', ()))
    keys = set()
    for a in formula_atoms(pg.target) + formula_atoms(pg.cond):
        keys.update(a.keys)
    for o in pg.obs:
        keys.update(x[1] for _, x in o[3] if x[0] != 'c')
    for s in pg.slots:
        keys.update(s.con_keys())
    pg.keys = frozenset(keys)
    return pg


def support_page(kid, bag):
    """Canonical support page of one attribute key (kid: its global identifier string)."""
    return canonical({'key': kid, 'values': sorted((enc(v) for v in bag), key=lambda x: json.dumps(x))})


# ------------------------------------------------------------------ cuts
class Cut:
    """A cut C = (O, Q): opened pages and read keys, with the abstract evaluation V(C).

    pages   {pid: Page}; a prover passes the whole store, a verifier the disclosed pages
    root    Slot of the root (from the signed manifest; its parent algorithm is None)
    known   {key index: tuple of typed values}  (request attributes xi and read support)
    naive   Milestone 1 header rule: a violated lifted constraint forces the mask stored in
            the header even when the page is open (reproduces the U0 baseline and the trap)
    """

    def __init__(self, pages, root, naive=False, parent=None, users=None):
        self.pages, self.root, self.naive = pages, root, naive
        self.opened, self.known = set(), {}
        self.parent, self.users = parent or {}, users or {}
        self._a, self._f, self._info = {}, {}, {}

    # -------------------------------------------------- growing the cut (prover side)
    def _drop(self, pid):
        while pid is not None:
            self._info.pop(pid, None)
            pid = self.parent.get(pid)

    def open(self, pid):
        if pid not in self.opened:
            self.opened.add(pid)
            self._drop(pid)
            return True
        return False

    def read(self, k, bag):
        if k not in self.known:
            self.known[k] = tuple(bag)
            self._f.clear()
            for pid in self.users.get(k, ()):
                self._drop(pid)
            return True
        return False

    # -------------------------------------------------- atoms and formulas
    def aset(self, a):
        v = self._a.get(a.sig)
        if v is None:
            kn = self.known
            if all(k in kn for k in a.keys):
                v = self._a[a.sig] = frozenset({a.eval(kn)})
            else:
                return a.static
        return v

    def fset(self, f):
        """Set of values the formula can still take (Kleene connectives, independent parts)."""
        tag = f[0]
        if tag == 'T':
            return frozenset({T})
        if tag == 'A':
            return self.aset(f[1])
        r = self._f.get(f)
        if r is not None:
            return r
        if tag == 'not':
            r = frozenset(NOT3[v] for v in self.fset(f[1]))
        else:
            op, acc, stop = (and3, {T}, F) if tag == 'and' else (or3, {F}, T)
            for p in f[1]:
                s = self.fset(p)
                acc = {op(a, b) for a in acc for b in s}
                if acc == {stop}:
                    break
            r = frozenset(acc)
        self._f[f] = r
        return r

    def violated(self, cons):
        kn = self.known
        for k, s in cons:
            b = kn.get(k)
            if b and s.isdisjoint(b):
                return True
        return False

    # -------------------------------------------------- F5: Obligation-Indeterminate
    def f5_status(self, pg, d):
        """'ok' | 'indet' | key index still needed, for the own expressions of effect d."""
        need = None
        for _, _, eff, assigns in pg.obs:
            if eff != d:
                continue
            for _, x in assigns:
                if x[0] == 'c' or (x[0] == 'd' and not x[2]):
                    continue
                b = self.known.get(x[1])
                if b is None:
                    need = x[1] if need is None else need
                elif (x[0] == 'd' and not b) or (x[0] == '1' and len(b) != 1):
                    return 'indet'
        return 'ok' if need is None else need

    def _f5(self, pg, vT):
        if not pg.obs:
            return vT
        out = set(vT)
        for d in (P, D):
            if d in vT:
                st = self.f5_status(pg, d)
                if st == 'indet':
                    out.discard(d)
                    out.add(PSI[d])
                elif st != 'ok':
                    out.add(PSI[d])
        return frozenset(out)

    # -------------------------------------------------- abstract values
    def page_info(self, pg, sets=None):
        """(tvs, vT, vset) of an opened rule or policy page, or the state set of a split page.
        sets, if given, replaces the current slot sets (used by the optimal-cut programme)."""
        if pg.kind != 'r':
            alg = ALGS[pg.alg]
            if sets is None:
                sets = [self.slot_set(s, pg.alg) for s in pg.slots]
            states = fold_sets(alg, sets)
            if pg.kind == 's':
                return states
            vT = frozenset(alg.final(s) for s in states)
        tvs = self.fset(pg.target)
        if pg.kind == 'r':
            cvs = self.fset(pg.cond) if pg.cond is not None else (None,)
            vT = frozenset(rule_value(T, c, pg.effect) for c in cvs)
        vT = self._f5(pg, vT)
        vset = set()
        if T in tvs:
            vset |= vT
        if U in tvs:
            vset |= {PSI[pg.effect]} if pg.kind == 'r' else {PSI[v] for v in vT}
        if F in tvs:
            vset.add(NA)
        return tvs, vT, frozenset(vset)

    def info(self, pid):
        r = self._info.get(pid)
        if r is None:
            r = self._info[pid] = self.page_info(self.pages[pid])
        return r

    def slot_set(self, s, palg):
        """Contribution set of slot s to a fold of algorithm palg (None: the root's value set)."""
        if self.violated(s.own):
            return frozenset({NA if palg is None else ALGS[palg].unit})
        opened = s.child in self.opened
        if s.lift and (self.naive or not opened) and self.violated(s.lift):
            return s.lmask
        if not opened:
            return s.mask
        return contribution(self.info(s.child), palg, s.kind)

    def values(self):
        """V(C): the abstract value set of the root."""
        return self.slot_set(self.root, None)

    # -------------------------------------------------- obligations and advice (Theorem 7)
    def _own(self, pg, d):
        out = []
        for kind, oid, eff, assigns in pg.obs:
            if eff != d:
                continue
            pairs = []
            for aid, x in assigns:
                if x[0] == 'c':
                    pairs.append((aid, x[1]))
                    continue
                b = self.known.get(x[1])
                if b is None:
                    return None, ('read', x[1])
                pairs.extend((aid, text(v)) for v in b)
            out.append((kind, oid, tuple(sorted(pairs))))
        return out, None

    def _units(self, pg):
        """Slots of a policy page in document order, looking through opened split pages."""
        for s in pg.slots:
            if s.kind == 's':
                if self.violated(s.own):
                    continue                 # every member contributes the unit: never d, never absorbing
                if s.child in self.opened:
                    yield from self._units(self.pages[s.child])
                    continue
            yield s

    def obligations(self, d, mode='first', bits=True):
        """Obligation and advice instances fixed by the cut for decision d.

        Returns (sorted list, None) when every completion of the cut yields this multiset under
        the semantics `mode` ('first': document-order short circuit at every vertex; 'all':
        every child of value d at unordered vertices, 'first' at ordered ones; 'fc': as
        'first', except that a rule-combining DO / PO / DUP / PUD vertex whose decision is its
        overriding effect takes the first rule of value d that carries an expression for d), and
        (None, hint) otherwise, where hint names what a prover should refine next:
        ('open', slot) | ('read', key) | ('refine', slot, parent algorithm).
        Call only when V(C) = {d}.  bits=False ignores the hasOb bits (ablation)."""
        out, hint = self._ob(self.root, d, mode, bits)
        return (None, hint) if hint else (sorted(out), None)

    def _ob(self, s, d, mode, bits):
        if bits and not s.ob[OB_BIT[d]]:
            return [], None                  # no expression for d anywhere below this slot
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
        for u in self._units(pg):
            if fc:
                c = self._carries(u, d, bits)
                if c is None:
                    return None, ('open', u)
                if not c:
                    continue                 # a rule without an expression for d is never the witness
            ks = self.slot_set(u, pg.alg)
            absorb = [alg.walk_abs(x) for x in ks]
            carrier = bool(u.ob[OB_BIT[d]]) if bits else True
            if u.kind == 's':                 # a sealed split page hides its members
                maybe = carrier and (cd in ks if alg.walk_abs(cd) else ks != {alg.unit})
                sure = False
            elif u.child in self.opened:
                vs = frozenset({NA}) if self.violated(u.own) else self.info(u.child)[2]
                maybe, sure = carrier and d in vs, vs == {d}
            else:
                maybe, sure = carrier and cd in ks, inj and ks == {cd}
            if not maybe:
                if first and not fc and any(absorb):
                    if all(absorb):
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

    def _carries(self, u, d, bits):
        """Does unit u hold an expression for d?  True / False, or None when only opening tells."""
        if bits:
            return bool(u.ob[OB_BIT[d]])
        if u.child not in self.opened:
            return None
        return any(o[2] == d for o in self.pages[u.child].obs)


# ------------------------------------------------------------------ certificates
def verify(cert, manifest, request_view):
    """Check a certificate against a signed manifest.

    cert          {'decision', 'pages': [bytes], 'support': {kid: bytes},
                   'ob_mode': None | 'first' | 'fc' | 'all', 'obligations': [...]}
    manifest      {'root': header of the root slot, 'keys': [kid], 'xi': [key indices]} and,
                  optionally, 'ob_mode': the witness semantics the policy owner signed.  A
                  manifest that pins it rejects decision-only certificates and certificates
                  built for another semantics (no downgrade to a smaller obligation set).
    request_view  {kid: bag}: the request attributes xi and the attribute values the checker
                  trusts for the disclosed support keys; nothing else of the request is used.
    Returns (True, 'ok') or (False, reason)."""
    pinned = manifest.get('ob_mode')
    if pinned is not None and cert.get('ob_mode') != pinned:
        return False, 'witness semantics differs from the one pinned in the manifest'
    atoms, pages = {}, {}
    for data in cert['pages']:
        pg = parse_page(data, atoms)
        if pg.pid in pages:
            return False, 'duplicate page'
        pages[pg.pid] = pg
    root = Slot(manifest['root'])
    reach, todo = set(), [root.child]
    while todo:
        pid = todo.pop()
        if pid in pages and pid not in reach:
            reach.add(pid)
            todo.extend(s.child for s in pages[pid].slots)
    if len(reach) != len(pages):
        return False, 'a disclosed page is not linked to the signed root'
    cut = Cut(pages, root)
    cut.opened = reach
    keys = manifest['keys']
    index = {kid: i for i, kid in enumerate(keys)}
    for i in manifest['xi']:
        cut.known[i] = tuple(request_view.get(keys[i], ()))
    for kid, data in cert['support'].items():
        if kid not in index:
            return False, 'unknown support key'
        if data != support_page(kid, request_view.get(kid, ())):
            return False, 'support page of ' + kid
        cut.known[index[kid]] = tuple(request_view.get(kid, ()))
    vs = cut.values()
    if vs != {cert['decision']}:
        return False, 'abstract value %s differs from the claim %s' % (sorted(vs), cert['decision'])
    mode = cert.get('ob_mode')
    if mode is not None:
        if cert['decision'] not in (P, D):
            if cert.get('obligations'):
                return False, 'obligations claimed for a decision that carries none'
            return True, 'ok'
        obs, hint = cut.obligations(cert['decision'], mode)
        if hint is not None:
            return False, 'obligations are not fixed by the cut'
        if [list(map(_plain, o)) for o in obs] != [list(map(_plain, o)) for o in cert.get('obligations', [])]:
            return False, 'obligation set differs from the claim'
    return True, 'ok'


def _plain(x):
    return [list(p) for p in x] if isinstance(x, (tuple, list)) else x
