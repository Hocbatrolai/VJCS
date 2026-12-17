import sys; sys.dont_write_bytecode = True
r"""U2 common layer: paths, the read-only import of the U1 compiler, derived keys, engines.

Nothing of U1 is changed: u1_compiler / u1_search / u1_algebra are imported from
01_u1_theory_compiler/src and only their scratch folder is redirected into 02_u2_data/work.

Derived keys (the one idea every U2 front-end shares)
-----------------------------------------------------
A derived key is an attribute key whose identifier is a JSON list [fn, base, args...]; its
bag is a deterministic function of the raw request context, so a checker recomputes it from
its own view of the request and u1_algebra.verify stays as it is.  Three kinds matter:

  ["px", base, fold]     prefix closure: for a value x the bag holds "=x" and "^p" for every
                         prefix p of x.  A wildcard pattern  p*  is then the plain membership
                         test  "^p" in bag,  an exact name the test  "=x" in bag,  and a set
                         of patterns becomes a set constraint  bag ∩ S ≠ ∅  -- exactly the
                         header constraint of U1.  (IAM: Action / Resource wildcards.)
  ["hpx", base]          the same over  h(x)~x  with h a short hash: a balanced radix trie
                         whose vertices carry a one-token header "^prefix".
  ["anc", var], ...      ancestor closure of an entity (Cedar `in`), registered by u2_cedar.

  Order-theoretic statement (Lemma U2.1 in the report): for a partial order (X, <=) and
  c in X,  c <= x  iff  c in down(x).  Prefix order and the entity hierarchy are instances.

Engine2 adds to the U1 engine (by subclassing; no U1 source line changes)
  * own constraints from member / is_in atoms as well as equality matches;
  * prefix coarsening of constraint sets (hcap): tokens are cut to a common shorter prefix
    until at most hcap remain -- weaker, hence sound, and it keeps headers small;
LiveEngine keeps an engine up to date under edits of the tree and reports which pages
changed (content-addressed: a page is dirty iff its hash is new).
"""
import hashlib
import ipaddress
import json
import re
import time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
U2 = HERE.parent
PROJECT = U2.parent
U0 = PROJECT / '00_u0_strategic_architecture'
U1 = PROJECT / '01_u1_theory_compiler'
EXT = PROJECT / '01_external_data'
RESULTS = U2 / 'results'
WORK = U2 / 'work'
for _p in (str(HERE), str(U1 / 'src')):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import u1_compiler as C  # noqa: E402  (U1, read-only)
import u1_search as S  # noqa: E402
import u1_algebra as A  # noqa: E402
from u1_algebra import NA, P, D, T, F, U  # noqa: E402,F401

XC, CE, WM = C.XC, C.CE, C.WM
SEALED = C.SEALED
C.WORK = WORK / 'u1'                      # U1 scratch files (K-Market wrapper) land in U2
for _d in (WORK, C.WORK, RESULTS):
    assert SEALED not in _d.parents and U1 not in _d.parents and U0 not in _d.parents and EXT not in _d.parents
TRUE = XC.TRUE
FALSE = ('not', TRUE)
SEED = 20261213


def dump(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1, ensure_ascii=False, sort_keys=False, default=str), encoding='utf-8')
    return path


def load(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


def quantiles(xs, ps=(0.5, 0.9, 0.99)):
    xs = sorted(xs)
    if not xs:
        return {}
    out = {f'p{int(p * 100)}': xs[min(len(xs) - 1, int(p * len(xs)))] for p in ps}
    out.update(max=xs[-1], mean=round(sum(xs) / len(xs), 4), n=len(xs))
    return out


# ------------------------------------------------------------------ formulas with constants
def AND(parts):
    out = []
    for p in parts:
        if p == FALSE:
            return FALSE
        if p != TRUE and p not in out:
            out.append(p)
    return TRUE if not out else out[0] if len(out) == 1 else ('and', 'k3', tuple(out))


def OR(parts):
    out = []
    for p in parts:
        if p == TRUE:
            return TRUE
        if p != FALSE and p not in out:
            out.append(p)
    return FALSE if not out else out[0] if len(out) == 1 else ('or', 'k3', tuple(out))


def NOT(f):
    return FALSE if f == TRUE else TRUE if f == FALSE else f[1] if f[0] == 'not' else ('not', f)


# ------------------------------------------------------------------ derived keys
DCAT = 'u2'
_SPEC = {}
FUNCS = {}
BASES = {}


def dkey(*spec, dtype='string'):
    return XC.AttrKey(DCAT, json.dumps(list(spec), separators=(',', ':'), ensure_ascii=False), dtype)


def spec_of(key):
    s = _SPEC.get(key.attr_id)
    if s is None:
        s = _SPEC[key.attr_id] = json.loads(key.attr_id)
    return s


def spec_of_kid(kid):
    """Global key identifier (u1_compiler.key_id) -> spec; what a checker starts from."""
    cat, rest = kid.split('|', 1)
    if cat != DCAT:
        raise ValueError('not a derived key: ' + kid)
    return json.loads(rest.rsplit('|', 2)[0])


def derive(spec, ctx):
    return FUNCS[spec[0]](spec, ctx)


def bases(spec):
    """Raw attributes a derived key is computed from (for page accounting)."""
    f = BASES.get(spec[0])
    return f(spec) if f else (spec[1],)


class DReq:
    """A request for the U1 engine: bags of derived keys, computed lazily from a raw context."""
    __slots__ = ('ctx', '_c')

    def __init__(self, ctx):
        self.ctx, self._c = ctx, {}

    def bag(self, k):
        v = self._c.get(k)
        if v is None:
            v = self._c[k] = tuple(derive(spec_of(k), self.ctx))
        return v


class View:
    """The checker's request view: {kid: bag} computed from the kid string alone."""

    def __init__(self, ctx):
        self.ctx, self._c = ctx, {}

    def get(self, kid, default=()):
        v = self._c.get(kid)
        if v is None:
            v = self._c[kid] = tuple(derive(spec_of_kid(kid), self.ctx))
        return v


class Ctx:
    """Raw request context of the flat front-ends (IAM, ACL stores): base -> tuple of values."""
    __slots__ = ('d',)

    def __init__(self, d):
        self.d = {k: tuple(v) if isinstance(v, (list, tuple)) else (v,) for k, v in d.items()}

    def get(self, base):
        return self.d.get(base, ())


def hx(x):
    """h(x)~x: six hex digits of SHA-256, then the value itself (no collisions between values)."""
    return hashlib.sha256(str(x).encode('utf-8')).hexdigest()[:6] + '~' + str(x)


def _closure(x):
    return ['=' + x] + ['^' + x[:i] for i in range(len(x) + 1)]


def _f_px(spec, ctx):
    out = []
    for x in ctx.get(spec[1]):
        out += _closure(x.lower() if spec[2] else x)
    return out


def _f_hpx(spec, ctx):
    out = []
    for x in ctx.get(spec[1]):
        out += _closure(hx(x))
    return out


FUNCS.update(px=_f_px, hpx=_f_hpx, raw=lambda spec, ctx: ctx.get(spec[1]))

# ---- IAM-style string machinery of the derived side (regular expressions; the reference
# ---- interpreter u2_iam_oracle has its own two-pointer matcher and shares no code with this)
_VAR = re.compile(r'\$\{([^}]*)\}')


def var_parts(pattern):
    """[('L', text) | ('V', key, default or None)]: literal text, `${*}`-style escapes folded in."""
    out, pos = [], 0
    for m in _VAR.finditer(pattern):
        if m.start() > pos:
            out.append(('L', pattern[pos:m.start()], True))
        body = m.group(1)
        if body in ('*', '?', '$'):
            out.append(('L', body, False))          # an escaped wildcard is a literal character
        else:
            key, _, dflt = body.partition(',')
            dflt = dflt.strip()
            out.append(('V', key.strip().lower(), dflt[1:-1] if len(dflt) >= 2 and dflt[0] == dflt[-1] == "'" else None))
        pos = m.end()
    if pos < len(pattern):
        out.append(('L', pattern[pos:], True))
    return out


def var_keys(pattern):
    return [p[1] for p in var_parts(pattern) if p[0] == 'V']


def literal_prefix(pattern):
    """Longest prefix of the pattern that every match starts with (up to the first wildcard or variable)."""
    out = ''
    for p in var_parts(pattern):
        if p[0] == 'V':
            break
        if not p[2]:
            out += p[1]
            continue
        i = min([j for j in (p[1].find('*'), p[1].find('?')) if j >= 0], default=-1)
        if i >= 0:
            return out + p[1][:i]
        out += p[1]
    return out


def is_plain(pattern):
    """No wildcard and no variable: the pattern is one literal string."""
    return all(p[0] == 'L' and (not p[2] or ('*' not in p[1] and '?' not in p[1])) for p in var_parts(pattern))


def plain_text(pattern):
    return ''.join(p[1] for p in var_parts(pattern))


_RX = {}


def glob_regex(pattern, ctx, fold, wild=True):
    """Compiled regex of a pattern after variable substitution, or None when a variable is
    unresolved (the pattern then matches nothing).  wild=False: `*` and `?` are literal."""
    parts, vals = var_parts(pattern), []
    for p in parts:
        if p[0] == 'V':
            b = ctx.get(p[1])
            if len(b) == 1:
                vals.append(b[0])
            elif p[2] is not None and not b:
                vals.append(p[2])
            else:
                return None
    ck = (pattern, tuple(vals), fold, wild)
    rx = _RX.get(ck)
    if rx is None:
        out, it = [], iter(vals)
        for p in parts:
            if p[0] == 'V':
                out.append(re.escape(next(it)))
            elif p[2] and wild:
                out.append(''.join('.*' if ch == '*' else '.' if ch == '?' else re.escape(ch) for ch in p[1]))
            else:
                out.append(re.escape(p[1]))
        if len(_RX) > 200000:
            _RX.clear()
        rx = _RX[ck] = re.compile(''.join(out), re.S | (re.I if fold else 0))
    return rx


def _f_glob(spec, ctx):                     # ["g", base, fold, pattern]: one '1' / '0' per value
    rx = glob_regex(spec[3], ctx, spec[2])
    return sorted({'1' if (rx is not None and rx.fullmatch(x)) else '0' for x in ctx.get(spec[1])})


def _num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def _date(x):
    x = str(x).strip()
    try:
        if re.fullmatch(r'-?\d+(\.\d+)?', x):
            return float(x)
        d = datetime.fromisoformat(x.replace('Z', '+00:00'))
        return (d if d.tzinfo else d.replace(tzinfo=timezone.utc)).timestamp()
    except ValueError:
        return None


_CMP = {'Equals': lambda a, b: a == b, 'LessThan': lambda a, b: a < b, 'LessThanEquals': lambda a, b: a <= b,
        'GreaterThan': lambda a, b: a > b, 'GreaterThanEquals': lambda a, b: a >= b}


def split_arn(v):
    """The six colon-separated parts of an ARN pattern; a colon inside ${...} does not split."""
    out, cur, depth = [], '', 0
    for i, ch in enumerate(v):
        if ch == '$' and v[i + 1:i + 2] == '{':
            depth = 1
        elif ch == '}':
            depth = 0
        if ch == ':' and not depth and len(out) < 5:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    return out + [cur]


def _arn_match(x, v, ctx):
    xs, vs = x.split(':', 5), split_arn(v)
    if len(xs) != 6 or len(vs) != 6:
        return False
    for a, b in zip(xs, vs):
        rx = glob_regex(b, ctx, False)
        if rx is None or not rx.fullmatch(a):
            return False
    return True


def elem_match(op, x, v, ctx):
    """One request value x against one policy value v under the positive operator op."""
    if op == 'Any':
        return True
    if op in ('StringEquals', 'StringEqualsIgnoreCase', 'BinaryEquals'):
        rx = glob_regex(v, ctx, op == 'StringEqualsIgnoreCase', wild=False)
        return rx is not None and bool(rx.fullmatch(x))
    if op == 'StringLike':
        rx = glob_regex(v, ctx, False)
        return rx is not None and bool(rx.fullmatch(x))
    if op in ('ArnEquals', 'ArnLike'):
        return _arn_match(x, v, ctx)
    if op == 'Bool':
        return x.lower() in ('true', 'false') and x.lower() == v.lower()
    if op.startswith('Numeric') or op.startswith('Date'):
        conv = _num if op.startswith('Numeric') else _date
        a, b = conv(x), conv(v)
        return a is not None and b is not None and _CMP[op[7 if op[0] == 'N' else 4:]](a, b)
    if op == 'IpAddress':
        try:
            return ipaddress.ip_address(x) in ipaddress.ip_network(v, strict=False)
        except ValueError:
            return False
    raise ValueError('unknown condition operator ' + op)


def _f_elem(spec, ctx):                     # ["e", op, base, [values]]: one '1' / '0' per value
    op, vals = spec[1], spec[3]
    if op == 'Any':                         # presence test (Null): one '1' per value
        return ['1'] if ctx.get(spec[2]) else []
    return sorted({'1' if any(elem_match(op, x, v, ctx) for v in vals) else '0' for x in ctx.get(spec[2])})


FUNCS.update(g=_f_glob, e=_f_elem)
BASES['g'] = lambda spec: (spec[1],) + tuple(var_keys(spec[3]))
BASES['e'] = lambda spec: (spec[2],) + tuple(k for v in spec[3] for k in var_keys(v))


# ------------------------------------------------------------------ trees without XML
class TB:
    """Builds an XC.PolicyTree directly (the U1 engine consumes it unchanged)."""

    def __init__(self, name):
        self.name, self.nodes, self.atoms, self._ai = name, {}, [], {}

    def atom(self, kind, fn, consts, key, text=''):
        sig = (kind, fn, consts, key)
        i = self._ai.get(sig)
        if i is None:
            i = self._ai[sig] = len(self.atoms)
            self.atoms.append(XC.Atom(i, kind, fn, consts, (key,), (False,), True, text))
        return ('A', i)

    def member(self, key, tokens):
        tokens = tuple(sorted(set(tokens)))
        return self.atom('member', '', tokens, key) if len(tokens) != 1 else self.atom('is_in', '', tokens, key)

    def eq(self, key, const):
        return self.atom('match', 'string-equal', (const,), key)

    def ge(self, key, const):               # const <= value
        return self.atom('match', 'integer-less-than-or-equal', (const,), key)

    def lt(self, key, const):               # value < const
        return self.atom('match', 'integer-greater-than', (const,), key)

    def rule(self, nid, effect, target=TRUE, cond=None, xml_id=None):
        n = XC.RuleNode(nid, xml_id or nid, effect, target, None if cond in (None, TRUE) else cond, '3.0')
        n.obs = ()
        self.nodes[nid] = n
        return nid

    def policy(self, nid, alg, children, target=TRUE, kind='PolicySet', xml_id=None, ordered=False):
        n = XC.PolicyNode(nid, xml_id or nid, kind, alg, 'u2:' + alg, target, list(children), '3.0')
        n.ordered, n.obs = ordered, ()
        self.nodes[nid] = n
        return nid

    def tree(self, root, sources=()):
        keys = sorted({k for a in self.atoms for k in a.keys})
        t = XC.PolicyTree(self.name, list(sources), root, self.nodes, self.atoms, keys, {}, {}, [], {}, [])
        t.ob_keys, t.obligation_total = [], True
        rules = [n for n in self.nodes.values() if isinstance(n, XC.RuleNode)]
        t.stats = {'rules': len(rules), 'permit_rules': sum(r.effect == P for r in rules),
                   'deny_rules': sum(r.effect == D for r in rules), 'nodes': len(self.nodes) - len(rules),
                   'atoms': len(self.atoms), 'keys': len(keys)}
        return t


def constraints(formula, atoms):
    """Set constraints implied by a target: for a conjunct that is a disjunction of
    conjunctions, key k is constrained when every disjunct holds an existential membership
    atom on k (equality Match, is-in, at-least-one-member-of); S is the union of their
    constants.  A non-empty bag of k that misses S makes every such atom false, hence the
    disjunction and the target false.  (XC.target_constraints, extended to member atoms.)"""
    out = []
    conj = formula[2] if formula[0] == 'and' else (formula,)
    for c in conj:
        per = []
        for d in (c[2] if c[0] == 'or' else (c,)):
            eqs = {}
            for t in (d[2] if d[0] == 'and' else (d,)):
                if t[0] == 'A':
                    a = atoms[t[1]]
                    if len(a.keys) == 1 and ((a.kind == 'match' and a.fn in XC.EQUALITY) or a.kind in ('is_in', 'member')):
                        eqs.setdefault(a.keys[0], set()).update(a.consts)
            per.append(eqs)
        common = set(per[0]) if per else set()
        for e in per[1:]:
            common &= set(e)
        for k in sorted(common):
            out.append((k, frozenset().union(*(e[k] for e in per))))
    return tuple(out)


def coarsen(tokens, cap):
    """A weaker token set of at most cap tokens over a closure bag, or None (no constraint).
    Tokens are '=x' (exact) and '^p' (prefix).  Cutting a token to a shorter prefix '^q' is
    sound because the closure bag of every value matching the old token holds '^q' as well."""
    toks = set(tokens)
    if '^' in toks:
        return None
    if cap is not None and len(toks) > cap:
        lo, hi = 0, max(len(t) for t in toks) - 1          # largest L with at most cap tokens
        cut = lambda L: {t if len(t) - 1 <= L else '^' + t[1:1 + L] for t in toks}  # noqa: E731
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if len(cut(mid)) <= cap:
                lo = mid
            else:
                hi = mid - 1
        if lo == 0:
            return None
        toks = cut(lo)
    pref = {t[1:] for t in toks if t[0] == '^'}
    if pref:                                               # drop tokens a shorter prefix covers
        keep = set()
        for t in toks:
            b = t[1:]
            if not any(b[:i] in pref for i in range(len(b) if t[0] == '^' else len(b) + 1)):
                keep.add(t)
        toks = keep
    return frozenset(toks)


def is_closure_key(k):
    return k.category == DCAT and k.attr_id.startswith(('["px"', '["hpx"'))


# ------------------------------------------------------------------ engines
class Engine2(C.Engine):
    """The U1 engine with member-atom constraints, prefix coarsening and per-vertex lift control.

    hcap      None: constraint sets as merged (U1 behaviour); n: closure-key sets are coarsened
              to at most n tokens when merged upwards and when written into a header.
    lift      False: no lifted constraints at all (trie stores, whose vertices carry their own
              one-token targets).  A vertex with attribute no_lift=True never lifts either; one
              with lift_stop=True lifts for its own header only.
    free      raw attributes the enforcement point holds for every request (page accounting)."""

    def __init__(self, tree, xi=(), k=16, mode='ii', ob=True, epoch=b'u2-epoch-0', hcap=None, lift=True, free=()):
        self.hcap, self.do_lift, self.free_bases = hcap, lift, frozenset(free)
        super().__init__(tree, xi, k, mode, ob, epoch)

    def own(self, nid):
        r = self._own.get(nid)
        if r is None:
            r = self._own[nid] = self._coarse(constraints(self.tree.nodes[nid].target, self.tree.atoms))
        return r

    def liftc(self, nid):
        r = self._lift.get(nid)
        if r is None:
            n = self.tree.nodes[nid]
            if not self.do_lift or isinstance(n, XC.RuleNode) or not n.children or getattr(n, 'no_lift', False):
                r = ()
            else:
                r = self._coarse(XC._merge_children([self.cc(n.alg, c) for c in n.children]))
            self._lift[nid] = r
        return r

    def cc(self, palg, cid):
        # lift_stop: the vertex shows its lifted constraints in its own header, but they are not
        # merged into the headers above it (an identity inside an account: the principal already
        # selects it, and the union of the actions of many identities says nothing)
        if getattr(self.tree.nodes[cid], 'lift_stop', False):
            return self.own(cid)
        return super().cc(palg, cid)

    def _coarse(self, cons):
        if self.hcap is None:
            return tuple(cons)
        out = []
        for key, vals in cons:
            if is_closure_key(key):
                if key.attr_id.startswith('["hpx"'):
                    # hash-prefix headers: '=hhhhhh~value' is written as '^hhhhhh' (weaker by a
                    # 2^-24 chance of a foreign value sharing the six digits, and five times shorter)
                    vals = {('^' + t[1:7]) if (t[0] == '=' and len(t) > 8 and t[7] == '~') else t for t in vals}
                vals = coarsen(vals, self.hcap)
                if vals is None:
                    continue
            out.append((key, vals))
        return tuple(out)

    def _cons_json(self, cons):
        return super()._cons_json(self._coarse(cons))

    # ---- page accounting with derived keys: a support page is one raw attribute fetched
    def support_bases(self, read):
        out = set()
        for i in read:
            k = self.keys[i]
            out.update(bases(spec_of(k)) if k.category == DCAT else (C.key_id(k),))
        return out - self.free_bases

    def cost(self, opened, read):
        return len(opened) + len(self.support_bases(read))

    def view_ctx(self, ctx):
        return View(ctx)


def run_cost(e, run):
    """(index pages, fetched raw attributes) of a finished run."""
    return len(run.cut.opened), len(e.support_bases(run.read))


class _KeyTable(dict):
    """key -> index, append-only (pages written earlier keep their key numbers)."""

    def __init__(self, eng):
        super().__init__()
        self.eng = eng

    def __missing__(self, key):
        i = self[key] = len(self.eng.keys)
        self.eng.keys.append(key)
        self.eng.kid.append(C.key_id(key))
        return i


class LiveEngine(Engine2):
    """An engine that follows edits of its tree.

    Edit tree.nodes in place (add, delete or replace vertices, change child lists), then call
    refresh(touched) with the ids of every vertex that was added or whose own definition
    changed, and removed=[...] for deleted ones.  The pages of touched vertices and of all
    their ancestors are rebuilt bottom-up; everything else is reused.  A rebuilt page whose
    bytes are unchanged keeps its hash and is not counted as dirty.  The result is
    bit-identical to a fresh build of the edited tree (checked in test_u2_all)."""

    def __init__(self, tree, xi=(), k=16, mode='ii', hcap=None, lift=True, free=(), epoch=b'u2-live'):
        super().__init__(tree, xi, k, mode, True, epoch, hcap, lift, free)
        self.keys = list(self.keys)
        kt = _KeyTable(self)
        kt.update(self.kidx)
        self.kidx = kt
        self._xi_set = set(self.xi_idx)
        self.users = {}                     # key index -> pages that mention it (request attributes left out:
        for pid, pg in self.pages.items():  # they are known from the start and never read)
            self._use(pid, pg)
        self.depth = _Depth(self)
        self._hc = {}                       # header cache {xid: {parent algorithm: header}}
        self._splits = {}
        for xid, xn in self.nodes.items():
            if xn.kind == 's':
                self._splits.setdefault(xn.ref, []).append(xid)
        self.sem_parent = {}
        for nid, n in tree.nodes.items():
            for c in getattr(n, 'children', ()):
                self.sem_parent[c] = nid

    def _index_vertex(self, nid):
        """(Re)build the index vertices of one semantic vertex: itself and its split pages."""
        n = self.tree.nodes[nid]
        old = self.nodes.get(nid)
        parent = old.parent if old is not None else None
        for xid in [x for x in self._splits.get(nid, ())]:
            self._forget(xid)
        made = []
        rule = isinstance(n, XC.RuleNode)
        xn = self.nodes[nid] = C.XNode(nid, 'r' if rule else 'p', nid, parent, (nid,) if rule else tuple(n.children))
        k = self.k

        def link(child, par):
            if child in self.nodes:
                self.nodes[child].parent = par
            else:
                self._pending_parent[child] = par
            return child

        def rng(lo, hi, par):
            m = hi - lo
            if m == 0:
                return []
            if k == 2:
                if m <= 2:
                    return [link(n.children[i], par) for i in range(lo, hi)]
                mid = lo + (m + 1) // 2
                return [split(lo, mid, par), split(mid, hi, par)]
            if m <= k:
                return [link(n.children[i], par) for i in range(lo, hi)]
            b = [lo + (m * i) // k for i in range(k + 1)]
            return [split(b[i], b[i + 1], par) for i in range(k)]

        def split(lo, hi, par):
            if hi - lo == 1:
                return link(n.children[lo], par)
            xid = f's:{nid}:{lo}-{hi}'
            sx = self.nodes[xid] = C.XNode(xid, 's', nid, par, tuple(n.children[lo:hi]))
            made.append(xid)
            sx.slots = rng(lo, hi, xid)
            return xid

        if not rule:
            xn.slots = rng(0, len(n.children), nid)
            for c in n.children:
                self.sem_parent[c] = nid
        self._splits[nid] = made
        return [nid] + made

    def _header(self, xid, palg):
        hc = getattr(self, '_hc', None)
        if hc is None:                      # during the first full build
            return super()._header(xid, palg)
        d = hc.setdefault(xid, {})
        h = d.get(palg)
        if h is None:
            h = d[palg] = super()._header(xid, palg)
        return h

    def _use(self, pid, pg):
        for k in pg.keys:
            if k not in self._xi_set:
                self.users.setdefault(k, set()).add(pid)

    def _drop_page(self, pid):
        pg = self.pages.pop(pid, None)
        if pg is not None:
            for k in pg.keys:
                u = self.users.get(k)
                if u is not None:
                    u.discard(pid)
        self.raw.pop(pid, None)
        self.xid.pop(pid, None)
        self.parent.pop(pid, None)

    def _forget(self, xid):
        self._hc.pop(xid, None)
        self.nodes.pop(xid, None)
        pid = self.pid.pop(xid, None)
        if pid is not None:
            self._drop_page(pid)
        self.bits.pop(xid, None)
        self.sinfo.pop(xid, None)

    def refresh(self, touched, removed=()):
        """Returns {'dirty': pages whose hash is new, 'rebuilt': pages recomputed, 'removed': ...,
        'pages': pages in the store, 'seconds': ...}."""
        t0 = time.perf_counter()
        self._pending_parent = {}
        before = set(self.pages)
        gone = 0
        for nid in removed:
            for xid in list(self._splits.pop(nid, ())) + [nid]:
                gone += xid in self.pid
                self._forget(xid)
            self._own.pop(nid, None)
            self._lift.pop(nid, None)
            self.sem_parent.pop(nid, None)
        todo = set()
        for nid in touched:
            if nid in self.tree.nodes:
                todo.update(self._index_vertex(nid))
        for child, par in self._pending_parent.items():
            if child in self.nodes:
                self.nodes[child].parent = par
        for xid in list(todo):                       # every ancestor page holds a hash that changes
            y = self.nodes[xid].parent
            while y is not None and y not in todo:
                todo.add(y)
                y = self.nodes[y].parent
        depth = {}

        def dep(xid):
            d = depth.get(xid)
            if d is None:
                par = self.nodes[xid].parent
                d = depth[xid] = 0 if par is None else dep(par) + 1
            return d

        for xid in todo:
            ref = self.nodes[xid].ref
            self._own.pop(ref, None)
            self._lift.pop(ref, None)
        for xid in sorted(todo, key=lambda x: -dep(x)):
            old = self.pid.get(xid)
            self._hc.pop(xid, None)
            if old is not None:
                self._drop_page(old)
            self._page(xid)
            pid = self.pid[xid]
            self._use(pid, self.pages[pid])
            for s in self.pages[pid].slots:
                self.parent[s.child] = pid
        self.root_hdr = self._header(self.rootx, None)
        self.root = A.Slot(self.root_hdr)
        self.free = [i for i in range(len(self.keys)) if i not in self._xi_set]
        after = set(self.pages)
        return {'dirty': len(after - before), 'rebuilt': len(todo), 'removed': len(before - after),
                'pages': len(after), 'seconds': time.perf_counter() - t0}

    def page_depth(self, pid):
        d = 0
        while pid in self.parent:
            pid = self.parent[pid]
            d += 1
        return d


class _Depth:
    """depth[pid] of a live engine, computed from the parent links on demand."""

    def __init__(self, eng):
        self.eng = eng

    def __getitem__(self, pid):
        return self.eng.page_depth(pid)

    def values(self):
        return [self.eng.page_depth(p) for p in self.eng.pages]


def prove_and_check(e, req, ctx, strategy='S1', manifest=None):
    """Cert-Hier on one request, then the unchanged U1 checker on a view recomputed from the
    raw context.  Returns (decision, run, accepted, certificate)."""
    d, _, run, _ = S.prove(e, req, strategy)
    cert = e.certificate(run.cut, req, d, run.read)
    ok, why = A.verify(cert, manifest or e.manifest(), View(ctx))
    return d, run, ok, cert
