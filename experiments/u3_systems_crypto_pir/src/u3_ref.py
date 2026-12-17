import sys; sys.dont_write_bytecode = True
r"""U3 reference verifier of wire v2 in Python.

It is the U1 trusted core, unchanged, behind the v2 decoders:

    v2 bytes --u3_wire--> U1-shaped objects --u1_algebra.Cut (or CutL for rule L)--> verdict

plus what v2 adds around it: the Ed25519 signature of the manifest, the transparency
evidence (C2SP checkpoint, RFC 9162 inclusion and consistency proofs, witness cosignatures),
the Merkle key table, root_inline, and the request view recomputed from the RAW request by
`derive` (prefix closures px / hpx, IAM element and glob tests, Cedar identifier, type and
ancestor closure).  Nothing the prover sends about the request is trusted: a bag in a
support entry is only compared with the one computed here.

The Java and Rust verifiers implement WIRE_SPEC.md independently; this module is what they
are compared with, verdict by verdict and reason code by reason code.
"""
import hashlib
import re

import u1_algebra as A
import u3_crypto as X
import u3_wire as W
from u3_obl import CutL
from u3_wire import Bad


class Unsupported(Exception):
    """A bag cannot be computed inside wire v2.0 (fail closed)."""


# ------------------------------------------------------------------ the request view
def _ascii_lower(s):
    if not s.isascii():
        raise Unsupported('case folding of a non-ASCII string')
    return s.lower()


def _closure(x):
    return ['=' + x] + ['^' + x[:i] for i in range(len(x) + 1)]


def _text(x):
    if isinstance(x, str):
        return x
    if isinstance(x, int) and not isinstance(x, bool):
        return str(x)
    raise Unsupported('value type')


def _strs(bag):
    for x in bag:
        if not isinstance(x, str):
            raise Unsupported('a string is required')
    return bag


def expand(tokens, attrs):
    """Pattern tokens -> [char | 1 (one character) | 2 (any run)], or None: unresolved variable."""
    items = []
    for t in tokens:
        if t[0] == 'V':
            b = attrs.get(t[1], ())
            if len(b) == 1:
                val = b[0]
            elif t[2] is not None and not b:
                val = t[2]
            else:
                return None
            if not isinstance(val, str):
                raise Unsupported('a string is required')
            items.extend(val)
        elif t[2]:
            items.extend(2 if ch == '*' else 1 if ch == '?' else ch for ch in t[1])
        else:
            items.extend(t[1])
    return items


def glob(items, x, fold):
    """Whole-string match of x against items ('*' any run, '?' one character)."""
    if items is None:
        return False
    if fold:
        x = _ascii_lower(x)
        items = [_ascii_lower(c) if isinstance(c, str) else c for c in items]
    i = j = 0
    star, mark = -1, 0
    while j < len(x):
        if i < len(items) and (items[i] == 1 or items[i] == x[j]):
            i += 1
            j += 1
        elif i < len(items) and items[i] == 2:
            star, mark = i, j
            i += 1
        elif star >= 0:
            i, mark = star + 1, mark + 1
            j = mark
        else:
            return False
    while i < len(items) and items[i] == 2:
        i += 1
    return i == len(items)


_NUM = re.compile(r'[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?')
_NCMP = {6: lambda a, b: a == b, 7: lambda a, b: a < b, 8: lambda a, b: a <= b, 9: lambda a, b: a > b, 10: lambda a, b: a >= b}


def _num(s):
    return float(s) if _NUM.fullmatch(s) else None


def _bool_lower(s):
    return ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in s)


def elem(op, x, v, attrs):
    if op == 1:
        return glob(expand(v, attrs), x, False)
    if op == 2:
        return glob(expand(v, attrs), x, True)
    if op == 3:
        return glob(expand(v, attrs), x, False)
    if op == 4:
        xs = x.split(':', 5)
        if len(xs) != 6 or len(v) != 6:
            return False
        for a, part in zip(xs, v):
            if not glob(expand(part, attrs), a, False):
                return False
        return True
    if op == 5:
        xl = _bool_lower(x)
        return xl in ('true', 'false') and xl == _bool_lower(v)
    a, b = _num(x), _num(v)
    return a is not None and b is not None and _NCMP[op](a, b)


def derive(e, attrs, parents):
    """The bag of one key entry, from the raw request alone."""
    k = e[0]
    if k == W.K_RAW:
        return list(attrs.get(e[1], ()))
    if k == W.K_UNSUP:
        raise Unsupported(e[1])
    if k == W.K_PX:
        out = []
        for x in _strs(attrs.get(e[1], ())):
            out += _closure(_ascii_lower(x) if e[2] else x)
        return out
    if k == W.K_HPX:
        out = []
        for x in attrs.get(e[1], ()):
            s = _text(x)
            out += _closure(hashlib.sha256(s.encode('utf-8')).hexdigest()[:6] + '~' + s)
        return out
    if k == W.K_GLOB:
        bag = _strs(attrs.get(e[1], ()))
        if not bag:
            return []
        items = expand(e[3], attrs)
        return sorted({'1' if glob(items, x, e[2]) else '0' for x in bag})
    if k == W.K_ELEM:
        op, bag = e[1], attrs.get(e[2], ())
        if op == 0:
            return ['1'] if bag else []
        return sorted({'1' if any(elem(op, x, v, attrs) for v in e[3]) else '0' for x in _strs(bag)})
    bag = _strs(attrs.get(W.VARS[e[1]], ()))
    if k == W.K_CID:
        return list(bag)
    if k == W.K_CTYPE:
        out = []
        for u in bag:
            i = u.find('::"')
            if i < 0:
                raise Unsupported('entity identifier')
            out.append(u[:i])
        return out
    if k == W.K_ANC:
        seen = set()
        todo = list(bag)
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(parents.get(u, ()))
        return sorted(seen, key=lambda s: s.encode('utf-8'))
    raise Unsupported('key kind')


def bag_key(bag):
    return sorted(W.enc_value(v) for v in bag)


# ------------------------------------------------------------------ epoch state
class Epoch:
    __slots__ = ('man', 'root', 'root_page', 'pin', 'atoms')


def to_page(j, pid, size, atoms):
    pg = A.Page()
    pg.pid, pg.size, pg.kind = pid, size, j['kind']
    pg.alg, pg.ordered, pg.rc = j.get('alg'), bool(j.get('ord', 0)), bool(j.get('rc', 0))
    pg.effect = j.get('effect')
    pg.target = A._formula(j.get('target', True), atoms) if pg.kind != 's' else A.TRUE
    pg.cond = A._formula(j.get('cond'), atoms)
    pg.obs = tuple((o[0], o[1], o[2], tuple((a[0], tuple(a[1])) for a in o[3])) for o in j.get('ob', ()))
    pg.slots = tuple(A.Slot(s) for s in j.get('slots', ()))
    keys = set()
    for a in A.formula_atoms(pg.target) + A.formula_atoms(pg.cond):
        keys.update(a.keys)
    for o in pg.obs:
        keys.update(x[1] for _, x in o[3] if x[0] != 'c')
    for s in pg.slots:
        keys.update(s.con_keys())
    pg.keys = frozenset(keys)
    return pg


def verify_bundle(trust_bytes, bundle_bytes, pin=None):
    """(code, Epoch or None).  pin: None or (size, root) of the last checkpoint this
    enforcement point accepted; with a pin the bundle must prove consistency from it."""
    try:
        trust = W.dec_trust(trust_bytes)
    except Bad:
        return W.R_TRUST, None
    try:
        b = W.dec_bundle(bundle_bytes)
    except Bad:
        return W.R_BUNDLE_PARSE, None
    if not X.ed_verify(trust['publisher'], W.SIGN_CONTEXT + b['manifest'], b['sig']):
        return W.R_SIG, None
    ep = Epoch()
    ep.atoms = {}
    try:
        man = ep.man = W.dec_manifest(b['manifest'])
        ep.root = A.Slot(man['root'])
        ep.root_page = None
        if man['root_page'] is not None:
            if X.page_hash(man['root_page']) != man['root']['h']:
                raise Bad('root page')
            j = W.dec_page(man['root_page'])
            if j['kind'] != man['root']['k']:
                raise Bad('root page kind')
            ep.root_page = j
    except Bad:
        return W.R_MANIFEST, None
    ep.pin = None
    lg = trust['log']
    if lg is not None:
        tr = b['tr']
        if tr is None:
            return W.R_TRANSPARENCY_MISSING, None
        cp = X.parse_checkpoint(tr['checkpoint'])
        if cp is None or cp[0] != lg['origin']:
            return W.R_CHECKPOINT, None
        _, size, root, text, sigs = cp
        lid = X.key_id(lg['origin'], X.SIG_LOG, lg['pk'])
        if not any(n == lg['origin'] and s[:4] == lid and len(s) == 68 and X.ed_verify(lg['pk'], text, s[4:]) for n, s in sigs):
            return W.R_CHECKPOINT, None
        good = 0
        for i, (name, wpk) in enumerate(lg['witnesses']):
            if any(name == n2 and wpk == p2 for n2, p2 in lg['witnesses'][:i]):
                continue                                  # a witness listed twice counts once
            wid = X.key_id(name, X.SIG_COSIG, wpk)
            for n, s in sigs:
                if n == name and s[:4] == wid and len(s) == 76:
                    t = int.from_bytes(s[4:12], 'big')
                    if X.ed_verify(wpk, b'cosignature/v1\ntime %d\n' % t + text, s[12:]):
                        good += 1
                    break
        if good < lg['threshold']:
            return W.R_WITNESS, None
        if not X.verify_inclusion(tr['index'], size, X.leaf_hash(b['manifest']), tr['inclusion'], root):
            return W.R_INCLUSION, None
        if pin is not None:
            c = tr['consistency']
            if c is None or c[0] != pin[0] or not X.verify_consistency(pin[0], size, pin[1], root, c[1]):
                return W.R_CONSISTENCY, None
        ep.pin = (size, root)
    return W.OK, ep


# ------------------------------------------------------------------ certificates
def verify_cert(ep, cert_bytes, req_bytes):
    """(code, decision or None, obligations or None) against a verified epoch."""
    if ep is None:
        return W.R_NO_EPOCH, None, None
    try:
        attrs, parents = W.dec_request(req_bytes)
    except Bad:
        return W.R_REQUEST, None, None
    try:
        c = W.dec_cert(cert_bytes)
    except Bad:
        return W.R_PARSE, None, None
    man = ep.man
    if man['ob_mode'] is not None and c['ob_mode'] != man['ob_mode']:
        return W.R_OBMODE, None, None
    hs = [X.page_hash(p) for p in c['pages']]
    root_h = man['root']['h']
    for i in range(len(hs)):
        if (i and hs[i - 1] >= hs[i]) or (ep.root_page is not None and hs[i] == root_h):
            return W.R_PAGE_ORDER, None, None
    atoms = dict(ep.atoms)
    pages = {}
    try:
        for h, data in zip(hs, c['pages']):
            pages[h] = to_page(W.dec_page(data), h, len(data), atoms)
    except Bad:
        return W.R_PAGE_PARSE, None, None
    if ep.root_page is not None:
        pages[root_h] = to_page(ep.root_page, root_h, len(man['root_page']), atoms)
    root = ep.root
    reach, todo = set(), [root.child]
    while todo:
        pid = todo.pop()
        if pid in pages and pid not in reach:
            reach.add(pid)
            todo.extend(s.child for s in pages[pid].slots)
    if len(reach) != len(pages):
        return W.R_UNLINKED, None, None
    for par in [None] + sorted(reach):
        for s in ([root] if par is None else pages[par].slots):
            ch = pages.get(s.child)
            if ch is not None and (ch.kind != s.kind or (s.kind == 's' and ch.alg != pages[par].alg)):
                return W.R_KIND, None, None
    known = {}
    km = bool(man['flags'] & W.F_KM)
    entries = {}
    for i, proof, bag in c['support']:
        if i >= man['nkeys']:
            return W.R_KEY, None, None
        if km and i not in man['xi_entries']:
            if proof is None:
                return W.R_KEY, None, None
            if not X.verify_inclusion(i, man['nkeys'], X.leaf_hash(W.enc_key(proof[0]), X.D_KEY), proof[1], man['keys_root']):
                return W.R_KEYPROOF, None, None
            entries[i] = proof[0]
        else:
            if proof is not None:
                return W.R_KEY, None, None
            entries[i] = man['xi_entries'][i] if km else man['keys'][i]
    try:
        for i, proof, bag in c['support']:
            mine = derive(entries[i], attrs, parents)
            if bag is not None and bag_key(bag) != bag_key(mine):
                return W.R_BAG, None, None
            known[i] = tuple(mine)
        for i in man['xi']:
            known[i] = tuple(derive(man['xi_entries'][i], attrs, parents))
    except Unsupported:
        return W.R_UNSUPPORTED, None, None
    cut = (CutL if man['flags'] & W.F_OBL else A.Cut)(pages, root)
    cut.opened = reach
    cut.known = known
    d = c['decision']
    try:
        if cut.values() != {d}:
            return W.R_VALUE, None, None
        if c['ob_mode'] is None:
            return W.OK, d, []
        if d not in (A.P, A.D):
            if c['obligations']:
                return W.R_OB_CLAIM, None, None
            return W.OK, d, []
        obs, hint = cut.obligations(d, c['ob_mode'])
    except (TypeError, AttributeError):
        return W.R_ILLTYPED, None, None
    if hint is not None:
        return W.R_OB_OPEN, None, None
    obs = [(k, o, tuple(p)) for k, o, p in obs]
    if obs != c['obligations']:
        return W.R_OB_DIFF, None, None
    return W.OK, d, obs


def ob_digest(obs):
    return hashlib.sha256(W.enc_obligations(obs)).hexdigest()[:16]


def line(code, d=None, obs=None):
    """The verdict line every verifier prints for one frame."""
    return '%d %s %s' % (code, d, ob_digest(obs)) if code == W.OK else str(code)
