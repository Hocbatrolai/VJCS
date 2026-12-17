import sys; sys.dont_write_bytecode = True
r"""U3 cryptographic layer (Python reference; standard library only).

  * SHA-256 with a domain byte, as WIRE_SPEC.md fixes it
        0x00  leaf of an RFC 9162 tree          0x01  interior node of an RFC 9162 tree
        0x02  policy page                       0x03  leaf of a key-table tree
  * Ed25519 (RFC 8032, pure) with ONE verification rule, the same in Python, Java and Rust:
        public key and R are canonical encodings of curve points (y < p; x = 0 with the sign
        bit set is refused, RFC 8032 section 5.1.3 step 4), S < L, and the cofactorless
        equation [S]B = R + [k]A holds as an equation between group elements.
  * RFC 9162 Merkle trees: root, inclusion proof, consistency proof, and their verifiers
    (sections 2.1.3.2 and 2.1.4.2).
  * C2SP tlog-checkpoint notes with an Ed25519 log signature (type 0x01) and Ed25519
    checkpoint cosignatures of witnesses (cosignature/v1, type 0x04).

Signing is here for the publisher, the log and the witnesses of the experiments; a verifier
needs only the verify_* functions.
"""
import base64
import hashlib
import re

# ------------------------------------------------------------------ hashing
D_LEAF, D_NODE, D_PAGE, D_KEY = b'\x00', b'\x01', b'\x02', b'\x03'


def sha256(b):
    return hashlib.sha256(b).digest()


def page_hash(page):
    return hashlib.sha256(D_PAGE + page).digest()


def leaf_hash(data, dom=D_LEAF):
    return hashlib.sha256(dom + data).digest()


def node_hash(a, b):
    return hashlib.sha256(D_NODE + a + b).digest()


# ------------------------------------------------------------------ Ed25519
P25519 = 2 ** 255 - 19
L = 2 ** 252 + 27742317777372353535851937790883648493
_D = -121665 * pow(121666, P25519 - 2, P25519) % P25519
_I = pow(2, (P25519 - 1) // 4, P25519)


def _recover_x(y, sign):
    if y >= P25519:
        return None
    x2 = (y * y - 1) * pow(_D * y * y + 1, P25519 - 2, P25519) % P25519
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (P25519 + 3) // 8, P25519)
    if (x * x - x2) % P25519:
        x = x * _I % P25519
    if (x * x - x2) % P25519:
        return None
    if (x & 1) != sign:
        x = P25519 - x
    return x


_BY = 4 * pow(5, P25519 - 2, P25519) % P25519
_BX = _recover_x(_BY, 0)
BASE = (_BX, _BY, 1, _BX * _BY % P25519)
IDENT = (0, 1, 1, 0)


def pt_add(a, b):
    x1, y1, z1, t1 = a
    x2, y2, z2, t2 = b
    A = (y1 - x1) * (y2 - x2) % P25519
    B = (y1 + x1) * (y2 + x2) % P25519
    C = 2 * t1 * t2 * _D % P25519
    Dd = 2 * z1 * z2 % P25519
    E, F, G, H = B - A, Dd - C, Dd + C, B + A
    return E * F % P25519, G * H % P25519, F * G % P25519, E * H % P25519


def pt_mul(s, pt):
    q = IDENT
    while s > 0:
        if s & 1:
            q = pt_add(q, pt)
        pt = pt_add(pt, pt)
        s >>= 1
    return q


def pt_eq(a, b):
    return (a[0] * b[2] - b[0] * a[2]) % P25519 == 0 and (a[1] * b[2] - b[1] * a[2]) % P25519 == 0


def pt_enc(pt):
    zi = pow(pt[2], P25519 - 2, P25519)
    x, y = pt[0] * zi % P25519, pt[1] * zi % P25519
    return (y | ((x & 1) << 255)).to_bytes(32, 'little')


def pt_dec(b):
    """Canonical decoding; None for a non-canonical or off-curve encoding."""
    if len(b) != 32:
        return None
    y = int.from_bytes(b, 'little')
    sign = y >> 255
    y &= (1 << 255) - 1
    x = _recover_x(y, sign)
    if x is None:
        return None
    return x, y, 1, x * y % P25519


def _h512(b):
    return int.from_bytes(hashlib.sha512(b).digest(), 'little')


def ed_secret(seed):
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], 'little')
    a &= (1 << 254) - 8
    a |= 1 << 254
    return a, h[32:]


def ed_public(seed):
    return pt_enc(pt_mul(ed_secret(seed)[0], BASE))


def ed_sign(seed, msg):
    a, prefix = ed_secret(seed)
    A = pt_enc(pt_mul(a, BASE))
    r = _h512(prefix + msg) % L
    R = pt_enc(pt_mul(r, BASE))
    k = _h512(R + A + msg) % L
    return R + ((r + k * a) % L).to_bytes(32, 'little')


def ed_verify(pk, msg, sig):
    """The one rule: canonical A and R, S < L, cofactorless group equation."""
    if len(pk) != 32 or len(sig) != 64:
        return False
    A, R = pt_dec(pk), pt_dec(sig[:32])
    if A is None or R is None:
        return False
    s = int.from_bytes(sig[32:], 'little')
    if s >= L:
        return False
    k = _h512(sig[:32] + pk + msg) % L
    return pt_eq(pt_mul(s, BASE), pt_add(R, pt_mul(k, A)))


def rfc8032_vectors(path):
    """The test vectors of RFC 8032 section 7: dicts with alg, secret, public, message,
    signature and, for Ed25519ctx / Ed25519ph / Ed448, context.  Page breaks of the RFC text
    that fall inside a hexadecimal block are skipped."""
    tags = {'SECRET KEY': 'secret', 'PUBLIC KEY': 'public', 'MESSAGE': 'message', 'CONTEXT': 'context',
            'SIGNATURE': 'signature'}
    out, rec, field, want_alg = [], None, None, False
    for raw in open(path, encoding='utf-8').read().replace('\x0c', '').split('\n'):
        t = raw.strip()
        if not t or '[Page' in t or t.startswith('RFC 8032'):
            continue
        if t == 'ALGORITHM:':
            rec = {'alg': None, 'secret': '', 'public': '', 'message': '', 'context': '', 'signature': ''}
            out.append(rec)
            want_alg, field = True, None
            continue
        if rec is None:
            continue
        if want_alg:
            rec['alg'], want_alg = t, False
            continue
        hit = [v for k, v in tags.items() if t.startswith(k)]
        if hit:
            field = hit[0]
            continue
        if field and all(c in '0123456789abcdef' for c in t):
            rec[field] += t
        else:
            field = None
            if t.startswith('-----TEST') or re.match(r'^[0-9]+\.', t):
                rec = None if not t.startswith('-----TEST') else rec
    for r in out:
        for k in ('secret', 'public', 'message', 'context', 'signature'):
            r[k] = bytes.fromhex(r[k])
    return out


# ------------------------------------------------------------------ RFC 9162 Merkle trees
def _split(n):
    k = 1
    while k * 2 < n:
        k *= 2
    return k


class Tree:
    """An append-only RFC 9162 tree over leaf hashes (level cache: O(log n) per proof)."""

    def __init__(self, leaf_hashes=()):
        self.leaves = list(leaf_hashes)
        self._c = {}

    def append(self, lh):
        self.leaves.append(lh)
        return len(self.leaves) - 1

    def _mth(self, lo, hi):
        n = hi - lo
        if n == 1:
            return self.leaves[lo]
        key = (lo, hi)
        r = self._c.get(key)
        if r is None:
            k = _split(n)
            r = node_hash(self._mth(lo, lo + k), self._mth(lo + k, hi))
            if n == 2 * k:                           # a complete subtree never changes: cache it
                self._c[key] = r
        return r

    def root(self, n=None):
        n = len(self.leaves) if n is None else n
        return hashlib.sha256(b'').digest() if n == 0 else self._mth(0, n)

    def inclusion(self, m, n=None):
        n = len(self.leaves) if n is None else n
        out, lo, hi = [], 0, n
        while hi - lo > 1:
            k = _split(hi - lo)
            if m < lo + k:
                out.append(self._mth(lo + k, hi))
                hi = lo + k
            else:
                out.append(self._mth(lo, lo + k))
                lo = lo + k
        return out[::-1]

    def consistency(self, m, n=None):
        n = len(self.leaves) if n is None else n
        if m == 0 or m == n:
            return []

        def sub(m, lo, hi, b):
            if m == hi - lo:
                return [] if b else [self._mth(lo, hi)]
            k = _split(hi - lo)
            if m <= k:
                return sub(m, lo, lo + k, b) + [self._mth(lo + k, hi)]
            return sub(m - k, lo + k, hi, False) + [self._mth(lo, lo + k)]

        return sub(m, 0, n, True)


def verify_inclusion(index, size, lh, proof, root):
    if index >= size:
        return False
    fn, sn, r = index, size - 1, lh
    for p in proof:
        if sn == 0:
            return False
        if (fn & 1) or fn == sn:
            r = node_hash(p, r)
            if not fn & 1:
                while fn and not fn & 1:
                    fn >>= 1
                    sn >>= 1
        else:
            r = node_hash(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == root


def verify_consistency(first, second, h1, h2, proof):
    if first > second:
        return False
    if first == second:
        return not proof and h1 == h2
    if first == 0:
        return not proof
    path = list(proof)
    if first & (first - 1) == 0:
        path.insert(0, h1)
    if not path:
        return False
    fn, sn = first - 1, second - 1
    while fn & 1:
        fn >>= 1
        sn >>= 1
    fr = sr = path[0]
    for c in path[1:]:
        if sn == 0:
            return False
        if (fn & 1) or fn == sn:
            fr, sr = node_hash(c, fr), node_hash(c, sr)
            if not fn & 1:
                while fn and not fn & 1:
                    fn >>= 1
                    sn >>= 1
        else:
            sr = node_hash(sr, c)
        fn >>= 1
        sn >>= 1
    return fr == h1 and sr == h2 and sn == 0


# ------------------------------------------------------------------ C2SP checkpoints
DASH = '— '
SIG_LOG, SIG_COSIG = b'\x01', b'\x04'


def b64(b):
    return base64.b64encode(b).decode('ascii')


def b64d(s):
    """Canonical base64 (RFC 4648 section 3.5): None unless re-encoding gives the same text."""
    try:
        raw = base64.b64decode(s.encode('ascii'), validate=True)
    except Exception:
        return None
    return raw if b64(raw) == s else None


def key_id(name, typ, pk):
    return sha256(name.encode('utf-8') + b'\n' + typ + pk)[:4]


def note_text(origin, size, root):
    return f'{origin}\n{size}\n{b64(root)}\n'


def sign_checkpoint(origin, size, root, log_seed, witnesses=(), time=0):
    """Signed note: text, blank line, the log's Ed25519 signature, one cosignature per witness
    (name, seed)."""
    text = note_text(origin, size, root)
    msg = text.encode('utf-8')
    pk = ed_public(log_seed)
    lines = [DASH + origin + ' ' + b64(key_id(origin, SIG_LOG, pk) + ed_sign(log_seed, msg))]
    for name, seed in witnesses:
        wpk = ed_public(seed)
        cos = ed_sign(seed, f'cosignature/v1\ntime {time}\n'.encode('ascii') + msg)
        lines.append(DASH + name + ' ' + b64(key_id(name, SIG_COSIG, wpk) + time.to_bytes(8, 'big') + cos))
    return (text + '\n' + '\n'.join(lines) + '\n').encode('utf-8')


def _decimal(s):
    if not s or not s.isascii() or not s.isdigit() or (len(s) > 1 and s[0] == '0') or len(s) > 18:
        return None
    return int(s)


def parse_checkpoint(note):
    """bytes -> (origin, size, root, text bytes, [(name, blob)]) or None.  Exactly three text
    lines (extension lines are refused), then a blank line and at least one signature line."""
    try:
        s = note.decode('utf-8')
    except UnicodeDecodeError:
        return None
    cut = s.find('\n\n')
    if cut < 0 or not s.endswith('\n'):
        return None
    text, tail = s[:cut + 1], s[cut + 2:]
    lines = text[:-1].split('\n')
    if len(lines) != 3 or not lines[0]:
        return None
    size, root = _decimal(lines[1]), b64d(lines[2])
    if size is None or root is None or len(root) != 32:
        return None
    sigs = []
    for ln in tail[:-1].split('\n'):
        if not ln.startswith(DASH):
            return None
        parts = ln[len(DASH):].split(' ')
        if len(parts) != 2 or not parts[0]:
            return None
        blob = b64d(parts[1])
        if blob is None or len(blob) < 5:
            return None
        sigs.append((parts[0], blob))
    if not sigs or len({(n, b[:4]) for n, b in sigs}) != len(sigs):
        return None
    return lines[0], size, root, text.encode('utf-8'), sigs


def verify_checkpoint(note, origin, log_pk, witnesses, threshold):
    """(size, root) when the note is for `origin`, carries a valid log signature and valid
    cosignatures of at least `threshold` distinct trusted witnesses [(name, pk)]; else None.
    Signature lines of unknown keys are ignored, as the signed-note format prescribes."""
    cp = parse_checkpoint(note)
    if cp is None or cp[0] != origin:
        return None
    _, size, root, text, sigs = cp
    lid = key_id(origin, SIG_LOG, log_pk)
    if not any(n == origin and b[:4] == lid and len(b) == 68 and ed_verify(log_pk, text, b[4:]) for n, b in sigs):
        return None
    good = 0
    for name, wpk in witnesses:
        wid = key_id(name, SIG_COSIG, wpk)
        for n, b in sigs:
            if n == name and b[:4] == wid and len(b) == 76:
                t = int.from_bytes(b[4:12], 'big')
                if ed_verify(wpk, b'cosignature/v1\ntime %d\n' % t + text, b[12:]):
                    good += 1
                break
    return (size, root) if good >= threshold else None
