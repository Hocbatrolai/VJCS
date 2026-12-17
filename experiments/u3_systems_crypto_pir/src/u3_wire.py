import sys; sys.dont_write_bytecode = True
r"""U3 wire format v2 (binary, canonical): encoders, strict decoders, U1-JSON transcoding.

The normative text is WIRE_SPEC.md; this module is its Python reference.  It imports
nothing of U1 / U2 (the transcoders take plain JSON objects and key-identifier strings), so
it can be read next to StandaloneVerifier.java and verifier.rs.

  primitives   u8, uv (unsigned LEB128, minimal, < 2^63), bytes = uv n + n bytes,
               str = bytes holding well-formed UTF-8, h32 = 32 raw bytes
  objects      Value, Formula, Slot, Page, KeyEntry, Manifest, Bundle, Trust, Certificate,
               RawRequest, and the frames of the verifier test streams
"""
import json
import re
import struct
from datetime import date

from u3_crypto import page_hash

# ------------------------------------------------------------------ reason codes
OK = 0
R_PARSE, R_OBMODE, R_PAGE_PARSE, R_PAGE_ORDER, R_UNLINKED, R_KIND, R_KEY, R_KEYPROOF = 1, 2, 3, 4, 5, 6, 7, 8
R_UNSUPPORTED, R_BAG, R_ILLTYPED, R_VALUE, R_OB_CLAIM, R_OB_OPEN, R_OB_DIFF, R_REQUEST = 9, 10, 11, 12, 13, 14, 15, 16
R_BUNDLE_PARSE, R_SIG, R_MANIFEST, R_TRANSPARENCY_MISSING, R_CHECKPOINT, R_WITNESS = 20, 21, 22, 23, 24, 25
R_INCLUSION, R_CONSISTENCY, R_NO_EPOCH, R_TRUST = 26, 27, 28, 29
REASON = {v: k for k, v in list(globals().items()) if k.startswith('R_') or k == 'OK'}

STATES = ['NA', 'P', 'D', 'IP', 'ID', 'IDP', 'N', 'E', '1:NA', '1:P', '1:D', '1:IP', '1:ID', '1:IDP']
SBIT = {s: i for i, s in enumerate(STATES)}
ALGS = ['DO', 'PO', 'FA', 'OOA', 'DUP', 'PUD', 'LDO_R', 'LPO_R', 'LDO_P', 'LPO_P']
KINDS = ['r', 'p', 's']
V6MASK = 0x3F
DOMAIN = {'DO': 0x3F, 'PO': 0x3F, 'FA': 0x3F, 'DUP': 0x3F, 'PUD': 0x3F, 'OOA': 0x3FC0,
          'LDO_R': 0b101111, 'LPO_R': 0b110111, 'LDO_P': 0b000111, 'LPO_P': 0b100111}


def mask_bits(states):
    m = 0
    for x in states:
        m |= 1 << SBIT[x]
    return m
AKINDS = ['match', 'cmp1', 'is_in', 'member', 'any_of_any', 'bool1']
FNS = ['', 'string-equal', 'boolean-equal', 'integer-equal', 'double-equal', 'date-equal', 'anyURI-equal',
       'dateTime-equal', 'time-equal', 'string-equal-ignore-case'] + \
      [t + s for t in ('integer', 'double', 'date', 'string')
       for s in ('-greater-than', '-less-than', '-greater-than-or-equal', '-less-than-or-equal')]
OB_MODES = [None, 'first', 'all', 'fc']
HMODES = ['naive', 'i', 'ii']
F_S1D, F_RI, F_OBL, F_KM = 1, 2, 4, 8
MAGIC_PAGE, MAGIC_MAN, MAGIC_BUNDLE, MAGIC_TRUST, MAGIC_CERT, MAGIC_REQ = b'P2', b'CHM2', b'CHB2', b'CHT2', b'CHC2', b'CHR2'
SIGN_CONTEXT = b'u3/manifest/v2\n'
# key entries
K_RAW, K_PX, K_HPX, K_GLOB, K_ELEM, K_CID, K_CTYPE, K_ANC, K_UNSUP = range(9)
OPS = ['Any', 'StringEquals', 'StringEqualsIgnoreCase', 'StringLike', 'Arn', 'Bool', 'NumericEquals',
       'NumericLessThan', 'NumericLessThanEquals', 'NumericGreaterThan', 'NumericGreaterThanEquals']
OP_OF = {n: i for i, n in enumerate(OPS)}
OP_OF.update(BinaryEquals=1, ArnEquals=4, ArnLike=4)
VARS = ['principal', 'action', 'resource']


class Bad(Exception):
    """A strict decoder met bytes outside the format."""


# ------------------------------------------------------------------ primitives
def uv(n):
    if n < 0 or n >> 63:
        raise ValueError('uv out of range')
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def bs(b):
    return uv(len(b)) + b


def st(s):
    return bs(s.encode('utf-8'))


class Rd:
    """Strict reader.  Every method raises Bad on malformed input."""
    __slots__ = ('b', 'i', 'n')

    def __init__(self, b, i=0, n=None):
        self.b, self.i, self.n = b, i, len(b) if n is None else n

    def u8(self):
        if self.i >= self.n:
            raise Bad('eof')
        v = self.b[self.i]
        self.i += 1
        return v

    def uv(self):
        v, sh = 0, 0
        for cnt in range(9):
            c = self.u8()
            v |= (c & 0x7F) << sh
            if not c & 0x80:
                if c == 0 and cnt > 0:
                    raise Bad('non-minimal uv')
                return v
            sh += 7
        raise Bad('uv too long')

    def idx(self):
        v = self.uv()
        if v > 0x7FFFFFFF:
            raise Bad('index')
        return v

    def take(self, k):
        if k < 0 or self.n - self.i < k:
            raise Bad('eof')
        v = self.b[self.i:self.i + k]
        self.i += k
        return bytes(v)

    def bytes(self):
        return self.take(self.uv())

    def str(self):
        try:
            return self.bytes().decode('utf-8')
        except UnicodeDecodeError:
            raise Bad('utf-8')

    def count(self, unit=1):
        """A count whose items take at least `unit` bytes each (stops length bombs early)."""
        k = self.uv()
        if k * unit > self.n - self.i:
            raise Bad('count')
        return k

    def end(self):
        if self.i != self.n:
            raise Bad('trailing bytes')


# ------------------------------------------------------------------ values
def enc_value(v):
    if isinstance(v, list):                       # U1 JSON form of a date
        v = date.fromisoformat(v[1])
    if isinstance(v, str):
        return b'\x01' + st(v)
    if v is True or v is False:
        return b'\x02' + (b'\x01' if v else b'\x00')
    if isinstance(v, int):
        if not -(1 << 62) <= v < (1 << 62):
            raise ValueError('integer out of range')
        return b'\x03' + uv((v << 1) ^ (v >> 63))
    if isinstance(v, date):
        return b'\x05' + v.isoformat().encode('ascii')
    raise ValueError('value type outside wire v2: %r' % type(v))


_DATE = re.compile(rb'\d{4}-\d{2}-\d{2}')


def dec_value(r):
    t = r.u8()
    if t == 1:
        return r.str()
    if t == 2:
        b = r.u8()
        if b > 1:
            raise Bad('bool')
        return b == 1
    if t == 3:
        z = r.uv()
        return (z >> 1) ^ -(z & 1)
    if t == 5:
        raw = r.take(10)
        if not _DATE.fullmatch(raw):
            raise Bad('date')
        try:
            return date.fromisoformat(raw.decode('ascii'))
        except ValueError:
            raise Bad('date')
    raise Bad('value tag')


def enc_values(vs, sort=False):
    items = [enc_value(v) for v in vs]
    if sort:
        items = sorted(set(items))
    return uv(len(items)) + b''.join(items)


def dec_values(r):
    return [dec_value(r) for _ in range(r.count(2))]


def jval(v):
    """Python value -> U1 JSON form."""
    return ['date', v.isoformat()] if isinstance(v, date) else v


# ------------------------------------------------------------------ formulas
def enc_formula(f):
    if f is True:
        return b'\x00'
    tag = f[0]
    if tag == 'a':
        _, kind, fn, consts, keys, mbp, cf = f
        if fn == 'string-equal-ignore-case':
            raise ValueError('string-equal-ignore-case is outside wire v2.0 (Unicode case mapping)')
        return (b'\x01' + bytes([AKINDS.index(kind), FNS.index(fn)]) + enc_values(consts) + bytes([len(keys)])
                + b''.join(uv(k) for k in keys) + bytes([sum(int(bool(m)) << i for i, m in enumerate(mbp)), int(bool(cf))]))
    if tag == 'not':
        return b'\x02' + enc_formula(f[1])
    return (b'\x03' if tag == 'and' else b'\x04') + uv(len(f) - 1) + b''.join(enc_formula(p) for p in f[1:])


def dec_formula(r, depth=0):
    if depth > 64:
        raise Bad('formula depth')
    t = r.u8()
    if t == 0:
        return True
    if t == 1:
        kind, fn = r.u8(), r.u8()
        if kind >= len(AKINDS) or fn >= len(FNS) or fn == 9:
            raise Bad('atom')
        consts = dec_values(r)
        nk = r.u8()
        if nk != (2 if kind == 4 else 1):
            raise Bad('atom keys')
        keys = [r.idx() for _ in range(nk)]
        mbp, cf = r.u8(), r.u8()
        if mbp >> nk or cf > 1:
            raise Bad('atom flags')
        if (kind in (0, 1, 4) and fn == 0) or (kind in (0, 1, 2) and not consts):
            raise Bad('atom shape')
        return ['a', AKINDS[kind], FNS[fn], [jval(c) for c in consts], keys, [(mbp >> i) & 1 for i in range(nk)], cf]
    if t == 2:
        return ['not', dec_formula(r, depth + 1)]
    if t in (3, 4):
        return ['and' if t == 3 else 'or'] + [dec_formula(r, depth + 1) for _ in range(r.count())]
    raise Bad('formula tag')


# ------------------------------------------------------------------ slots and pages
def enc_mask(states):
    m = 0
    for s in states:
        m |= 1 << SBIT[s]
    return struct.pack('>H', m)


def dec_mask(r):
    m = struct.unpack('>H', r.take(2))[0]
    if m >> len(STATES):
        raise Bad('mask')
    return [s for i, s in enumerate(STATES) if (m >> i) & 1]


def enc_cons(cons):
    return uv(len(cons)) + b''.join(uv(k) + enc_values(vs, sort=True) for k, vs in cons)


def dec_cons(r):
    return [[r.idx(), [jval(v) for v in dec_values(r)]] for _ in range(r.count(2))]


def enc_slot(s, child):
    """s: U1 slot header (JSON); child: the 32-byte v2 hash of the child page."""
    lift = s.get('lift', [])
    if bool(lift) != ('lm' in s):
        raise ValueError('slot: lift and lm must come together')
    ob = s.get('ob', [0, 0])
    out = child + bytes([KINDS.index(s['k'])]) + enc_mask(s['m']) + bytes([int(bool(ob[0])) | int(bool(ob[1])) << 1])
    out += enc_cons(s.get('own', [])) + enc_cons(lift)
    if lift:
        out += enc_mask(s['lm'])
    return out


def dec_slot(r):
    child, kind = r.take(32), r.u8()
    if kind > 2:
        raise Bad('slot kind')
    s = {'h': child, 'k': KINDS[kind], 'm': dec_mask(r)}
    ob = r.u8()
    if ob > 3:
        raise Bad('ob bits')
    s['ob'] = [ob & 1, ob >> 1]
    own, lift = dec_cons(r), dec_cons(r)
    if own:
        s['own'] = own
    if lift:
        s['lift'] = lift
        s['lm'] = dec_mask(r)
    return s


_XK = ['c', 'd', '1']


def enc_obs(obs):
    out = uv(len(obs))
    for kind, oid, eff, assigns in obs:
        out += kind.encode('ascii') + st(oid) + bytes([1 if eff == 'P' else 2]) + uv(len(assigns))
        for aid, x in assigns:
            out += st(aid) + bytes([_XK.index(x[0])])
            out += st(x[1]) if x[0] == 'c' else uv(x[1]) + bytes([int(bool(x[2]))])
    return out


def dec_obs(r):
    out = []
    for _ in range(r.count(4)):
        kind, oid, eff = r.u8(), r.str(), r.u8()
        if kind not in (0x4F, 0x41) or eff not in (1, 2):
            raise Bad('obligation')
        assigns = []
        for _ in range(r.count(3)):
            aid, xk = r.str(), r.u8()
            if xk == 0:
                assigns.append([aid, ['c', r.str()]])
            elif xk in (1, 2):
                key, fl = r.idx(), r.u8()
                if fl > 1:
                    raise Bad('assign flag')
                assigns.append([aid, [_XK[xk], key, fl]])
            else:
                raise Bad('assign kind')
        out.append([chr(kind), oid, 'P' if eff == 1 else 'D', assigns])
    return out


def enc_page(j, hmap):
    """U1 page (JSON object) -> v2 bytes; hmap: U1 pid (hex) -> v2 hash of every child."""
    kind = j['kind']
    flags = (1 if 'target' in j else 0) | (2 if j.get('cond') is not None else 0) | (4 if j.get('ord') else 0) | (8 if j.get('rc') else 0)
    out = MAGIC_PAGE + bytes([KINDS.index(kind)]) + bytes.fromhex(j['salt']) + bytes([flags])
    if kind == 'r':
        out += bytes([1 if j['effect'] == 'P' else 2])
    else:
        out += bytes([ALGS.index(j['alg'])])
    if kind != 's':
        if 'target' in j:
            out += enc_formula(j['target'])
        if j.get('cond') is not None:
            out += enc_formula(j['cond'])
        out += enc_obs(j.get('ob', []))
    if kind != 'r':
        out += uv(len(j['slots'])) + b''.join(enc_slot(s, hmap[s['h']]) for s in j['slots'])
    return out


def dec_page(data):
    """v2 page bytes -> U1-shaped JSON object (child hashes as 32-byte values)."""
    r = Rd(data)
    if r.take(2) != MAGIC_PAGE:
        raise Bad('page magic')
    kind = r.u8()
    if kind > 2:
        raise Bad('page kind')
    j = {'kind': KINDS[kind], 'salt': r.take(16).hex()}
    flags = r.u8()
    if flags >> 4 or (kind == 2 and flags) or (kind != 1 and flags & 12) or (kind != 0 and flags & 2):
        raise Bad('page flags')
    if kind == 0:
        eff = r.u8()
        if eff not in (1, 2):
            raise Bad('effect')
        j['effect'] = 'P' if eff == 1 else 'D'
    else:
        a = r.u8()
        if a >= len(ALGS):
            raise Bad('algorithm')
        j['alg'] = ALGS[a]
    if kind != 2:
        if flags & 1:
            j['target'] = dec_formula(r)
        if flags & 2:
            j['cond'] = dec_formula(r)
        obs = dec_obs(r)
        if obs:
            j['ob'] = obs
        if flags & 4:
            j['ord'] = 1
        if flags & 8:
            j['rc'] = 1
    if kind != 0:
        j['slots'] = [dec_slot(r) for _ in range(r.count(38))]
        dom = DOMAIN[j['alg']]
        for sl in j['slots']:
            if (mask_bits(sl['m']) | mask_bits(sl.get('lm', ()))) & ~dom:
                raise Bad('mask outside the state space of the algorithm')
    r.end()
    return j


def transcode_pages(pages, roots):
    """{U1 pid: U1 canonical JSON bytes or text} -> ({v2 hash: v2 bytes}, {U1 pid: v2 hash}).
    Children are encoded before parents (post-order from `roots`); pages that are not
    reachable from a root are transcoded as well if all their children are present."""
    js = {pid: json.loads(p) for pid, p in pages.items()}
    hmap, out = {}, {}

    def visit(pid):
        stack = [(pid, False)]
        while stack:
            p, done = stack.pop()
            if p in hmap:
                continue
            j = js[p]
            if done:
                data = enc_page(j, hmap)
                h = page_hash(data)
                hmap[p], out[h] = h, data
            else:
                stack.append((p, True))
                stack.extend((s['h'], False) for s in j.get('slots', ()) if s['h'] not in hmap)

    for r in roots:
        visit(r)
    for pid in sorted(js):
        if pid not in hmap:
            visit(pid)
    return out, hmap


# ------------------------------------------------------------------ key entries
_VAR = re.compile(r'\$\{([^}]*)\}')


def pattern_tokens(pattern, wild):
    """[('L', text, wild flag) | ('V', key, default or None)] -- the U2 reading of an IAM
    pattern (u2_common.var_parts), done once by the publisher so that a verifier never
    parses `${...}`."""
    out, pos = [], 0
    for m in _VAR.finditer(pattern):
        if m.start() > pos:
            out.append(('L', pattern[pos:m.start()], wild))
        body = m.group(1)
        if body in ('*', '?', '$'):
            out.append(('L', body, False))
        else:
            key, _, dflt = body.partition(',')
            dflt = dflt.strip()
            out.append(('V', key.strip().lower(), dflt[1:-1] if len(dflt) >= 2 and dflt[0] == dflt[-1] == "'" else None))
        pos = m.end()
    if pos < len(pattern):
        out.append(('L', pattern[pos:], wild))
    return out


def enc_pattern(toks):
    out = uv(len(toks))
    for t in toks:
        if t[0] == 'L':
            out += b'\x00' + st(t[1]) + bytes([int(bool(t[2]))])
        else:
            out += b'\x01' + st(t[1]) + (b'\x00' if t[2] is None else b'\x01' + st(t[2]))
    return out


def dec_pattern(r):
    toks = []
    for _ in range(r.count(2)):
        t = r.u8()
        if t == 0:
            text, w = r.str(), r.u8()
            if w > 1:
                raise Bad('pattern flag')
            toks.append(('L', text, bool(w)))
        elif t == 1:
            key, h = r.str(), r.u8()
            if h > 1:
                raise Bad('pattern flag')
            toks.append(('V', key, r.str() if h else None))
        else:
            raise Bad('pattern token')
    return toks


def split_arn(v):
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


def key_entry(kid):
    """Global key identifier of U1 / U2 (a string) -> decoded key entry (a tuple).

    A derived key 'u2|[fn, ...]|dtype|D' becomes the entry of its function; every other key
    is RAW under its own identifier.  Functions outside wire v2.0 (IAM Date*, IpAddress) are
    carried as UNSUP: a verifier that needs their bag refuses the certificate."""
    if not kid.startswith('u2|'):
        return (K_RAW, kid)
    spec = json.loads(kid.split('|', 1)[1].rsplit('|', 2)[0])
    fn = spec[0]
    if fn == 'raw':
        return (K_RAW, spec[1])
    if fn == 'cl':
        return (K_RAW, 'cl:' + spec[1])
    if fn == 'px':
        return (K_PX, spec[1], bool(spec[2]))
    if fn == 'hpx':
        return (K_HPX, spec[1])
    if fn == 'g':
        return (K_GLOB, spec[1], bool(spec[2]), tuple(pattern_tokens(spec[3], True)))
    if fn in ('cid', 'ctype', 'anc'):
        return ({'cid': K_CID, 'ctype': K_CTYPE, 'anc': K_ANC}[fn], VARS.index(spec[1]))
    if fn == 'e':
        op, base, vals = spec[1], spec[2], spec[3]
        if op not in OP_OF or not all(isinstance(v, str) for v in vals):
            return (K_UNSUP, kid)
        o = OP_OF[op]
        if o in (1, 2, 3):
            vals = tuple(tuple(pattern_tokens(v, o == 3)) for v in vals)
        elif o == 4:
            vals = tuple(tuple(tuple(pattern_tokens(part, True)) for part in split_arn(v)) for v in vals)
        else:
            vals = tuple(vals)
        return (K_ELEM, o, base, vals)
    return (K_UNSUP, kid)


def enc_key(e):
    k = e[0]
    if k in (K_RAW, K_UNSUP, K_HPX):
        return bytes([k]) + st(e[1])
    if k == K_PX:
        return bytes([k]) + st(e[1]) + bytes([int(e[2])])
    if k == K_GLOB:
        return bytes([k]) + st(e[1]) + bytes([int(e[2])]) + enc_pattern(e[3])
    if k in (K_CID, K_CTYPE, K_ANC):
        return bytes([k, e[1]])
    op, base, vals = e[1], e[2], e[3]
    out = bytes([k, op]) + st(base) + uv(len(vals))
    for v in vals:
        if op in (1, 2, 3):
            out += enc_pattern(v)
        elif op == 4:
            out += uv(len(v)) + b''.join(enc_pattern(p) for p in v)
        else:
            out += st(v)
    return out


def dec_key(r):
    k = r.u8()
    if k in (K_RAW, K_UNSUP, K_HPX):
        return (k, r.str())
    if k in (K_PX, K_GLOB):
        base, fold = r.str(), r.u8()
        if fold > 1:
            raise Bad('fold')
        return (k, base, bool(fold)) if k == K_PX else (k, base, bool(fold), tuple(dec_pattern(r)))
    if k in (K_CID, K_CTYPE, K_ANC):
        v = r.u8()
        if v > 2:
            raise Bad('var')
        return (k, v)
    if k == K_ELEM:
        op = r.u8()
        if op >= len(OPS):
            raise Bad('op')
        base, vals = r.str(), []
        for _ in range(r.count()):
            if op in (1, 2, 3):
                vals.append(tuple(dec_pattern(r)))
            elif op == 4:
                vals.append(tuple(tuple(dec_pattern(r)) for _ in range(r.count())))
            else:
                vals.append(r.str())
        return (k, op, base, tuple(vals))
    raise Bad('key kind')


# ------------------------------------------------------------------ manifest, bundle, trust
def enc_manifest(m):
    """m: {'store', 'epoch', 'recorded_at', 'k', 'hmode', 'ob_mode', 'flags', 'token_cap', 'root': U1 slot
    with a 32-byte 'h', 'keys': [entry] | None, 'nkeys', 'keys_root', 'xi': [index], 'xi_entries': {index: entry},
    'root_page': bytes | None}"""
    fl = m['flags']
    out = MAGIC_MAN + st(m['store']) + uv(m['epoch']) + uv(m['recorded_at']) + bytes([m['k'], HMODES.index(m['hmode']),
                                                                                    OB_MODES.index(m.get('ob_mode')), fl])
    out += uv(m.get('token_cap', 0)) + enc_slot(m['root'], m['root']['h']) + uv(m['nkeys'])
    if fl & F_KM:
        out += m['keys_root'] + uv(len(m['xi'])) + b''.join(uv(i) + enc_key(m['xi_entries'][i]) for i in m['xi'])
    else:
        out += b''.join(enc_key(e) for e in m['keys']) + uv(len(m['xi'])) + b''.join(uv(i) for i in m['xi'])
    if fl & F_RI:
        out += bs(m['root_page'])
    return out


def dec_manifest(data):
    r = Rd(data)
    if r.take(4) != MAGIC_MAN:
        raise Bad('manifest magic')
    m = {'store': r.str(), 'epoch': r.uv(), 'recorded_at': r.uv()}
    k, hm, om, fl = r.u8(), r.u8(), r.u8(), r.u8()
    if hm not in (1, 2) or om > 3 or fl >> 4 or k < 2:
        raise Bad('manifest header')
    m.update(k=k, hmode=HMODES[hm], ob_mode=OB_MODES[om], flags=fl, token_cap=r.uv(), root=dec_slot(r))
    if m['root']['k'] == 's' or (mask_bits(m['root']['m']) | mask_bits(m['root'].get('lm', ()))) & ~V6MASK:
        raise Bad('root slot')
    n = m['nkeys'] = r.idx()
    if fl & F_KM:
        m['keys'], m['keys_root'] = None, r.take(32)
    else:
        if n > r.n - r.i:
            raise Bad('count')
        m['keys'] = [dec_key(r) for _ in range(n)]
    m['xi'], m['xi_entries'], last = [], {}, -1
    for _ in range(r.count()):
        i = r.uv()
        if i <= last or i >= n:
            raise Bad('xi')
        last = i
        m['xi'].append(i)
        m['xi_entries'][i] = dec_key(r) if fl & F_KM else m['keys'][i]
    m['root_page'] = r.bytes() if fl & F_RI else None
    r.end()
    return m


def enc_bundle(manifest, sig, tr=None):
    """tr: None or {'checkpoint': bytes, 'index': int, 'inclusion': [h32], 'consistency': None | (old_size, [h32])}"""
    out = MAGIC_BUNDLE + bs(manifest) + sig
    if tr is None:
        return out + b'\x00'
    out += b'\x01' + bs(tr['checkpoint']) + uv(tr['index']) + bytes([len(tr['inclusion'])]) + b''.join(tr['inclusion'])
    c = tr.get('consistency')
    if c is None:
        return out + b'\x00'
    return out + b'\x01' + uv(c[0]) + bytes([len(c[1])]) + b''.join(c[1])


def dec_bundle(data):
    r = Rd(data)
    if r.take(4) != MAGIC_BUNDLE:
        raise Bad('bundle magic')
    b = {'manifest': r.bytes(), 'sig': r.take(64), 'tr': None}
    t = r.u8()
    if t > 1:
        raise Bad('flag')
    if t:
        tr = {'checkpoint': r.bytes(), 'index': r.uv(), 'inclusion': [r.take(32) for _ in range(r.u8())], 'consistency': None}
        c = r.u8()
        if c > 1:
            raise Bad('flag')
        if c:
            old = r.uv()
            tr['consistency'] = (old, [r.take(32) for _ in range(r.u8())])
        b['tr'] = tr
    r.end()
    return b


def enc_trust(t):
    """t: {'publisher': pk, 'log': None | {'origin', 'pk', 'threshold', 'witnesses': [(name, pk)]}}"""
    out = MAGIC_TRUST + t['publisher']
    lg = t.get('log')
    if lg is None:
        return out + b'\x00'
    return (out + b'\x01' + st(lg['origin']) + lg['pk'] + bytes([lg['threshold'], len(lg['witnesses'])])
            + b''.join(st(n) + pk for n, pk in lg['witnesses']))


def dec_trust(data):
    r = Rd(data)
    if r.take(4) != MAGIC_TRUST:
        raise Bad('trust magic')
    t = {'publisher': r.take(32), 'log': None}
    f = r.u8()
    if f > 1:
        raise Bad('flag')
    if f:
        lg = {'origin': r.str(), 'pk': r.take(32), 'threshold': r.u8()}
        lg['witnesses'] = [(r.str(), r.take(32)) for _ in range(r.u8())]
        t['log'] = lg
    r.end()
    return t


# ------------------------------------------------------------------ certificates and requests
def enc_obligations(obs):
    """[(kind 'O'|'A', id, [(attribute id, text)])] in the order given."""
    out = uv(len(obs))
    for kind, oid, pairs in obs:
        out += kind.encode('ascii') + st(oid) + uv(len(pairs)) + b''.join(st(a) + st(t) for a, t in pairs)
    return out


def dec_obligations(r):
    out = []
    for _ in range(r.count(3)):
        kind, oid = r.u8(), r.str()
        if kind not in (0x4F, 0x41):
            raise Bad('obligation kind')
        out.append((chr(kind), oid, tuple((r.str(), r.str()) for _ in range(r.count(2)))))
    return out


def enc_cert(c, raw=False):
    """c: {'decision', 'ob_mode', 'obligations': [...], 'pages': [bytes] (any order; sorted here by hash),
    'support': [(key index, None | (entry, [h32]), None | bag)]}.  raw=True keeps the order of pages
    and support entries as given (for malformed test inputs)."""
    out = MAGIC_CERT + bytes([STATES.index(c['decision']), OB_MODES.index(c.get('ob_mode'))])
    out += enc_obligations(c.get('obligations', ()))
    pages = list(c['pages']) if raw else sorted(c['pages'], key=page_hash)
    out += uv(len(pages)) + b''.join(bs(p) for p in pages)
    sup = list(c.get('support', ())) if raw else sorted(c.get('support', ()), key=lambda x: x[0])
    out += uv(len(sup))
    for i, proof, bag in sup:
        out += uv(i) + bytes([(1 if proof is not None else 0) | (2 if bag is not None else 0)])
        if proof is not None:
            out += enc_key(proof[0]) + bytes([len(proof[1])]) + b''.join(proof[1])
        if bag is not None:
            out += enc_values(bag)
    return out


def dec_cert(data):
    r = Rd(data)
    if r.take(4) != MAGIC_CERT:
        raise Bad('certificate magic')
    d, om = r.u8(), r.u8()
    if d > 5 or om > 3:
        raise Bad('certificate header')
    c = {'decision': STATES[d], 'ob_mode': OB_MODES[om], 'obligations': dec_obligations(r)}
    if om == 0 and c['obligations']:
        raise Bad('obligations in a decision-only certificate')
    c['pages'] = [r.bytes() for _ in range(r.count())]
    sup, last = [], -1
    for _ in range(r.count(2)):
        i, fl = r.uv(), r.u8()
        if i <= last or fl > 3 or i > 0x7FFFFFFF:
            raise Bad('support')
        last = i
        proof = (dec_key(r), [r.take(32) for _ in range(r.u8())]) if fl & 1 else None
        bag = dec_values(r) if fl & 2 else None
        sup.append((i, proof, bag))
    c['support'] = sup
    r.end()
    return c


def enc_request(attrs, parents=None):
    """attrs: {name: [values]}; parents: {entity uid: [parent uids]} (Cedar hierarchy slice)."""
    out = MAGIC_REQ + uv(len(attrs))
    for name in sorted(attrs, key=lambda s: s.encode('utf-8')):
        out += st(name) + enc_values(attrs[name])
    parents = parents or {}
    out += uv(len(parents))
    for u in sorted(parents, key=lambda s: s.encode('utf-8')):
        out += st(u) + uv(len(parents[u])) + b''.join(st(p) for p in parents[u])
    return out


def dec_request(data):
    r = Rd(data)
    if r.take(4) != MAGIC_REQ:
        raise Bad('request magic')
    attrs, parents, last = {}, {}, None
    for _ in range(r.count(2)):
        name = r.str()
        nb = name.encode('utf-8')
        if last is not None and nb <= last:
            raise Bad('attribute order')
        last = nb
        attrs[name] = dec_values(r)
    last = None
    for _ in range(r.count(2)):
        u = r.str()
        ub = u.encode('utf-8')
        if last is not None and ub <= last:
            raise Bad('entity order')
        last = ub
        parents[u] = [r.str() for _ in range(r.count())]
    r.end()
    return attrs, parents


# ------------------------------------------------------------------ frames (verifier test streams)
def frame(kind, *parts):
    """One record of a stream: u32 length, kind byte, then the parts, each as `bytes`."""
    body = kind.encode('ascii') + b''.join(bs(p) for p in parts)
    return struct.pack('>I', len(body)) + body


def write_frames(path, frames):
    with open(path, 'wb') as f:
        for fr in frames:
            f.write(fr)


def records(path):
    """Read a file of length-prefixed records (u32 big-endian)."""
    out = []
    with open(path, 'rb') as f:
        data = f.read()
    i = 0
    while i < len(data):
        n = struct.unpack_from('>I', data, i)[0]
        out.append(data[i + 4:i + 4 + n])
        i += 4 + n
    return out


def write_records(path, recs):
    with open(path, 'wb') as f:
        for b in recs:
            f.write(struct.pack('>I', len(b)))
            f.write(b)
