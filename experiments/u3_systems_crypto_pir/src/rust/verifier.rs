// Stand-alone verifier of wire v2 certificates (WIRE_SPEC.md).  Rust `std` only, no crate.
// Build:  rustc -O --edition 2021 verifier.rs
//
// Same contract as StandaloneVerifier.java and src/u3_ref.py: from a RAW request and nothing the
// prover says about it, check the Ed25519 signature of the manifest (one rule: canonical A and R,
// S < L, cofactorless group equation), the transparency evidence (C2SP checkpoint, RFC 9162
// inclusion and consistency proofs, witness cosignatures), the hash links of the disclosed pages
// to the signed root, the abstract value V(C) of the cut and the obligation set under the witness
// semantics pinned by the manifest.  SHA-256, SHA-512 and Ed25519 are implemented here.
#![allow(clippy::all)]
use std::collections::{HashMap, HashSet};
use std::io::Write;

// ------------------------------------------------------------------ reason codes
#[allow(dead_code)]
const OK: u32 = 0;
const R_PARSE: u32 = 1;
const R_OBMODE: u32 = 2;
const R_PAGE_PARSE: u32 = 3;
const R_PAGE_ORDER: u32 = 4;
const R_UNLINKED: u32 = 5;
const R_KIND: u32 = 6;
const R_KEY: u32 = 7;
const R_KEYPROOF: u32 = 8;
const R_UNSUPPORTED: u32 = 9;
const R_BAG: u32 = 10;
const R_ILLTYPED: u32 = 11;
const R_VALUE: u32 = 12;
const R_OB_CLAIM: u32 = 13;
const R_OB_OPEN: u32 = 14;
const R_OB_DIFF: u32 = 15;
const R_REQUEST: u32 = 16;
const R_BUNDLE_PARSE: u32 = 20;
const R_SIG: u32 = 21;
const R_MANIFEST: u32 = 22;
const R_TRANSPARENCY_MISSING: u32 = 23;
const R_CHECKPOINT: u32 = 24;
const R_WITNESS: u32 = 25;
const R_INCLUSION: u32 = 26;
const R_CONSISTENCY: u32 = 27;
const R_NO_EPOCH: u32 = 28;
const R_TRUST: u32 = 29;

struct Bad;
struct Unsupported;
struct IllTyped;
type H32 = [u8; 32];

// ------------------------------------------------------------------ SHA-256 and SHA-512
const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01,
    0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
    0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08,
    0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256(parts: &[&[u8]]) -> H32 {
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut buf = [0u8; 64];
    let (mut fill, mut total) = (0usize, 0u64);
    let block = |h: &mut [u32; 8], b: &[u8]| {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = *h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K256[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let mj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(mj);
            v[7] = v[6];
            v[6] = v[5];
            v[5] = v[4];
            v[4] = v[3].wrapping_add(t1);
            v[3] = v[2];
            v[2] = v[1];
            v[1] = v[0];
            v[0] = t1.wrapping_add(t2);
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    };
    for p in parts {
        total += p.len() as u64;
        let mut p = *p;
        if fill > 0 {
            let k = (64 - fill).min(p.len());
            buf[fill..fill + k].copy_from_slice(&p[..k]);
            fill += k;
            p = &p[k..];
            if fill == 64 {
                block(&mut h, &buf);
                fill = 0;
            }
        }
        while p.len() >= 64 {
            block(&mut h, &p[..64]);
            p = &p[64..];
        }
        if !p.is_empty() {
            buf[..p.len()].copy_from_slice(p);
            fill = p.len();
        }
    }
    buf[fill] = 0x80;
    for b in buf[fill + 1..].iter_mut() {
        *b = 0;
    }
    if fill + 1 > 56 {
        block(&mut h, &buf);
        buf = [0u8; 64];
    }
    buf[56..].copy_from_slice(&(total * 8).to_be_bytes());
    block(&mut h, &buf);
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

const K512: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019,
    0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3,
    0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
    0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b, 0xa2bfe8a14cf10364, 0xa81a664bbc423001,
    0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb,
    0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c, 0xd186b8c721c0c207,
    0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a,
    0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

fn sha512(parts: &[&[u8]]) -> [u8; 64] {
    let mut h: [u64; 8] = [
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
        0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ];
    let mut msg: Vec<u8> = Vec::new();
    for p in parts {
        msg.extend_from_slice(p);
    }
    let bits = (msg.len() as u128) * 8;
    msg.push(0x80);
    while msg.len() % 128 != 112 {
        msg.push(0);
    }
    msg.extend_from_slice(&bits.to_be_bytes());
    for b in msg.chunks(128) {
        let mut w = [0u64; 80];
        for i in 0..16 {
            let mut x = [0u8; 8];
            x.copy_from_slice(&b[8 * i..8 * i + 8]);
            w[i] = u64::from_be_bytes(x);
        }
        for i in 16..80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..80 {
            let s1 = v[4].rotate_right(14) ^ v[4].rotate_right(18) ^ v[4].rotate_right(41);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K512[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(28) ^ v[0].rotate_right(34) ^ v[0].rotate_right(39);
            let mj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(mj);
            v[7] = v[6];
            v[6] = v[5];
            v[5] = v[4];
            v[4] = v[3].wrapping_add(t1);
            v[3] = v[2];
            v[2] = v[1];
            v[1] = v[0];
            v[0] = t1.wrapping_add(t2);
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    }
    let mut out = [0u8; 64];
    for i in 0..8 {
        out[8 * i..8 * i + 8].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

// ------------------------------------------------------------------ Ed25519 (RFC 8032), one verification rule
const M51: u64 = (1 << 51) - 1;

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

fn fe_carry(mut a: [u64; 5]) -> Fe {
    for _ in 0..2 {
        let mut c = 0u64;
        for i in 0..5 {
            a[i] += c;
            c = a[i] >> 51;
            a[i] &= M51;
        }
        a[0] += 19 * c;
    }
    Fe(a)
}

fn fe_add(a: Fe, b: Fe) -> Fe {
    fe_carry([a.0[0] + b.0[0], a.0[1] + b.0[1], a.0[2] + b.0[2], a.0[3] + b.0[3], a.0[4] + b.0[4]])
}

fn fe_sub(a: Fe, b: Fe) -> Fe {
    // a + 4p - b: every limb stays positive for limbs below 2^52
    fe_carry([
        a.0[0] + 0x1FFFFFFFFFFFB4 - b.0[0],
        a.0[1] + 0x1FFFFFFFFFFFFC - b.0[1],
        a.0[2] + 0x1FFFFFFFFFFFFC - b.0[2],
        a.0[3] + 0x1FFFFFFFFFFFFC - b.0[3],
        a.0[4] + 0x1FFFFFFFFFFFFC - b.0[4],
    ])
}

fn fe_mul(a: Fe, b: Fe) -> Fe {
    let (a, b) = (a.0, b.0);
    let m = |x: u64, y: u64| (x as u128) * (y as u128);
    let b1 = b[1] * 19;
    let b2 = b[2] * 19;
    let b3 = b[3] * 19;
    let b4 = b[4] * 19;
    let mut r = [
        m(a[0], b[0]) + m(a[1], b4) + m(a[2], b3) + m(a[3], b2) + m(a[4], b1),
        m(a[0], b[1]) + m(a[1], b[0]) + m(a[2], b4) + m(a[3], b3) + m(a[4], b2),
        m(a[0], b[2]) + m(a[1], b[1]) + m(a[2], b[0]) + m(a[3], b4) + m(a[4], b3),
        m(a[0], b[3]) + m(a[1], b[2]) + m(a[2], b[1]) + m(a[3], b[0]) + m(a[4], b4),
        m(a[0], b[4]) + m(a[1], b[3]) + m(a[2], b[2]) + m(a[3], b[1]) + m(a[4], b[0]),
    ];
    let mut out = [0u64; 5];
    let mut c: u128 = 0;
    for i in 0..5 {
        r[i] += c;
        out[i] = (r[i] as u64) & M51;
        c = r[i] >> 51;
    }
    let mut c2 = (c as u64) * 19;
    for i in 0..5 {
        out[i] += c2;
        c2 = out[i] >> 51;
        out[i] &= M51;
    }
    out[0] += 19 * c2;
    Fe(out)
}

fn fe_bytes(a: Fe) -> [u8; 32] {
    let mut t = fe_carry(a.0).0;
    // canonical: subtract p when t >= p
    let mut q = (t[0] + 19) >> 51;
    for i in 1..5 {
        q = (t[i] + q) >> 51;
    }
    t[0] += 19 * q;
    let mut c = 0u64;
    for i in 0..5 {
        t[i] += c;
        c = t[i] >> 51;
        t[i] &= M51;
    }
    let mut out = [0u8; 32];
    let mut acc: u128 = 0;
    let (mut bits, mut o) = (0, 0);
    for i in 0..5 {
        acc |= (t[i] as u128) << bits;
        bits += 51;
        while bits >= 8 && o < 32 {
            out[o] = acc as u8;
            acc >>= 8;
            bits -= 8;
            o += 1;
        }
    }
    if o < 32 {
        out[o] = acc as u8;
    }
    out
}

fn fe_from(b: &[u8]) -> Fe {
    // 255 bits, little-endian; the top bit of b[31] is ignored
    let mut t = [0u64; 5];
    for i in 0..255 {
        if (b[i / 8] >> (i % 8)) & 1 == 1 {
            t[i / 51] |= 1 << (i % 51);
        }
    }
    Fe(t)
}

fn fe_pow(a: Fe, e: &[u8; 32]) -> Fe {
    let mut r = Fe([1, 0, 0, 0, 0]);
    for i in (0..255).rev() {
        r = fe_mul(r, r);
        if (e[i / 8] >> (i % 8)) & 1 == 1 {
            r = fe_mul(r, a);
        }
    }
    r
}

fn fe_eq(a: Fe, b: Fe) -> bool {
    fe_bytes(a) == fe_bytes(b)
}

fn fe_small(v: u64) -> Fe {
    Fe([v, 0, 0, 0, 0])
}

const P_BYTES: [u8; 32] = [
    0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
];
const L_BYTES: [u8; 32] = [
    0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0x10,
];

fn le_less(a: &[u8], b: &[u8; 32]) -> bool {
    for i in (0..32).rev() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
    }
    false
}

fn exp_minus(k: u8) -> [u8; 32] {
    let mut e = P_BYTES; // p - k for small k (no borrow beyond the first byte)
    e[0] -= k;
    e
}

#[derive(Clone, Copy)]
struct Pt {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

struct Curve {
    d2: Fe,
    d: Fe,
    sqrt_m1: Fe,
    base: Pt,
}

fn curve() -> &'static Curve {
    static C: std::sync::OnceLock<Curve> = std::sync::OnceLock::new();
    C.get_or_init(|| {
        let inv = |a: Fe| fe_pow(a, &exp_minus(2));
        let d = fe_mul(fe_sub(fe_small(0), fe_small(121665)), inv(fe_small(121666)));
        let mut e = [0u8; 32]; // (p - 1) / 4 = 2^253 - 5
        for (i, b) in e.iter_mut().enumerate() {
            *b = if i == 0 { 0xfb } else if i == 31 { 0x1f } else { 0xff };
        }
        let sqrt_m1 = fe_pow(fe_small(2), &e);
        let mut c = Curve { d2: fe_add(d, d), d, sqrt_m1, base: Pt { x: fe_small(0), y: fe_small(1), z: fe_small(1), t: fe_small(0) } };
        let by = fe_mul(fe_small(4), inv(fe_small(5)));
        let bx = recover_x(&c, by, 0).unwrap();
        c.base = Pt { x: bx, y: by, z: fe_small(1), t: fe_mul(bx, by) };
        c
    })
}

fn recover_x(c: &Curve, y: Fe, sign: u8) -> Option<Fe> {
    let y2 = fe_mul(y, y);
    let u = fe_sub(y2, fe_small(1));
    let v = fe_add(fe_mul(c.d, y2), fe_small(1));
    let v3 = fe_mul(fe_mul(v, v), v);
    let v7 = fe_mul(fe_mul(v3, v3), v);
    let mut e = [0xffu8; 32]; // (p - 5) / 8 = 2^252 - 3
    e[0] = 0xfd;
    e[31] = 0x0f;
    let mut x = fe_mul(fe_mul(u, v3), fe_pow(fe_mul(u, v7), &e));
    let vx2 = fe_mul(v, fe_mul(x, x));
    if !fe_eq(vx2, u) {
        if fe_eq(vx2, fe_sub(fe_small(0), u)) {
            x = fe_mul(x, c.sqrt_m1);
        } else {
            return None;
        }
    }
    let xb = fe_bytes(x);
    if xb == [0u8; 32] {
        return if sign == 1 { None } else { Some(x) };
    }
    if (xb[0] & 1) != sign {
        x = fe_sub(fe_small(0), x);
    }
    Some(x)
}

fn pt_decode(b: &[u8]) -> Option<Pt> {
    let mut yb = [0u8; 32];
    yb.copy_from_slice(b);
    let sign = yb[31] >> 7;
    yb[31] &= 0x7f;
    if !le_less(&yb, &P_BYTES) {
        return None;
    }
    let c = curve();
    let y = fe_from(&yb);
    let x = recover_x(c, y, sign)?;
    Some(Pt { x, y, z: fe_small(1), t: fe_mul(x, y) })
}

fn pt_add(c: &Curve, p: &Pt, q: &Pt) -> Pt {
    let a = fe_mul(fe_sub(p.y, p.x), fe_sub(q.y, q.x));
    let b = fe_mul(fe_add(p.y, p.x), fe_add(q.y, q.x));
    let cc = fe_mul(fe_mul(p.t, q.t), c.d2);
    let zz = fe_mul(p.z, q.z);
    let dd = fe_add(zz, zz);
    let (e, f, g, h) = (fe_sub(b, a), fe_sub(dd, cc), fe_add(dd, cc), fe_add(b, a));
    Pt { x: fe_mul(e, f), y: fe_mul(g, h), z: fe_mul(f, g), t: fe_mul(e, h) }
}

fn pt_neg(p: &Pt) -> Pt {
    Pt { x: fe_sub(fe_small(0), p.x), y: p.y, z: p.z, t: fe_sub(fe_small(0), p.t) }
}

/// 512-bit little-endian integer modulo the group order L, as 32 little-endian bytes.
fn mod_l(h: &[u8; 64]) -> [u8; 32] {
    let mut l = [0u64; 5];
    for i in 0..4 {
        let mut x = [0u8; 8];
        x.copy_from_slice(&L_BYTES[8 * i..8 * i + 8]);
        l[i] = u64::from_le_bytes(x);
    }
    let mut r = [0u64; 5];
    for i in (0..512).rev() {
        let mut c = (h[i / 8] >> (i % 8)) as u64 & 1;
        for limb in r.iter_mut() {
            let n = (*limb << 1) | c;
            c = *limb >> 63;
            *limb = n;
        }
        let mut ge = true;
        for k in (0..5).rev() {
            if r[k] != l[k] {
                ge = r[k] > l[k];
                break;
            }
        }
        if ge {
            let mut borrow = 0u64;
            for k in 0..5 {
                let (d1, b1) = r[k].overflowing_sub(l[k]);
                let (d2, b2) = d1.overflowing_sub(borrow);
                r[k] = d2;
                borrow = (b1 | b2) as u64;
            }
        }
    }
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&r[i].to_le_bytes());
    }
    out
}

/// The one rule: A and R canonical curve points, S < L, [S]B = R + [k]A as group elements.
fn ed_verify(pk: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if pk.len() != 32 || sig.len() != 64 {
        return false;
    }
    let (a, r) = match (pt_decode(pk), pt_decode(&sig[..32])) {
        (Some(a), Some(r)) => (a, r),
        _ => return false,
    };
    if !le_less(&sig[32..], &L_BYTES) {
        return false;
    }
    let k = mod_l(&sha512(&[&sig[..32], pk, msg]));
    let c = curve();
    // [S]B - [k]A by a joint double-and-add, then compare with R
    let na = pt_neg(&a);
    let both = pt_add(c, &c.base, &na);
    let mut q = Pt { x: fe_small(0), y: fe_small(1), z: fe_small(1), t: fe_small(0) };
    for i in (0..256).rev() {
        q = pt_add(c, &q, &q);
        let sb = (sig[32 + i / 8] >> (i % 8)) & 1;
        let kb = (k[i / 8] >> (i % 8)) & 1;
        match (sb, kb) {
            (1, 1) => q = pt_add(c, &q, &both),
            (1, 0) => q = pt_add(c, &q, &c.base),
            (0, 1) => q = pt_add(c, &q, &na),
            _ => {}
        }
    }
    fe_eq(fe_mul(q.x, r.z), fe_mul(r.x, q.z)) && fe_eq(fe_mul(q.y, r.z), fe_mul(r.y, q.z))
}

// ------------------------------------------------------------------ strict reader
struct Rd<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> Rd<'a> {
    fn new(b: &'a [u8]) -> Self {
        Rd { b, i: 0 }
    }
    fn u8(&mut self) -> Result<u8, Bad> {
        if self.i >= self.b.len() {
            return Err(Bad);
        }
        self.i += 1;
        Ok(self.b[self.i - 1])
    }
    fn uv(&mut self) -> Result<u64, Bad> {
        let mut v = 0u64;
        for cnt in 0..9 {
            let c = self.u8()?;
            v |= ((c & 0x7f) as u64) << (7 * cnt);
            if c & 0x80 == 0 {
                if c == 0 && cnt > 0 {
                    return Err(Bad);
                }
                return Ok(v);
            }
        }
        Err(Bad)
    }
    fn idx(&mut self) -> Result<u32, Bad> {
        let v = self.uv()?;
        if v > 0x7fff_ffff {
            return Err(Bad);
        }
        Ok(v as u32)
    }
    fn take(&mut self, k: u64) -> Result<&'a [u8], Bad> {
        if ((self.b.len() - self.i) as u64) < k {
            return Err(Bad);
        }
        let s = &self.b[self.i..self.i + k as usize];
        self.i += k as usize;
        Ok(s)
    }
    fn h32(&mut self) -> Result<H32, Bad> {
        let mut h = [0u8; 32];
        h.copy_from_slice(self.take(32)?);
        Ok(h)
    }
    fn bytes(&mut self) -> Result<&'a [u8], Bad> {
        let n = self.uv()?;
        self.take(n)
    }
    fn str(&mut self) -> Result<Vec<u8>, Bad> {
        let s = self.bytes()?;
        if std::str::from_utf8(s).is_err() {
            return Err(Bad);
        }
        Ok(s.to_vec())
    }
    fn count(&mut self, unit: u64) -> Result<usize, Bad> {
        let k = self.uv()?;
        if k > ((self.b.len() - self.i) as u64) / unit {
            return Err(Bad);
        }
        Ok(k as usize)
    }
    fn magic(&mut self, m: &[u8]) -> Result<(), Bad> {
        for &c in m {
            if self.u8()? != c {
                return Err(Bad);
            }
        }
        Ok(())
    }
    fn end(&self) -> Result<(), Bad> {
        if self.i != self.b.len() {
            Err(Bad)
        } else {
            Ok(())
        }
    }
}

// ------------------------------------------------------------------ values
#[derive(Clone, PartialEq)]
enum Val {
    Str(Vec<u8>),
    Bool(bool),
    Int(i64),
    Date([u8; 10]),
}

fn vnum(v: &Val) -> Option<i64> {
    match v {
        Val::Bool(b) => Some(*b as i64),
        Val::Int(n) => Some(*n),
        _ => None,
    }
}

fn veq(a: &Val, b: &Val) -> bool {
    match (vnum(a), vnum(b)) {
        (Some(x), Some(y)) => x == y,
        (None, None) => a == b,
        _ => false,
    }
}

fn vcmp(a: &Val, b: &Val) -> Result<std::cmp::Ordering, IllTyped> {
    match (a, b) {
        (Val::Str(x), Val::Str(y)) => Ok(x.cmp(y)),
        (Val::Date(x), Val::Date(y)) => Ok(x.cmp(y)),
        _ => match (vnum(a), vnum(b)) {
            (Some(x), Some(y)) => Ok(x.cmp(&y)),
            _ => Err(IllTyped),
        },
    }
}

fn date_ok(d: &[u8]) -> bool {
    for i in 0..10 {
        if i == 4 || i == 7 {
            if d[i] != b'-' {
                return false;
            }
        } else if !d[i].is_ascii_digit() {
            return false;
        }
    }
    let n = |i: usize| (d[i] - b'0') as u32;
    let (y, m, day) = (n(0) * 1000 + n(1) * 100 + n(2) * 10 + n(3), n(5) * 10 + n(6), n(8) * 10 + n(9));
    if y < 1 || m < 1 || m > 12 || day < 1 {
        return false;
    }
    let dim = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
    let leap = m == 2 && (y % 4 == 0 && (y % 100 != 0 || y % 400 == 0));
    day <= dim[(m - 1) as usize] + leap as u32
}

fn dec_value(r: &mut Rd) -> Result<Val, Bad> {
    match r.u8()? {
        1 => Ok(Val::Str(r.str()?)),
        2 => {
            let b = r.u8()?;
            if b > 1 {
                return Err(Bad);
            }
            Ok(Val::Bool(b == 1))
        }
        3 => {
            let z = r.uv()?;
            Ok(Val::Int(((z >> 1) as i64) ^ -((z & 1) as i64)))
        }
        5 => {
            let d = r.take(10)?;
            if !date_ok(d) {
                return Err(Bad);
            }
            let mut a = [0u8; 10];
            a.copy_from_slice(d);
            Ok(Val::Date(a))
        }
        _ => Err(Bad),
    }
}

fn dec_values(r: &mut Rd) -> Result<Vec<Val>, Bad> {
    let n = r.count(2)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(dec_value(r)?);
    }
    Ok(out)
}

fn put_uv(o: &mut Vec<u8>, mut v: u64) {
    loop {
        let c = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            o.push(c | 0x80);
        } else {
            o.push(c);
            return;
        }
    }
}

fn put_bytes(o: &mut Vec<u8>, b: &[u8]) {
    put_uv(o, b.len() as u64);
    o.extend_from_slice(b);
}

fn enc_value(o: &mut Vec<u8>, v: &Val) {
    match v {
        Val::Str(s) => {
            o.push(1);
            put_bytes(o, s);
        }
        Val::Bool(b) => {
            o.push(2);
            o.push(*b as u8);
        }
        Val::Int(n) => {
            o.push(3);
            put_uv(o, ((*n << 1) ^ (*n >> 63)) as u64);
        }
        Val::Date(d) => {
            o.push(5);
            o.extend_from_slice(d);
        }
    }
}

// ------------------------------------------------------------------ formulas
const A_MATCH: u8 = 0;
const A_CMP1: u8 = 1;
const A_ISIN: u8 = 2;
const A_ANY: u8 = 4;
const A_BOOL1: u8 = 5;
const T: u8 = 1;
const F: u8 = 2;
const U: u8 = 4;

struct Atom {
    kind: u8,
    func: u8,
    mbp: u8,
    cf: u8,
    consts: Vec<Val>,
    keys: Vec<u32>,
}

enum Form {
    True,
    Atom(Atom),
    Not(Box<Form>),
    And(Vec<Form>),
    Or(Vec<Form>),
}

fn dec_formula(r: &mut Rd, depth: u32) -> Result<Form, Bad> {
    if depth > 64 {
        return Err(Bad);
    }
    match r.u8()? {
        0 => Ok(Form::True),
        1 => {
            let (kind, func) = (r.u8()?, r.u8()?);
            if kind > 5 || func > 25 || func == 9 {
                return Err(Bad);
            }
            let consts = dec_values(r)?;
            let nk = r.u8()?;
            if nk != (if kind == A_ANY { 2 } else { 1 }) {
                return Err(Bad);
            }
            let mut keys = Vec::new();
            for _ in 0..nk {
                keys.push(r.idx()?);
            }
            let (mbp, cf) = (r.u8()?, r.u8()?);
            if (mbp >> nk) != 0 || cf > 1 {
                return Err(Bad);
            }
            if ((kind == A_MATCH || kind == A_CMP1 || kind == A_ANY) && func == 0)
                || ((kind == A_MATCH || kind == A_CMP1 || kind == A_ISIN) && consts.is_empty())
            {
                return Err(Bad);
            }
            Ok(Form::Atom(Atom { kind, func, mbp, cf, consts, keys }))
        }
        2 => Ok(Form::Not(Box::new(dec_formula(r, depth + 1)?))),
        t @ (3 | 4) => {
            let n = r.count(1)?;
            let mut parts = Vec::with_capacity(n);
            for _ in 0..n {
                parts.push(dec_formula(r, depth + 1)?);
            }
            Ok(if t == 3 { Form::And(parts) } else { Form::Or(parts) })
        }
        _ => Err(Bad),
    }
}

fn pred(func: u8, a: &Val, b: &Val) -> Result<bool, IllTyped> {
    if func <= 8 {
        return Ok(veq(a, b));
    }
    let c = vcmp(a, b)?;
    use std::cmp::Ordering::*;
    Ok(match (func - 10) & 3 {
        0 => c == Greater,
        1 => c == Less,
        2 => c != Less,
        _ => c != Greater,
    })
}

// ------------------------------------------------------------------ states and algorithms
const NA: usize = 0;
const P: usize = 1;
const D: usize = 2;
const IP: usize = 3;
const ID: usize = 4;
const IDP: usize = 5;
const SN: usize = 6;
const SE: usize = 7;
const V6MASK: u16 = 0x3f;
const PSI: [usize; 6] = [NA, IP, ID, IP, ID, IDP];
const SWAP: [usize; 6] = [NA, D, P, ID, IP, IDP];
const DO: usize = 0;
const PO: usize = 1;
const FA: usize = 2;
const OOA: usize = 3;
const DUP: usize = 4;
const PUD: usize = 5;

struct Alg {
    id: usize,
    unit: usize,
    domain: u16,
    op: [[u8; 14]; 14],
    gamma: [usize; 6],
    fin: [usize; 14],
    walk_abs: [bool; 14],
}

fn algs() -> &'static Vec<Alg> {
    static A: std::sync::OnceLock<Vec<Alg>> = std::sync::OnceLock::new();
    A.get_or_init(|| {
        let up: [u16; 6] = [
            0x3f,
            (1 << P) | (1 << IDP) | (1 << D),
            1 << D,
            (1 << IP) | (1 << P) | (1 << IDP) | (1 << D),
            (1 << ID) | (1 << IDP) | (1 << D),
            (1 << IDP) | (1 << D),
        ];
        let mut jdo = [[0usize; 6]; 6];
        let mut jpo = [[0usize; 6]; 6];
        for a in 0..6 {
            for b in 0..6 {
                let c = up[a] & up[b];
                for v in 0..6 {
                    if (c >> v) & 1 != 0 && (c & !up[v]) == 0 {
                        jdo[a][b] = v;
                        break;
                    }
                }
            }
        }
        for a in 0..6 {
            for b in 0..6 {
                jpo[a][b] = SWAP[jdo[SWAP[a]][SWAP[b]]];
            }
        }
        let chains: [&[usize]; 4] = [&[NA, IP, P, IDP, D], &[NA, ID, D, IDP, P], &[NA, P, D], &[NA, IDP, D, P]];
        let gmaps: [[usize; 6]; 4] =
            [[NA, P, D, IP, IDP, IDP], [NA, P, D, IDP, ID, IDP], [NA, P, D, D, D, D], [NA, P, D, IDP, IDP, IDP]];
        let mut out = Vec::new();
        for id in 0..10 {
            let mut g = Alg {
                id,
                unit: NA,
                domain: V6MASK,
                op: [[255u8; 14]; 14],
                gamma: [0, 1, 2, 3, 4, 5],
                fin: [0, 1, 2, 3, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0],
                walk_abs: [false; 14],
            };
            if id == DO || id == PUD || id == PO || id == DUP {
                let (j, top) = if id == DO || id == PUD { (&jdo, D) } else { (&jpo, P) };
                for a in 0..6 {
                    for b in 0..6 {
                        g.op[a][b] = j[a][b] as u8;
                    }
                }
                g.walk_abs[top] = true;
                if id == DUP {
                    for v in 0..6 {
                        g.fin[v] = if v == P { P } else { D };
                    }
                }
                if id == PUD {
                    for v in 0..6 {
                        g.fin[v] = if v == D { D } else { P };
                    }
                }
            } else if id == FA {
                for a in 0..6 {
                    for b in 0..6 {
                        g.op[a][b] = (if a != NA { a } else { b }) as u8;
                    }
                }
                for v in 1..6 {
                    g.walk_abs[v] = true;
                }
            } else if id == OOA {
                g.unit = SN;
                g.domain = 0x3fc0;
                for a in 6..14 {
                    for b in 6..14 {
                        g.op[a][b] = (if a == SN { b } else if b == SN { a } else { SE }) as u8;
                    }
                }
                g.fin[SN] = NA;
                g.fin[SE] = IDP;
                for v in 0..6 {
                    g.fin[8 + v] = v;
                }
                for a in 7..14 {
                    g.walk_abs[a] = true;
                }
            } else {
                let chain = chains[id - 6];
                let mut pos = [0usize; 6];
                g.domain = 0;
                for (i, &s) in chain.iter().enumerate() {
                    pos[s] = i;
                    g.domain |= 1 << s;
                }
                for &a in chain {
                    for &b in chain {
                        g.op[a][b] = (if pos[a] >= pos[b] { a } else { b }) as u8;
                    }
                }
                g.gamma = gmaps[id - 6];
                g.walk_abs[chain[chain.len() - 1]] = true;
            }
            out.push(g);
        }
        out
    })
}

fn fold_sets(g: &Alg, sets: &[u16]) -> u16 {
    let mut acc: u16 = 1 << g.unit;
    for &s in sets {
        let mut nx = 0u16;
        for a in 0..14 {
            if (acc >> a) & 1 != 0 {
                for b in 0..14 {
                    if (s >> b) & 1 != 0 {
                        nx |= 1 << (g.op[a][b] & 15);
                    }
                }
            }
        }
        acc = nx;
    }
    acc
}

// ------------------------------------------------------------------ slots and pages
const KR: u8 = 0;
const KP: u8 = 1;
const KS: u8 = 2;

struct Con {
    key: u32,
    vals: Vec<Val>,
}

struct Slot {
    child: H32,
    kind: u8,
    mask: u16,
    ob: u8,
    lmask: u16,
    own: Vec<Con>,
    lift: Vec<Con>,
}

struct Assign {
    aid: Vec<u8>,
    text: Vec<u8>,
    xk: u8,
    key: u32,
    flag: u8,
}

struct ObExpr {
    kind: u8,
    eff: usize,
    oid: Vec<u8>,
    assigns: Vec<Assign>,
}

struct Page {
    kind: u8,
    alg: usize,
    effect: usize,
    ordered: bool,
    rc: bool,
    target: Form,
    cond: Option<Form>,
    obs: Vec<ObExpr>,
    slots: Vec<Slot>,
}

fn dec_cons(r: &mut Rd) -> Result<Vec<Con>, Bad> {
    let n = r.count(2)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let key = r.idx()?;
        out.push(Con { key, vals: dec_values(r)? });
    }
    Ok(out)
}

fn dec_mask(r: &mut Rd) -> Result<u16, Bad> {
    let m = ((r.u8()? as u16) << 8) | r.u8()? as u16;
    if (m >> 14) != 0 {
        return Err(Bad);
    }
    Ok(m)
}

fn dec_slot(r: &mut Rd) -> Result<Slot, Bad> {
    let child = r.h32()?;
    let kind = r.u8()?;
    if kind > 2 {
        return Err(Bad);
    }
    let mask = dec_mask(r)?;
    let ob = r.u8()?;
    if ob > 3 {
        return Err(Bad);
    }
    let own = dec_cons(r)?;
    let lift = dec_cons(r)?;
    let lmask = if lift.is_empty() { 0 } else { dec_mask(r)? };
    Ok(Slot { child, kind, mask, ob, lmask, own, lift })
}

fn dec_page(data: &[u8]) -> Result<Page, Bad> {
    let mut r = Rd::new(data);
    r.magic(b"P2")?;
    let kind = r.u8()?;
    if kind > 2 {
        return Err(Bad);
    }
    r.take(16)?;
    let fl = r.u8()?;
    if (fl >> 4) != 0 || (kind == KS && fl != 0) || (kind != KP && (fl & 12) != 0) || (kind != KR && (fl & 2) != 0) {
        return Err(Bad);
    }
    let mut p = Page {
        kind,
        alg: 0,
        effect: 0,
        ordered: false,
        rc: false,
        target: Form::True,
        cond: None,
        obs: Vec::new(),
        slots: Vec::new(),
    };
    if kind == KR {
        p.effect = r.u8()? as usize;
        if p.effect != 1 && p.effect != 2 {
            return Err(Bad);
        }
    } else {
        p.alg = r.u8()? as usize;
        if p.alg > 9 {
            return Err(Bad);
        }
    }
    if kind != KS {
        if fl & 1 != 0 {
            p.target = dec_formula(&mut r, 0)?;
        }
        if fl & 2 != 0 {
            p.cond = Some(dec_formula(&mut r, 0)?);
        }
        let n = r.count(4)?;
        for _ in 0..n {
            let okind = r.u8()?;
            let oid = r.str()?;
            let eff = r.u8()? as usize;
            if (okind != 0x4f && okind != 0x41) || (eff != 1 && eff != 2) {
                return Err(Bad);
            }
            let na = r.count(3)?;
            let mut assigns = Vec::with_capacity(na);
            for _ in 0..na {
                let aid = r.str()?;
                let xk = r.u8()?;
                let mut a = Assign { aid, text: Vec::new(), xk, key: 0, flag: 0 };
                if xk == 0 {
                    a.text = r.str()?;
                } else if xk == 1 || xk == 2 {
                    a.key = r.idx()?;
                    a.flag = r.u8()?;
                    if a.flag > 1 {
                        return Err(Bad);
                    }
                } else {
                    return Err(Bad);
                }
                assigns.push(a);
            }
            p.obs.push(ObExpr { kind: okind, eff, oid, assigns });
        }
        p.ordered = fl & 4 != 0;
        p.rc = fl & 8 != 0;
    }
    if kind != KR {
        let n = r.count(38)?;
        for _ in 0..n {
            p.slots.push(dec_slot(&mut r)?);
        }
        let dom = algs()[p.alg].domain;
        for s in &p.slots {
            if ((s.mask | s.lmask) & !dom) != 0 {
                return Err(Bad);
            }
        }
    }
    r.end()?;
    Ok(p)
}

// ------------------------------------------------------------------ key entries
struct Tok {
    var: bool,
    wild: bool,
    text: Vec<u8>,
    dflt: Option<Vec<u8>>,
}

enum KeyEntry {
    Raw(Vec<u8>),
    Unsup,
    Px(Vec<u8>, bool),
    Hpx(Vec<u8>),
    Glob(Vec<u8>, bool, Vec<Tok>),
    Any(Vec<u8>),
    Pats(u8, Vec<u8>, Vec<Vec<Tok>>),
    Arn(Vec<u8>, Vec<Vec<Vec<Tok>>>),
    Plain(u8, Vec<u8>, Vec<Vec<u8>>),
    Cid(usize),
    Ctype(usize),
    Anc(usize),
}

fn dec_pattern(r: &mut Rd) -> Result<Vec<Tok>, Bad> {
    let n = r.count(2)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        match r.u8()? {
            0 => {
                let text = r.str()?;
                let w = r.u8()?;
                if w > 1 {
                    return Err(Bad);
                }
                out.push(Tok { var: false, wild: w == 1, text, dflt: None });
            }
            1 => {
                let text = r.str()?;
                let h = r.u8()?;
                if h > 1 {
                    return Err(Bad);
                }
                let dflt = if h == 1 { Some(r.str()?) } else { None };
                out.push(Tok { var: true, wild: false, text, dflt });
            }
            _ => return Err(Bad),
        }
    }
    Ok(out)
}

fn dec_key(r: &mut Rd) -> Result<KeyEntry, Bad> {
    match r.u8()? {
        0 => Ok(KeyEntry::Raw(r.str()?)),
        8 => {
            r.str()?;
            Ok(KeyEntry::Unsup)
        }
        2 => Ok(KeyEntry::Hpx(r.str()?)),
        k @ (1 | 3) => {
            let base = r.str()?;
            let f = r.u8()?;
            if f > 1 {
                return Err(Bad);
            }
            if k == 1 {
                Ok(KeyEntry::Px(base, f == 1))
            } else {
                Ok(KeyEntry::Glob(base, f == 1, dec_pattern(r)?))
            }
        }
        k @ (5 | 6 | 7) => {
            let v = r.u8()? as usize;
            if v > 2 {
                return Err(Bad);
            }
            Ok(match k {
                5 => KeyEntry::Cid(v),
                6 => KeyEntry::Ctype(v),
                _ => KeyEntry::Anc(v),
            })
        }
        4 => {
            let op = r.u8()?;
            if op > 10 {
                return Err(Bad);
            }
            let base = r.str()?;
            let n = r.count(1)?;
            if (1..=3).contains(&op) {
                let mut v = Vec::with_capacity(n);
                for _ in 0..n {
                    v.push(dec_pattern(r)?);
                }
                Ok(KeyEntry::Pats(op, base, v))
            } else if op == 4 {
                let mut v = Vec::with_capacity(n);
                for _ in 0..n {
                    let m = r.count(1)?;
                    let mut parts = Vec::with_capacity(m);
                    for _ in 0..m {
                        parts.push(dec_pattern(r)?);
                    }
                    v.push(parts);
                }
                Ok(KeyEntry::Arn(base, v))
            } else {
                let mut v = Vec::with_capacity(n);
                for _ in 0..n {
                    v.push(r.str()?);
                }
                if op == 0 {
                    Ok(KeyEntry::Any(base))
                } else {
                    Ok(KeyEntry::Plain(op, base, v))
                }
            }
        }
        _ => Err(Bad),
    }
}

// ------------------------------------------------------------------ manifest, trust
const F_RI: u8 = 2;
const F_OBL: u8 = 4;
const F_KM: u8 = 8;

struct Manifest {
    ob_mode: u8,
    flags: u8,
    nkeys: u32,
    root: Slot,
    keys: Vec<KeyEntry>,
    keys_root: H32,
    xi: Vec<u32>,
    xi_entries: Vec<KeyEntry>, // with a Merkle key table; otherwise xi indexes `keys`
    root_page: Option<Page>,
}

fn dec_manifest(data: &[u8]) -> Result<Manifest, Bad> {
    let mut r = Rd::new(data);
    r.magic(b"CHM2")?;
    r.str()?;
    r.uv()?;
    r.uv()?;
    let (k, hmode, ob_mode, flags) = (r.u8()?, r.u8()?, r.u8()?, r.u8()?);
    if (hmode != 1 && hmode != 2) || ob_mode > 3 || (flags >> 4) != 0 || k < 2 {
        return Err(Bad);
    }
    r.uv()?;
    let root = dec_slot(&mut r)?;
    if root.kind == KS || ((root.mask | root.lmask) & !V6MASK) != 0 {
        return Err(Bad);
    }
    let nkeys = r.idx()?;
    let km = flags & F_KM != 0;
    let mut keys = Vec::new();
    let mut keys_root = [0u8; 32];
    if km {
        keys_root = r.h32()?;
    } else {
        if (nkeys as usize) > r.b.len() - r.i {
            return Err(Bad);
        }
        for _ in 0..nkeys {
            keys.push(dec_key(&mut r)?);
        }
    }
    let nx = r.count(1)?;
    let (mut xi, mut xi_entries) = (Vec::with_capacity(nx), Vec::new());
    let mut last: i64 = -1;
    for _ in 0..nx {
        let x = r.uv()?;
        if (x as i64) <= last || x >= nkeys as u64 {
            return Err(Bad);
        }
        last = x as i64;
        xi.push(x as u32);
        if km {
            xi_entries.push(dec_key(&mut r)?);
        }
    }
    let mut root_page = None;
    let mut rp_bytes: &[u8] = &[];
    if flags & F_RI != 0 {
        rp_bytes = r.bytes()?;
    }
    r.end()?;
    if flags & F_RI != 0 {
        if sha256(&[&[2u8], rp_bytes]) != root.child {
            return Err(Bad);
        }
        let pg = dec_page(rp_bytes)?;
        if pg.kind != root.kind {
            return Err(Bad);
        }
        root_page = Some(pg);
    }
    Ok(Manifest { ob_mode, flags, nkeys, root, keys, keys_root, xi, xi_entries, root_page })
}

struct Trust {
    publisher: H32,
    log: bool,
    origin: Vec<u8>,
    log_pk: H32,
    threshold: u8,
    witnesses: Vec<(Vec<u8>, H32)>,
}

fn dec_trust(data: &[u8]) -> Result<Trust, Bad> {
    let mut r = Rd::new(data);
    r.magic(b"CHT2")?;
    let publisher = r.h32()?;
    let f = r.u8()?;
    if f > 1 {
        return Err(Bad);
    }
    let mut t = Trust { publisher, log: f == 1, origin: Vec::new(), log_pk: [0u8; 32], threshold: 0, witnesses: Vec::new() };
    if t.log {
        t.origin = r.str()?;
        t.log_pk = r.h32()?;
        t.threshold = r.u8()?;
        let n = r.u8()?;
        for _ in 0..n {
            let name = r.str()?;
            t.witnesses.push((name, r.h32()?));
        }
    }
    r.end()?;
    Ok(t)
}

struct Epoch {
    man: Manifest,
}

// ------------------------------------------------------------------ RFC 9162 and checkpoints
fn node(a: &H32, b: &H32) -> H32 {
    sha256(&[&[1u8], a, b])
}

fn verify_inclusion(index: u64, size: u64, leaf: H32, proof: &[H32], root: &H32) -> bool {
    if index >= size {
        return false;
    }
    let (mut fnn, mut sn, mut r) = (index, size - 1, leaf);
    for p in proof {
        if sn == 0 {
            return false;
        }
        if fnn & 1 == 1 || fnn == sn {
            r = node(p, &r);
            if fnn & 1 == 0 {
                while fnn != 0 && fnn & 1 == 0 {
                    fnn >>= 1;
                    sn >>= 1;
                }
            }
        } else {
            r = node(&r, p);
        }
        fnn >>= 1;
        sn >>= 1;
    }
    sn == 0 && r == *root
}

fn verify_consistency(first: u64, second: u64, h1: &H32, h2: &H32, proof: &[H32]) -> bool {
    if first > second {
        return false;
    }
    if first == second {
        return proof.is_empty() && h1 == h2;
    }
    if first == 0 {
        return proof.is_empty();
    }
    let mut path: Vec<H32> = Vec::new();
    if first & (first - 1) == 0 {
        path.push(*h1);
    }
    path.extend_from_slice(proof);
    if path.is_empty() {
        return false;
    }
    let (mut fnn, mut sn) = (first - 1, second - 1);
    while fnn & 1 == 1 {
        fnn >>= 1;
        sn >>= 1;
    }
    let (mut fr, mut sr) = (path[0], path[0]);
    for c in &path[1..] {
        if sn == 0 {
            return false;
        }
        if fnn & 1 == 1 || fnn == sn {
            fr = node(c, &fr);
            sr = node(c, &sr);
            if fnn & 1 == 0 {
                while fnn != 0 && fnn & 1 == 0 {
                    fnn >>= 1;
                    sn >>= 1;
                }
            }
        } else {
            sr = node(&sr, c);
        }
        fnn >>= 1;
        sn >>= 1;
    }
    fr == *h1 && sr == *h2 && sn == 0
}

/// Canonical base64 with padding (RFC 4648 section 3.5).
fn b64d(s: &[u8]) -> Option<Vec<u8>> {
    let n = s.len();
    if n % 4 != 0 {
        return None;
    }
    let mut pad = 0;
    if n > 0 && s[n - 1] == b'=' {
        pad += 1;
    }
    if n > 1 && s[n - 2] == b'=' {
        pad += 1;
    }
    let total = n / 4 * 3 - pad;
    let mut out = Vec::with_capacity(total);
    let mut i = 0;
    while i < n {
        let mut v: u32 = 0;
        for k in 0..4 {
            let c = s[i + k];
            let d = if c == b'=' && i + k >= n - pad {
                0
            } else {
                match c {
                    b'A'..=b'Z' => c - b'A',
                    b'a'..=b'z' => c - b'a' + 26,
                    b'0'..=b'9' => c - b'0' + 52,
                    b'+' => 62,
                    b'/' => 63,
                    _ => return None,
                }
            };
            v = (v << 6) | d as u32;
        }
        let last = i + 4 == n;
        if last && pad == 1 && (v & 0xff) != 0 {
            return None;
        }
        if last && pad == 2 && (v & 0xffff) != 0 {
            return None;
        }
        for sh in [16, 8, 0] {
            if out.len() < total {
                out.push((v >> sh) as u8);
            }
        }
        i += 4;
    }
    Some(out)
}

fn key_id(name: &[u8], typ: u8, pk: &H32) -> [u8; 4] {
    let h = sha256(&[name, &[b'\n', typ], pk]);
    [h[0], h[1], h[2], h[3]]
}

struct Checkpoint {
    origin: Vec<u8>,
    root: H32,
    text: Vec<u8>,
    size: u64,
    sigs: Vec<(Vec<u8>, Vec<u8>)>,
}

fn find(s: &[u8], from: usize, to: usize, ch: u8) -> Option<usize> {
    (from..to).find(|&i| s[i] == ch)
}

fn parse_checkpoint(s: &[u8]) -> Option<Checkpoint> {
    if std::str::from_utf8(s).is_err() {
        return None;
    }
    let n = s.len();
    let cut = (0..n.saturating_sub(1)).find(|&i| s[i] == b'\n' && s[i + 1] == b'\n')?;
    if s[n - 1] != b'\n' {
        return None;
    }
    let a = find(s, 0, cut, b'\n')?;
    if a == 0 {
        return None;
    }
    let b = find(s, a + 1, cut, b'\n')?;
    if find(s, b + 1, cut, b'\n').is_some() {
        return None;
    }
    let dl = b - a - 1;
    if dl < 1 || dl > 18 || (dl > 1 && s[a + 1] == b'0') {
        return None;
    }
    let mut size = 0u64;
    for &c in &s[a + 1..b] {
        if !c.is_ascii_digit() {
            return None;
        }
        size = size * 10 + (c - b'0') as u64;
    }
    let rb = b64d(&s[b + 1..cut])?;
    if rb.len() != 32 {
        return None;
    }
    let mut root = [0u8; 32];
    root.copy_from_slice(&rb);
    let mut cp = Checkpoint { origin: s[..a].to_vec(), root, text: s[..cut + 1].to_vec(), size, sigs: Vec::new() };
    let mut i = cut + 2;
    if i >= n {
        return None;
    }
    while i < n {
        let e = find(s, i, n, b'\n')?;
        if e - i < 4 || s[i] != 0xe2 || s[i + 1] != 0x80 || s[i + 2] != 0x94 || s[i + 3] != b' ' {
            return None;
        }
        let sp = find(s, i + 4, e, b' ')?;
        if sp == i + 4 || find(s, sp + 1, e, b' ').is_some() {
            return None;
        }
        let blob = b64d(&s[sp + 1..e])?;
        if blob.len() < 5 {
            return None;
        }
        let name = s[i + 4..sp].to_vec();
        if cp.sigs.iter().any(|(n2, b2)| *n2 == name && b2[..4] == blob[..4]) {
            return None;
        }
        cp.sigs.push((name, blob));
        i = e + 1;
    }
    Some(cp)
}

fn u64_be(b: &[u8]) -> u64 {
    let mut x = [0u8; 8];
    x.copy_from_slice(b);
    u64::from_be_bytes(x)
}

fn verify_bundle(trust_bytes: &[u8], bundle: &[u8], pin: &Option<(u64, H32)>) -> Result<(Epoch, Option<(u64, H32)>), u32> {
    let t = dec_trust(trust_bytes).map_err(|_| R_TRUST)?;
    let parsed = (|| -> Result<_, Bad> {
        let mut r = Rd::new(bundle);
        r.magic(b"CHB2")?;
        let man = r.bytes()?;
        let sig = r.take(64)?;
        let f = r.u8()?;
        if f > 1 {
            return Err(Bad);
        }
        let mut tr = None;
        if f == 1 {
            let checkpoint = r.bytes()?;
            let index = r.uv()?;
            let mut incl = Vec::new();
            for _ in 0..r.u8()? {
                incl.push(r.h32()?);
            }
            let c = r.u8()?;
            if c > 1 {
                return Err(Bad);
            }
            let mut cons = None;
            if c == 1 {
                let old = r.uv()?;
                let mut pr = Vec::new();
                for _ in 0..r.u8()? {
                    pr.push(r.h32()?);
                }
                cons = Some((old, pr));
            }
            tr = Some((checkpoint, index, incl, cons));
        }
        r.end()?;
        Ok((man, sig, tr))
    })();
    let (man, sig, tr) = parsed.map_err(|_| R_BUNDLE_PARSE)?;
    let mut msg = b"u3/manifest/v2\n".to_vec();
    msg.extend_from_slice(man);
    if !ed_verify(&t.publisher, &msg, sig) {
        return Err(R_SIG);
    }
    let m = dec_manifest(man).map_err(|_| R_MANIFEST)?;
    let mut new_pin = None;
    if t.log {
        let (checkpoint, index, incl, cons) = tr.ok_or(R_TRANSPARENCY_MISSING)?;
        let cp = parse_checkpoint(checkpoint).ok_or(R_CHECKPOINT)?;
        if cp.origin != t.origin {
            return Err(R_CHECKPOINT);
        }
        let lid = key_id(&t.origin, 1, &t.log_pk);
        let log_ok = cp
            .sigs
            .iter()
            .any(|(n, b)| *n == t.origin && b[..4] == lid && b.len() == 68 && ed_verify(&t.log_pk, &cp.text, &b[4..]));
        if !log_ok {
            return Err(R_CHECKPOINT);
        }
        let mut good = 0u32;
        for (w, (name, wpk)) in t.witnesses.iter().enumerate() {
            if t.witnesses[..w].iter().any(|(n2, p2)| n2 == name && p2 == wpk) {
                continue;
            }
            let wid = key_id(name, 4, wpk);
            for (n, b) in &cp.sigs {
                if n == name && b[..4] == wid && b.len() == 76 {
                    let mut m2 = format!("cosignature/v1\ntime {}\n", u64_be(&b[4..12])).into_bytes();
                    m2.extend_from_slice(&cp.text);
                    if ed_verify(wpk, &m2, &b[12..]) {
                        good += 1;
                    }
                    break;
                }
            }
        }
        if good < t.threshold as u32 {
            return Err(R_WITNESS);
        }
        if !verify_inclusion(index, cp.size, sha256(&[&[0u8], man]), &incl, &cp.root) {
            return Err(R_INCLUSION);
        }
        if let Some((ps, pr)) = pin {
            match &cons {
                Some((old, proof)) if old == ps && verify_consistency(*ps, cp.size, pr, &cp.root, proof) => {}
                _ => return Err(R_CONSISTENCY),
            }
        }
        new_pin = Some((cp.size, cp.root));
    }
    Ok((Epoch { man: m }, new_pin))
}

// ------------------------------------------------------------------ the raw request and the derived bags
struct Request {
    attrs: HashMap<Vec<u8>, Vec<Val>>,
    parents: HashMap<Vec<u8>, Vec<Vec<u8>>>,
}

fn dec_request(data: &[u8]) -> Result<Request, Bad> {
    let mut r = Rd::new(data);
    r.magic(b"CHR2")?;
    let mut q = Request { attrs: HashMap::new(), parents: HashMap::new() };
    let mut last: Option<Vec<u8>> = None;
    for _ in 0..r.count(2)? {
        let name = r.str()?;
        if let Some(l) = &last {
            if name <= *l {
                return Err(Bad);
            }
        }
        last = Some(name.clone());
        let vals = dec_values(&mut r)?;
        q.attrs.insert(name, vals);
    }
    last = None;
    for _ in 0..r.count(2)? {
        let u = r.str()?;
        if let Some(l) = &last {
            if u <= *l {
                return Err(Bad);
            }
        }
        last = Some(u.clone());
        let n = r.count(1)?;
        let mut ps = Vec::with_capacity(n);
        for _ in 0..n {
            ps.push(r.str()?);
        }
        q.parents.insert(u, ps);
    }
    r.end()?;
    Ok(q)
}

const VARS: [&[u8]; 3] = [b"principal", b"action", b"resource"];
static NOVALS: Vec<Val> = Vec::new();

fn attr<'a>(q: &'a Request, name: &[u8]) -> &'a Vec<Val> {
    q.attrs.get(name).unwrap_or(&NOVALS)
}

fn ascii_lower(s: &[u8]) -> Result<Vec<u8>, Unsupported> {
    if !s.is_ascii() {
        return Err(Unsupported);
    }
    Ok(s.to_ascii_lowercase())
}

fn closure(out: &mut Vec<Val>, x: &[u8]) {
    let mut e = vec![b'='];
    e.extend_from_slice(x);
    out.push(Val::Str(e));
    for i in 0..=x.len() {
        if i == x.len() || (x[i] & 0xc0) != 0x80 {
            let mut t = vec![b'^'];
            t.extend_from_slice(&x[..i]);
            out.push(Val::Str(t));
        }
    }
}

fn strs(bag: &[Val]) -> Result<Vec<&Vec<u8>>, Unsupported> {
    let mut o = Vec::with_capacity(bag.len());
    for v in bag {
        match v {
            Val::Str(s) => o.push(s),
            _ => return Err(Unsupported),
        }
    }
    Ok(o)
}

const ONE: i32 = -1;
const RUN: i32 = -2;

fn cps(s: &[u8]) -> Vec<i32> {
    // the input is well-formed UTF-8 (checked by the reader)
    unsafe { std::str::from_utf8_unchecked(s) }.chars().map(|c| c as i32).collect()
}

fn expand(toks: &[Tok], q: &Request) -> Result<Option<Vec<i32>>, Unsupported> {
    let mut out = Vec::new();
    for t in toks {
        if t.var {
            let b = attr(q, &t.text);
            let v: &[u8] = if b.len() == 1 {
                match &b[0] {
                    Val::Str(s) => s,
                    _ => return Err(Unsupported),
                }
            } else if t.dflt.is_some() && b.is_empty() {
                t.dflt.as_ref().unwrap()
            } else {
                return Ok(None);
            };
            out.extend(cps(v));
        } else if t.wild {
            out.extend(cps(&t.text).into_iter().map(|c| if c == '*' as i32 { RUN } else if c == '?' as i32 { ONE } else { c }));
        } else {
            out.extend(cps(&t.text));
        }
    }
    Ok(Some(out))
}

fn lower_cp(c: i32) -> Result<i32, Unsupported> {
    if c >= 0x80 {
        return Err(Unsupported);
    }
    Ok(if c >= 'A' as i32 && c <= 'Z' as i32 { c + 32 } else { c })
}

fn glob(items: &Option<Vec<i32>>, xb: &[u8], fold: bool) -> Result<bool, Unsupported> {
    let items = match items {
        None => return Ok(false),
        Some(v) => v,
    };
    let mut x = cps(xb);
    let mut owned;
    let mut it: &[i32] = items;
    if fold {
        for c in x.iter_mut() {
            *c = lower_cp(*c)?;
        }
        owned = items.clone();
        for c in owned.iter_mut() {
            if *c >= 0 {
                *c = lower_cp(*c)?;
            }
        }
        it = &owned;
    }
    let (mut i, mut j, mut star, mut mark) = (0usize, 0usize, usize::MAX, 0usize);
    while j < x.len() {
        if i < it.len() && (it[i] == ONE || it[i] == x[j]) {
            i += 1;
            j += 1;
        } else if i < it.len() && it[i] == RUN {
            star = i;
            mark = j;
            i += 1;
        } else if star != usize::MAX {
            i = star + 1;
            mark += 1;
            j = mark;
        } else {
            return Ok(false);
        }
    }
    while i < it.len() && it[i] == RUN {
        i += 1;
    }
    Ok(i == it.len())
}

fn num(s: &[u8]) -> Option<f64> {
    let (mut i, n) = (0, s.len());
    if i < n && (s[i] == b'+' || s[i] == b'-') {
        i += 1;
    }
    let (mut d1, mut d2) = (0, 0);
    while i < n && s[i].is_ascii_digit() {
        i += 1;
        d1 += 1;
    }
    if i < n && s[i] == b'.' {
        i += 1;
        while i < n && s[i].is_ascii_digit() {
            i += 1;
            d2 += 1;
        }
    }
    if d1 == 0 && d2 == 0 {
        return None;
    }
    if i < n && (s[i] == b'e' || s[i] == b'E') {
        i += 1;
        if i < n && (s[i] == b'+' || s[i] == b'-') {
            i += 1;
        }
        let mut d3 = 0;
        while i < n && s[i].is_ascii_digit() {
            i += 1;
            d3 += 1;
        }
        if d3 == 0 {
            return None;
        }
    }
    if i != n {
        return None;
    }
    std::str::from_utf8(s).ok()?.parse::<f64>().ok()
}

fn bool_lower(s: &[u8]) -> Vec<u8> {
    s.to_ascii_lowercase()
}

fn flags01(zero: bool, one: bool) -> Vec<Val> {
    let mut o = Vec::new();
    if zero {
        o.push(Val::Str(b"0".to_vec()));
    }
    if one {
        o.push(Val::Str(b"1".to_vec()));
    }
    o
}

fn derive(e: &KeyEntry, q: &Request) -> Result<Vec<Val>, Unsupported> {
    match e {
        KeyEntry::Raw(name) => Ok(attr(q, name).clone()),
        KeyEntry::Unsup => Err(Unsupported),
        KeyEntry::Px(base, fold) => {
            let mut out = Vec::new();
            for x in strs(attr(q, base))? {
                if *fold {
                    closure(&mut out, &ascii_lower(x)?);
                } else {
                    closure(&mut out, x);
                }
            }
            Ok(out)
        }
        KeyEntry::Hpx(base) => {
            let mut out = Vec::new();
            for v in attr(q, base) {
                let s: Vec<u8> = match v {
                    Val::Str(s) => s.clone(),
                    Val::Int(n) => n.to_string().into_bytes(),
                    _ => return Err(Unsupported),
                };
                let h = sha256(&[&s]);
                let mut y: Vec<u8> = Vec::with_capacity(7 + s.len());
                for b in &h[..3] {
                    y.push(HEX[(b >> 4) as usize]);
                    y.push(HEX[(b & 15) as usize]);
                }
                y.push(b'~');
                y.extend_from_slice(&s);
                closure(&mut out, &y);
            }
            Ok(out)
        }
        KeyEntry::Glob(base, fold, pat) => {
            let bag = strs(attr(q, base))?;
            if bag.is_empty() {
                return Ok(Vec::new());
            }
            let items = expand(pat, q)?;
            let (mut z, mut o) = (false, false);
            for x in bag {
                if glob(&items, x, *fold)? {
                    o = true;
                } else {
                    z = true;
                }
            }
            Ok(flags01(z, o))
        }
        KeyEntry::Any(base) => Ok(if attr(q, base).is_empty() { Vec::new() } else { flags01(false, true) }),
        KeyEntry::Pats(op, base, pats) => {
            let (mut z, mut o) = (false, false);
            for x in strs(attr(q, base))? {
                let mut hit = false;
                for p in pats {
                    if glob(&expand(p, q)?, x, *op == 2)? {
                        hit = true;
                        break;
                    }
                }
                if hit {
                    o = true;
                } else {
                    z = true;
                }
            }
            Ok(flags01(z, o))
        }
        KeyEntry::Arn(base, arns) => {
            let (mut z, mut o) = (false, false);
            for x in strs(attr(q, base))? {
                let xs: Vec<&[u8]> = x.splitn(6, |c| *c == b':').collect();
                let mut hit = false;
                for parts in arns {
                    if xs.len() != 6 || parts.len() != 6 {
                        continue;
                    }
                    let mut all = true;
                    for i in 0..6 {
                        if !glob(&expand(&parts[i], q)?, xs[i], false)? {
                            all = false;
                            break;
                        }
                    }
                    if all {
                        hit = true;
                        break;
                    }
                }
                if hit {
                    o = true;
                } else {
                    z = true;
                }
            }
            Ok(flags01(z, o))
        }
        KeyEntry::Plain(op, base, vals) => {
            let (mut z, mut o) = (false, false);
            for x in strs(attr(q, base))? {
                let mut hit = false;
                for v in vals {
                    let m = if *op == 5 {
                        let xl = bool_lower(x);
                        (xl == b"true" || xl == b"false") && xl == bool_lower(v)
                    } else {
                        match (num(x), num(v)) {
                            (Some(a), Some(b)) => match op {
                                6 => a == b,
                                7 => a < b,
                                8 => a <= b,
                                9 => a > b,
                                _ => a >= b,
                            },
                            _ => false,
                        }
                    };
                    if m {
                        hit = true;
                        break;
                    }
                }
                if hit {
                    o = true;
                } else {
                    z = true;
                }
            }
            Ok(flags01(z, o))
        }
        KeyEntry::Cid(v) => Ok(strs(attr(q, VARS[*v]))?.into_iter().map(|s| Val::Str(s.clone())).collect()),
        KeyEntry::Ctype(v) => {
            let mut o = Vec::new();
            for u in strs(attr(q, VARS[*v]))? {
                let at = u.windows(3).position(|w| w == b"::\"").ok_or(Unsupported)?;
                o.push(Val::Str(u[..at].to_vec()));
            }
            Ok(o)
        }
        KeyEntry::Anc(v) => {
            let mut seen: HashSet<Vec<u8>> = HashSet::new();
            let mut todo: Vec<Vec<u8>> = strs(attr(q, VARS[*v]))?.into_iter().cloned().collect();
            while let Some(u) = todo.pop() {
                if seen.insert(u.clone()) {
                    if let Some(ps) = q.parents.get(&u) {
                        todo.extend(ps.iter().cloned());
                    }
                }
            }
            let mut all: Vec<Vec<u8>> = seen.into_iter().collect();
            all.sort();
            Ok(all.into_iter().map(Val::Str).collect())
        }
    }
}

fn bag_key(bag: &[Val]) -> Vec<Vec<u8>> {
    let mut o: Vec<Vec<u8>> = bag
        .iter()
        .map(|v| {
            let mut b = Vec::new();
            enc_value(&mut b, v);
            b
        })
        .collect();
    o.sort();
    o
}

// ------------------------------------------------------------------ cuts: the abstract value V(C)
#[derive(Clone, Copy, Default)]
struct Info {
    tvs: u8,
    v_t: u16,
    vset: u16,
    states: u16,
}

type Ob = Vec<Vec<u8>>; // kind, id, then attribute id / text pairs

struct Cut<'a> {
    root: &'a Slot,
    pages: &'a HashMap<H32, Page>,
    known: HashMap<u32, Vec<Val>>,
    memo: HashMap<H32, Info>,
}

impl<'a> Cut<'a> {
    fn aset(&self, a: &Atom) -> Result<u8, IllTyped> {
        for k in &a.keys {
            if !self.known.contains_key(k) {
                return Ok(if a.kind == A_CMP1 || a.kind == A_BOOL1 || a.mbp != 0 { T | F | U } else { T | F });
            }
        }
        let b = &self.known[&a.keys[0]];
        let c = &a.consts;
        if a.kind == A_ANY {
            let b1 = &self.known[&a.keys[1]];
            if (b.is_empty() && a.mbp & 1 != 0) || (b1.is_empty() && a.mbp & 2 != 0) {
                return Ok(U);
            }
            for x in b {
                for y in b1 {
                    if pred(a.func, x, y)? {
                        return Ok(T);
                    }
                }
            }
            return Ok(F);
        }
        if a.kind == A_CMP1 || a.kind == A_BOOL1 {
            if b.len() != 1 {
                return Ok(U);
            }
            if a.kind == A_BOOL1 {
                return Ok(if b[0] == Val::Bool(true) { T } else { F });
            }
            let r = if a.cf == 1 { pred(a.func, &c[0], &b[0])? } else { pred(a.func, &b[0], &c[0])? };
            return Ok(if r { T } else { F });
        }
        if b.is_empty() {
            return Ok(if a.mbp & 1 != 0 { U } else { F });
        }
        if a.kind == A_MATCH {
            for x in b {
                if pred(a.func, &c[0], x)? {
                    return Ok(T);
                }
            }
            return Ok(F);
        }
        if a.kind == A_ISIN {
            return Ok(if b.iter().any(|x| veq(&c[0], x)) { T } else { F });
        }
        Ok(if b.iter().any(|x| c.iter().any(|y| veq(x, y))) { T } else { F })
    }

    fn fset(&self, f: &Form) -> Result<u8, IllTyped> {
        match f {
            Form::True => Ok(T),
            Form::Atom(a) => self.aset(a),
            Form::Not(p) => {
                let s = self.fset(p)?;
                Ok((if s & T != 0 { F } else { 0 }) | (if s & F != 0 { T } else { 0 }) | (s & U))
            }
            Form::And(parts) | Form::Or(parts) => {
                let and = matches!(f, Form::And(_));
                let (mut acc, stop) = if and { (T, F) } else { (F, T) };
                for p in parts {
                    let s = self.fset(p)?;
                    let mut nx = 0u8;
                    for a in [T, F, U] {
                        if acc & a != 0 {
                            for b in [T, F, U] {
                                if s & b != 0 {
                                    nx |= if and {
                                        if a == F || b == F { F } else if a == U || b == U { U } else { T }
                                    } else if a == T || b == T {
                                        T
                                    } else if a == U || b == U {
                                        U
                                    } else {
                                        F
                                    };
                                }
                            }
                        }
                    }
                    acc = nx;
                    if acc == stop {
                        break;
                    }
                }
                Ok(acc)
            }
        }
    }

    fn violated(&self, cons: &[Con]) -> bool {
        for c in cons {
            if let Some(b) = self.known.get(&c.key) {
                if !b.is_empty() && !b.iter().any(|x| c.vals.iter().any(|y| veq(x, y))) {
                    return true;
                }
            }
        }
        false
    }

    fn f5_status(&self, pg: &Page, d: usize) -> u8 {
        let mut need = false;
        for o in &pg.obs {
            if o.eff != d {
                continue;
            }
            for a in &o.assigns {
                if a.xk == 0 || (a.xk == 1 && a.flag == 0) {
                    continue;
                }
                match self.known.get(&a.key) {
                    None => need = true,
                    Some(b) => {
                        if (a.xk == 1 && b.is_empty()) || (a.xk == 2 && b.len() != 1) {
                            return 1;
                        }
                    }
                }
            }
        }
        if need { 2 } else { 0 }
    }

    fn f5(&self, pg: &Page, v_t: u16) -> u16 {
        if pg.obs.is_empty() {
            return v_t;
        }
        let mut out = v_t;
        for d in [P, D] {
            if (v_t >> d) & 1 != 0 {
                match self.f5_status(pg, d) {
                    1 => out = (out & !(1 << d)) | (1 << PSI[d]),
                    2 => out |= 1 << PSI[d],
                    _ => {}
                }
            }
        }
        out
    }

    fn info(&mut self, h: &H32) -> Result<Info, IllTyped> {
        if let Some(r) = self.memo.get(h) {
            return Ok(*r);
        }
        let pg = &self.pages[h];
        let mut r = Info::default();
        let mut v_t = 0u16;
        if pg.kind != KR {
            let g = &algs()[pg.alg];
            let mut sets = Vec::with_capacity(pg.slots.len());
            for s in &pg.slots {
                sets.push(self.slot_set(s, Some(g))?);
            }
            let states = fold_sets(g, &sets);
            if pg.kind == KS {
                r.states = states;
                self.memo.insert(*h, r);
                return Ok(r);
            }
            for s in 0..14 {
                if (states >> s) & 1 != 0 {
                    v_t |= 1 << g.fin[s];
                }
            }
        }
        let tvs = self.fset(&pg.target)?;
        if pg.kind == KR {
            match &pg.cond {
                None => v_t = 1 << pg.effect,
                Some(c) => {
                    let cvs = self.fset(c)?;
                    if cvs & T != 0 {
                        v_t |= 1 << pg.effect;
                    }
                    if cvs & F != 0 {
                        v_t |= 1 << NA;
                    }
                    if cvs & U != 0 {
                        v_t |= 1 << PSI[pg.effect];
                    }
                }
            }
        }
        v_t = self.f5(pg, v_t);
        let mut vset = 0u16;
        if tvs & T != 0 {
            vset |= v_t;
        }
        if tvs & U != 0 {
            if pg.kind == KR {
                vset |= 1 << PSI[pg.effect];
            } else {
                for v in 0..6 {
                    if (v_t >> v) & 1 != 0 {
                        vset |= 1 << PSI[v];
                    }
                }
            }
        }
        if tvs & F != 0 {
            vset |= 1 << NA;
        }
        r.tvs = tvs;
        r.v_t = v_t;
        r.vset = vset;
        self.memo.insert(*h, r);
        Ok(r)
    }

    fn slot_set(&mut self, s: &Slot, g: Option<&Alg>) -> Result<u16, IllTyped> {
        if self.violated(&s.own) {
            return Ok(1 << g.map_or(NA, |a| a.unit));
        }
        let opened = self.pages.contains_key(&s.child);
        if !s.lift.is_empty() && !opened && self.violated(&s.lift) {
            return Ok(s.lmask);
        }
        if !opened {
            return Ok(s.mask);
        }
        let inf = self.info(&s.child)?;
        if s.kind == KS {
            return Ok(inf.states);
        }
        let g = match g {
            None => return Ok(inf.vset),
            Some(g) => g,
        };
        let mut out = 0u16;
        if g.id == OOA {
            if inf.tvs & F != 0 {
                out |= 1 << SN;
            }
            if inf.tvs & U != 0 {
                out |= 1 << SE;
            }
            if inf.tvs & T != 0 {
                out |= inf.v_t << 8;
            }
            return Ok(out);
        }
        for v in 0..6 {
            if (inf.vset >> v) & 1 != 0 {
                out |= 1 << g.gamma[v];
            }
        }
        Ok(out)
    }

    fn own(&self, pg: &Page, d: usize) -> Option<Vec<Ob>> {
        let mut out = Vec::new();
        for o in &pg.obs {
            if o.eff != d {
                continue;
            }
            let mut pairs: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
            for a in &o.assigns {
                if a.xk == 0 {
                    pairs.push((a.aid.clone(), a.text.clone()));
                    continue;
                }
                let b = self.known.get(&a.key)?;
                for v in b {
                    pairs.push((a.aid.clone(), text(v)));
                }
            }
            pairs.sort();
            let mut ob: Ob = vec![vec![o.kind], o.oid.clone()];
            for (a, t) in pairs {
                ob.push(a);
                ob.push(t);
            }
            out.push(ob);
        }
        Some(out)
    }

    fn units(&self, pg: &'a Page, out: &mut Vec<&'a Slot>) {
        for s in &pg.slots {
            if s.kind == KS {
                if self.violated(&s.own) {
                    continue;
                }
                if let Some(c) = self.pages.get(&s.child) {
                    self.units(c, out);
                    continue;
                }
            }
            out.push(s);
        }
    }

    fn status(&mut self, u: &Slot, g: &Alg, d: usize, cd: usize, inj: bool) -> Result<[bool; 4], IllTyped> {
        let ks = self.slot_set(u, Some(g))?;
        let (mut any, mut all) = (false, true);
        for s in 0..14 {
            if (ks >> s) & 1 != 0 {
                if g.walk_abs[s] {
                    any = true;
                } else {
                    all = false;
                }
            }
        }
        let carrier = (u.ob >> (d - 1)) & 1 != 0;
        let (maybe, sure);
        if u.kind == KS {
            maybe = carrier && (if g.walk_abs[cd] { (ks >> cd) & 1 != 0 } else { ks != (1 << g.unit) });
            sure = false;
        } else if self.pages.contains_key(&u.child) {
            let vs = if self.violated(&u.own) { 1 << NA } else { self.info(&u.child)?.vset };
            maybe = carrier && (vs >> d) & 1 != 0;
            sure = vs == (1 << d);
        } else {
            maybe = carrier && (ks >> cd) & 1 != 0;
            sure = inj && ks == (1 << cd);
        }
        Ok([maybe, sure, any, all])
    }

    fn ob(&mut self, s: &'a Slot, d: usize, mode: u8, rule_l: bool) -> Result<Option<Vec<Ob>>, IllTyped> {
        if (s.ob >> (d - 1)) & 1 == 0 {
            return Ok(Some(Vec::new()));
        }
        let pages = self.pages;
        let pg = match pages.get(&s.child) {
            None => return Ok(None),
            Some(p) => p,
        };
        let mut out = match self.own(pg, d) {
            None => return Ok(None),
            Some(o) => o,
        };
        if pg.kind == KR {
            return Ok(Some(out));
        }
        let g = &algs()[pg.alg];
        let first = mode != 2 || pg.ordered;
        let cd = if g.id == OOA { 8 + d } else { g.gamma[d] };
        let inj = g.id == OOA || (0..6).filter(|&v| g.gamma[v] == g.gamma[d]).count() == 1;
        let fc = mode == 3 && pg.rc && (g.id == DO || g.id == PO || g.id == DUP || g.id == PUD) && g.walk_abs[cd];
        let mut us: Vec<&'a Slot> = Vec::new();
        self.units(pg, &mut us);
        for i in 0..us.len() {
            let u = us[i];
            if fc && (u.ob >> (d - 1)) & 1 == 0 {
                continue;
            }
            let st = self.status(u, g, d, cd, inj)?;
            if !st[0] {
                if first && !fc && st[2] {
                    if st[3] {
                        break;
                    }
                    if !rule_l {
                        return Ok(None);
                    }
                    let mut fixed = true;
                    for j in i + 1..us.len() {
                        let t = self.status(us[j], g, d, cd, inj)?;
                        if t[0] {
                            fixed = false;
                            break;
                        }
                        if t[2] && t[3] {
                            break;
                        }
                    }
                    if fixed {
                        break;
                    }
                    return Ok(None);
                }
                continue;
            }
            if u.kind == KS || !st[1] {
                return Ok(None);
            }
            match self.ob(u, d, mode, rule_l)? {
                None => return Ok(None),
                Some(sub) => out.extend(sub),
            }
            if fc || (first && st[3]) {
                break;
            }
        }
        Ok(Some(out))
    }
}

fn text(v: &Val) -> Vec<u8> {
    match v {
        Val::Str(s) => s.clone(),
        Val::Date(d) => d.to_vec(),
        Val::Bool(b) => (if *b { "true" } else { "false" }).as_bytes().to_vec(),
        Val::Int(n) => n.to_string().into_bytes(),
    }
}

fn enc_obs(obs: &[Ob]) -> Vec<u8> {
    let mut o = Vec::new();
    put_uv(&mut o, obs.len() as u64);
    for ob in obs {
        o.extend_from_slice(&ob[0]);
        put_bytes(&mut o, &ob[1]);
        put_uv(&mut o, ((ob.len() - 2) / 2) as u64);
        for x in &ob[2..] {
            put_bytes(&mut o, x);
        }
    }
    o
}

// ------------------------------------------------------------------ certificates
struct Support<'a> {
    key: u32,
    entry: Option<(KeyEntry, &'a [u8], Vec<H32>)>,
    bag: Option<Vec<Val>>,
}

struct Cert<'a> {
    decision: usize,
    ob_mode: u8,
    obs: Vec<Ob>,
    pages: Vec<&'a [u8]>,
    support: Vec<Support<'a>>,
}

fn dec_cert(data: &[u8]) -> Result<Cert<'_>, Bad> {
    let mut r = Rd::new(data);
    r.magic(b"CHC2")?;
    let (decision, ob_mode) = (r.u8()? as usize, r.u8()?);
    if decision > 5 || ob_mode > 3 {
        return Err(Bad);
    }
    let mut obs = Vec::new();
    for _ in 0..r.count(3)? {
        let kind = r.u8()?;
        let oid = r.str()?;
        if kind != 0x4f && kind != 0x41 {
            return Err(Bad);
        }
        let np = r.count(2)?;
        let mut ob: Ob = vec![vec![kind], oid];
        for _ in 0..2 * np {
            ob.push(r.str()?);
        }
        obs.push(ob);
    }
    if ob_mode == 0 && !obs.is_empty() {
        return Err(Bad);
    }
    let mut pages = Vec::new();
    for _ in 0..r.count(1)? {
        pages.push(r.bytes()?);
    }
    let mut support = Vec::new();
    let mut last: i64 = -1;
    for _ in 0..r.count(2)? {
        let k = r.uv()?;
        let fl = r.u8()?;
        if (k as i64) <= last || fl > 3 || k > 0x7fff_ffff {
            return Err(Bad);
        }
        last = k as i64;
        let mut entry = None;
        if fl & 1 != 0 {
            let at = r.i;
            let e = dec_key(&mut r)?;
            let raw = &data[at..r.i];
            let mut proof = Vec::new();
            for _ in 0..r.u8()? {
                proof.push(r.h32()?);
            }
            entry = Some((e, raw, proof));
        }
        let bag = if fl & 2 != 0 { Some(dec_values(&mut r)?) } else { None };
        support.push(Support { key: k as u32, entry, bag });
    }
    r.end()?;
    Ok(Cert { decision, ob_mode, obs, pages, support })
}

fn verify_cert(ep: Option<&Epoch>, cert_bytes: &[u8], req_bytes: &[u8]) -> Result<(usize, Vec<u8>), u32> {
    let ep = ep.ok_or(R_NO_EPOCH)?;
    let q = dec_request(req_bytes).map_err(|_| R_REQUEST)?;
    let c = dec_cert(cert_bytes).map_err(|_| R_PARSE)?;
    let m = &ep.man;
    if m.ob_mode != 0 && c.ob_mode != m.ob_mode {
        return Err(R_OBMODE);
    }
    let mut hs: Vec<H32> = Vec::with_capacity(c.pages.len());
    for (i, p) in c.pages.iter().enumerate() {
        let h = sha256(&[&[2u8], p]);
        if (i > 0 && hs[i - 1] >= h) || (m.root_page.is_some() && h == m.root.child) {
            return Err(R_PAGE_ORDER);
        }
        hs.push(h);
    }
    let mut pages: HashMap<H32, Page> = HashMap::new();
    for (i, p) in c.pages.iter().enumerate() {
        pages.insert(hs[i], dec_page(p).map_err(|_| R_PAGE_PARSE)?);
    }
    let mut total = pages.len();
    let root_inline = m.root_page.is_some();
    if root_inline {
        total += 1;
    }
    let get = |h: &H32| -> Option<&Page> {
        if root_inline && *h == m.root.child {
            m.root_page.as_ref()
        } else {
            pages.get(h)
        }
    };
    let mut reach: HashSet<H32> = HashSet::new();
    let mut todo = vec![m.root.child];
    while let Some(h) = todo.pop() {
        if let Some(p) = get(&h) {
            if reach.insert(h) {
                for s in &p.slots {
                    todo.push(s.child);
                }
            }
        }
    }
    if reach.len() != total {
        return Err(R_UNLINKED);
    }
    if let Some(rp) = get(&m.root.child) {
        if rp.kind != m.root.kind {
            return Err(R_KIND);
        }
    }
    for h in &reach {
        let par = get(h).unwrap();
        for s in &par.slots {
            if let Some(ch) = get(&s.child) {
                if ch.kind != s.kind || (s.kind == KS && ch.alg != par.alg) {
                    return Err(R_KIND);
                }
            }
        }
    }
    let km = m.flags & F_KM != 0;
    let mut entries: Vec<&KeyEntry> = Vec::with_capacity(c.support.len());
    for s in &c.support {
        if s.key >= m.nkeys {
            return Err(R_KEY);
        }
        let xi_at = m.xi.binary_search(&s.key);
        if km && xi_at.is_err() {
            match &s.entry {
                None => return Err(R_KEY),
                Some((e, raw, proof)) => {
                    if !verify_inclusion(s.key as u64, m.nkeys as u64, sha256(&[&[3u8], raw]), proof, &m.keys_root) {
                        return Err(R_KEYPROOF);
                    }
                    entries.push(e);
                }
            }
        } else {
            if s.entry.is_some() {
                return Err(R_KEY);
            }
            entries.push(if km { &m.xi_entries[xi_at.unwrap()] } else { &m.keys[s.key as usize] });
        }
    }
    // the cut sees the inline root page as an opened page like any other
    let mut all_pages = pages;
    let root_owned;
    let pages_ref: &HashMap<H32, Page> = if root_inline {
        // move the certificate pages next to a reference to the manifest's root page
        root_owned = RootView { extra: m.root_page.as_ref().unwrap(), key: m.root.child };
        return finish(m, &c, &q, &entries, &mut all_pages, Some(&root_owned));
    } else {
        &all_pages
    };
    run_cut(m, &c, &q, &entries, pages_ref)
}

struct RootView<'a> {
    extra: &'a Page,
    key: H32,
}

/// With root_inline the root page lives in the manifest: re-decode it into the page map of this
/// certificate (cheap, and it keeps one owner for every page of the cut).
fn finish(
    m: &Manifest,
    c: &Cert,
    q: &Request,
    entries: &[&KeyEntry],
    pages: &mut HashMap<H32, Page>,
    root: Option<&RootView>,
) -> Result<(usize, Vec<u8>), u32> {
    if let Some(rv) = root {
        pages.insert(rv.key, clone_page(rv.extra));
    }
    run_cut(m, c, q, entries, pages)
}

fn clone_form(f: &Form) -> Form {
    match f {
        Form::True => Form::True,
        Form::Atom(a) => Form::Atom(Atom { kind: a.kind, func: a.func, mbp: a.mbp, cf: a.cf, consts: a.consts.clone(), keys: a.keys.clone() }),
        Form::Not(p) => Form::Not(Box::new(clone_form(p))),
        Form::And(ps) => Form::And(ps.iter().map(clone_form).collect()),
        Form::Or(ps) => Form::Or(ps.iter().map(clone_form).collect()),
    }
}

fn clone_cons(c: &[Con]) -> Vec<Con> {
    c.iter().map(|x| Con { key: x.key, vals: x.vals.clone() }).collect()
}

fn clone_page(p: &Page) -> Page {
    Page {
        kind: p.kind,
        alg: p.alg,
        effect: p.effect,
        ordered: p.ordered,
        rc: p.rc,
        target: clone_form(&p.target),
        cond: p.cond.as_ref().map(clone_form),
        obs: p
            .obs
            .iter()
            .map(|o| ObExpr {
                kind: o.kind,
                eff: o.eff,
                oid: o.oid.clone(),
                assigns: o
                    .assigns
                    .iter()
                    .map(|a| Assign { aid: a.aid.clone(), text: a.text.clone(), xk: a.xk, key: a.key, flag: a.flag })
                    .collect(),
            })
            .collect(),
        slots: p
            .slots
            .iter()
            .map(|s| Slot { child: s.child, kind: s.kind, mask: s.mask, ob: s.ob, lmask: s.lmask, own: clone_cons(&s.own), lift: clone_cons(&s.lift) })
            .collect(),
    }
}

fn run_cut(m: &Manifest, c: &Cert, q: &Request, entries: &[&KeyEntry], pages: &HashMap<H32, Page>) -> Result<(usize, Vec<u8>), u32> {
    let mut cut = Cut { root: &m.root, pages, known: HashMap::new(), memo: HashMap::new() };
    for (i, s) in c.support.iter().enumerate() {
        let mine = derive(entries[i], q).map_err(|_| R_UNSUPPORTED)?;
        if let Some(b) = &s.bag {
            if bag_key(b) != bag_key(&mine) {
                return Err(R_BAG);
            }
        }
        cut.known.insert(s.key, mine);
    }
    for (i, k) in m.xi.iter().enumerate() {
        let e = if m.flags & F_KM != 0 { &m.xi_entries[i] } else { &m.keys[*k as usize] };
        cut.known.insert(*k, derive(e, q).map_err(|_| R_UNSUPPORTED)?);
    }
    let d = c.decision;
    let root = cut.root;
    let vs = cut.slot_set(root, None).map_err(|_| R_ILLTYPED)?;
    if vs != (1 << d) {
        return Err(R_VALUE);
    }
    let mut obs: Vec<Ob> = Vec::new();
    if c.ob_mode != 0 {
        if d != P && d != D {
            if !c.obs.is_empty() {
                return Err(R_OB_CLAIM);
            }
        } else {
            obs = cut.ob(root, d, c.ob_mode, m.flags & F_OBL != 0).map_err(|_| R_ILLTYPED)?.ok_or(R_OB_OPEN)?;
            obs.sort();
            if obs != c.obs {
                return Err(R_OB_DIFF);
            }
        }
    }
    Ok((d, enc_obs(&obs)))
}

const HEX: [u8; 16] = *b"0123456789abcdef";
const STATE: [&str; 6] = ["NA", "P", "D", "IP", "ID", "IDP"];

fn hex(b: &[u8]) -> String {
    let mut s = String::new();
    for x in b {
        s.push(HEX[(x >> 4) as usize] as char);
        s.push(HEX[(x & 15) as usize] as char);
    }
    s
}

fn line(r: &Result<(usize, Vec<u8>), u32>) -> String {
    match r {
        Ok((d, obs)) => format!("0 {} {}", STATE[*d], hex(&sha256(&[obs])[..8])),
        Err(code) => code.to_string(),
    }
}

// ------------------------------------------------------------------ frames: the test and benchmark streams
fn records(data: &[u8]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    let mut i = 0;
    while i + 4 <= data.len() {
        let n = u32::from_be_bytes([data[i], data[i + 1], data[i + 2], data[i + 3]]) as usize;
        out.push(&data[i + 4..i + 4 + n]);
        i += 4 + n;
    }
    out
}

fn parts(rec: &[u8]) -> Vec<&[u8]> {
    let mut r = Rd::new(rec);
    let _ = r.u8();
    let mut p = Vec::new();
    while r.i < rec.len() {
        match r.bytes() {
            Ok(b) => p.push(b),
            Err(_) => panic!("malformed frame"),
        }
    }
    p
}

fn stream(data: &[u8], out: &mut dyn Write) {
    let mut trust: &[u8] = &[];
    let mut pin: Option<(u64, H32)> = None;
    let mut ep: Option<Epoch> = None;
    for rec in records(data) {
        let p = parts(rec);
        match rec[0] {
            b'T' => trust = p[0],
            b'P' => {
                pin = if p.is_empty() {
                    None
                } else {
                    let mut h = [0u8; 32];
                    h.copy_from_slice(p[1]);
                    Some((std::str::from_utf8(p[0]).unwrap().parse().unwrap(), h))
                }
            }
            b'B' => match verify_bundle(trust, p[0], &pin) {
                Ok((e, _)) => {
                    ep = Some(e);
                    writeln!(out, "0").unwrap();
                }
                Err(code) => {
                    ep = None;
                    writeln!(out, "{}", code).unwrap();
                }
            },
            b'C' => writeln!(out, "{}", line(&verify_cert(ep.as_ref(), p[0], p[1]))).unwrap(),
            b'F' => match verify_bundle(trust, p[0], &pin) {
                Ok((e, _)) => writeln!(out, "{}", line(&verify_cert(Some(&e), p[1], p[2]))).unwrap(),
                Err(code) => writeln!(out, "{}", code).unwrap(),
            },
            b'S' => writeln!(out, "{}", if ed_verify(p[0], p[1], p[2]) { 1 } else { 0 }).unwrap(),
            _ => panic!("frame kind"),
        }
    }
}

fn stats(t: &[u128]) -> String {
    if t.is_empty() {
        return "null".to_string();
    }
    let mut s = t.to_vec();
    s.sort();
    let rank = |p: usize| (((p * s.len() + 99) / 100).max(1) - 1).min(s.len() - 1);
    let sum: u128 = s.iter().sum();
    format!(
        "{{\"n\":{},\"p50\":{},\"p95\":{},\"p99\":{},\"mean\":{},\"min\":{},\"max\":{}}}",
        s.len(),
        s[rank(50)],
        s[rank(95)],
        s[rank(99)],
        (sum as f64 / s.len() as f64).round() as u128,
        s[0],
        s[s.len() - 1]
    )
}

fn bench(data: &[u8], warm: i64, reps: i64, out: &mut dyn Write) {
    let mut trust: &[u8] = &[];
    let mut ep: Option<Epoch> = None;
    let (mut cs, mut fs) = (Vec::new(), Vec::new());
    for rec in records(data) {
        let p = parts(rec);
        match rec[0] {
            b'T' => trust = p[0],
            b'B' => ep = verify_bundle(trust, p[0], &None).ok().map(|x| x.0),
            b'C' => cs.push(p),
            b'F' => fs.push(p),
            _ => {}
        }
    }
    let mut sink = 0u64;
    let (mut tc, mut tf, mut tb) = (Vec::new(), Vec::new(), Vec::new());
    for pass in -warm..reps {
        for p in &cs {
            let t0 = std::time::Instant::now();
            let r = verify_cert(ep.as_ref(), p[0], p[1]);
            let dt = t0.elapsed().as_nanos();
            sink += r.is_err() as u64;
            if pass >= 0 {
                tc.push(dt);
            }
        }
        for p in &fs {
            let t0 = std::time::Instant::now();
            let b = verify_bundle(trust, p[0], &None);
            let t1 = t0.elapsed().as_nanos();
            let ok = match &b {
                Ok((e, _)) => verify_cert(Some(e), p[1], p[2]).is_ok(),
                Err(_) => false,
            };
            let t2 = t0.elapsed().as_nanos();
            sink += !ok as u64;
            if pass >= 0 {
                tf.push(t2);
                tb.push(t1);
            }
        }
    }
    writeln!(
        out,
        "{{\"impl\":\"rust\",\"errors\":{},\"cached_ns\":{},\"full_ns\":{},\"bundle_ns\":{}}}",
        sink,
        stats(&tc),
        stats(&tf),
        stats(&tb)
    )
    .unwrap();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::with_capacity(1 << 16, stdout.lock());
    if args.len() >= 3 && args[1] == "stream" {
        let data = std::fs::read(&args[2]).expect("cannot read the frame file");
        stream(&data, &mut out);
    } else if args.len() >= 5 && args[1] == "bench" {
        let data = std::fs::read(&args[2]).expect("cannot read the frame file");
        bench(&data, args[3].parse().unwrap(), args[4].parse().unwrap(), &mut out);
    } else {
        writeln!(out, "usage: verifier stream <frames> | bench <frames> <warm-up passes> <timed passes>").unwrap();
        out.flush().unwrap();
        std::process::exit(2);
    }
    out.flush().unwrap();
}
