import java.io.BufferedOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.math.BigInteger;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.security.GeneralSecurityException;
import java.security.KeyFactory;
import java.security.MessageDigest;
import java.security.PublicKey;
import java.security.Signature;
import java.security.spec.EdECPoint;
import java.security.spec.EdECPublicKeySpec;
import java.security.spec.NamedParameterSpec;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

/**
 * Stand-alone verifier of wire v2 certificates (WIRE_SPEC.md).  JDK only, no other JAR.
 * Build:  javac --release 21 -encoding UTF-8 StandaloneVerifier.java
 *
 * It checks, from a RAW request and nothing the prover says about that request:
 *   the Ed25519 signature of the manifest (one rule: canonical A and R, S &lt; L, cofactorless),
 *   the transparency evidence (C2SP checkpoint, RFC 9162 inclusion and consistency, witnesses),
 *   the hash links of the disclosed pages to the signed root, the abstract value V(C) of the cut
 *   (ten combining algorithms, headers with own / lifted constraints and lifted masks), and the
 *   obligation set under the witness semantics pinned by the manifest (first / all / fc, rule F5,
 *   hasOb bits, optional look-ahead rule L).
 * The Python reference is src/u3_ref.py (the U1 core behind the v2 decoders); verifier.rs is
 * the third implementation.  All three print the same verdict line for the same frame.
 */
public final class StandaloneVerifier {
    private StandaloneVerifier() { }

    // ------------------------------------------------------------------ reason codes
    static final int OK = 0, R_PARSE = 1, R_OBMODE = 2, R_PAGE_PARSE = 3, R_PAGE_ORDER = 4, R_UNLINKED = 5, R_KIND = 6,
            R_KEY = 7, R_KEYPROOF = 8, R_UNSUPPORTED = 9, R_BAG = 10, R_ILLTYPED = 11, R_VALUE = 12, R_OB_CLAIM = 13,
            R_OB_OPEN = 14, R_OB_DIFF = 15, R_REQUEST = 16, R_BUNDLE_PARSE = 20, R_SIG = 21, R_MANIFEST = 22,
            R_TRANSPARENCY_MISSING = 23, R_CHECKPOINT = 24, R_WITNESS = 25, R_INCLUSION = 26, R_CONSISTENCY = 27,
            R_NO_EPOCH = 28, R_TRUST = 29;

    static final class Bad extends Exception {
        private static final long serialVersionUID = 1L;

        Bad(String m) { super(m, null, false, false); }
    }

    static final class Unsupported extends Exception {
        private static final long serialVersionUID = 1L;

        Unsupported() { super(null, null, false, false); }
    }

    static final class IllTyped extends Exception {
        private static final long serialVersionUID = 1L;

        IllTyped() { super(null, null, false, false); }
    }

    // ------------------------------------------------------------------ strict reader
    static final class Rd {
        final byte[] b;
        int i;
        final int n;

        Rd(byte[] b) { this.b = b; this.n = b.length; }

        int u8() throws Bad {
            if (i >= n) throw new Bad("eof");
            return b[i++] & 0xFF;
        }

        long uv() throws Bad {
            long v = 0;
            for (int cnt = 0; cnt < 9; cnt++) {
                int c = u8();
                v |= (long) (c & 0x7F) << (7 * cnt);
                if ((c & 0x80) == 0) {
                    if (c == 0 && cnt > 0) throw new Bad("non-minimal uv");
                    return v;
                }
            }
            throw new Bad("uv too long");
        }

        int idx() throws Bad {                       // a uv that must fit an int
            long v = uv();
            if (v > Integer.MAX_VALUE) throw new Bad("index");
            return (int) v;
        }

        byte[] take(long k) throws Bad {
            if (k < 0 || n - i < k) throw new Bad("eof");
            byte[] r = Arrays.copyOfRange(b, i, i + (int) k);
            i += (int) k;
            return r;
        }

        byte[] bytes() throws Bad { return take(uv()); }

        byte[] str() throws Bad {
            byte[] s = bytes();
            if (!utf8(s)) throw new Bad("utf-8");
            return s;
        }

        int count(int unit) throws Bad {
            long k = uv();
            if (k > (long) (n - i) / unit) throw new Bad("count");
            return (int) k;
        }

        void end() throws Bad {
            if (i != n) throw new Bad("trailing bytes");
        }
    }

    /** Well-formed UTF-8 (Unicode Table 3-7): no overlong forms, no surrogates, at most U+10FFFF. */
    static boolean utf8(byte[] s) {
        int i = 0, n = s.length;
        while (i < n) {
            int c = s[i] & 0xFF;
            if (c < 0x80) { i++; continue; }
            int need, lo = 0x80, hi = 0xBF;
            if (c >= 0xC2 && c <= 0xDF) need = 1;
            else if (c == 0xE0) { need = 2; lo = 0xA0; }
            else if (c >= 0xE1 && c <= 0xEC) need = 2;
            else if (c == 0xED) { need = 2; hi = 0x9F; }
            else if (c >= 0xEE && c <= 0xEF) need = 2;
            else if (c == 0xF0) { need = 3; lo = 0x90; }
            else if (c >= 0xF1 && c <= 0xF3) need = 3;
            else if (c == 0xF4) { need = 3; hi = 0x8F; }
            else return false;
            if (n - i <= need) return false;
            int c1 = s[i + 1] & 0xFF;
            if (c1 < lo || c1 > hi) return false;
            for (int k = 2; k <= need; k++) {
                int ck = s[i + k] & 0xFF;
                if (ck < 0x80 || ck > 0xBF) return false;
            }
            i += need + 1;
        }
        return true;
    }

    // ------------------------------------------------------------------ values
    static final class Val {
        final int tag;          // 1 string, 2 boolean, 3 integer, 5 date
        final byte[] s;
        final long n;

        Val(int tag, byte[] s, long n) { this.tag = tag; this.s = s; this.n = n; }

        static Val str(byte[] s) { return new Val(1, s, 0); }

        boolean num() { return tag == 2 || tag == 3; }
    }

    static boolean veq(Val a, Val b) {
        if (a.num() && b.num()) return a.n == b.n;
        return a.tag == b.tag && Arrays.equals(a.s, b.s);
    }

    static int vcmp(Val a, Val b) throws IllTyped {
        if (a.num() && b.num()) return Long.compare(a.n, b.n);
        if (a.tag == b.tag && !a.num()) return Arrays.compareUnsigned(a.s, b.s);
        throw new IllTyped();
    }

    static Val decValue(Rd r) throws Bad {
        int t = r.u8();
        if (t == 1) return Val.str(r.str());
        if (t == 2) {
            int b = r.u8();
            if (b > 1) throw new Bad("bool");
            return new Val(2, null, b);
        }
        if (t == 3) {
            long z = r.uv();
            return new Val(3, null, (z >>> 1) ^ -(z & 1));
        }
        if (t == 5) {
            byte[] d = r.take(10);
            if (!dateOk(d)) throw new Bad("date");
            return new Val(5, d, 0);
        }
        throw new Bad("value tag");
    }

    static boolean dateOk(byte[] d) {
        for (int i = 0; i < 10; i++) {
            if (i == 4 || i == 7) { if (d[i] != '-') return false; }
            else if (d[i] < '0' || d[i] > '9') return false;
        }
        int y = (d[0] - '0') * 1000 + (d[1] - '0') * 100 + (d[2] - '0') * 10 + (d[3] - '0');
        int m = (d[5] - '0') * 10 + (d[6] - '0'), day = (d[8] - '0') * 10 + (d[9] - '0');
        if (y < 1 || m < 1 || m > 12 || day < 1) return false;
        int[] dim = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
        int max = dim[m - 1] + ((m == 2 && (y % 4 == 0 && (y % 100 != 0 || y % 400 == 0))) ? 1 : 0);
        return day <= max;
    }

    static Val[] decValues(Rd r) throws Bad {
        Val[] out = new Val[r.count(2)];
        for (int i = 0; i < out.length; i++) out[i] = decValue(r);
        return out;
    }

    static void encValue(Out o, Val v) {
        o.u8(v.tag);
        if (v.tag == 1) o.bytes(v.s);
        else if (v.tag == 2) o.u8((int) v.n);
        else if (v.tag == 3) o.uv((v.n << 1) ^ (v.n >> 63));
        else o.raw(v.s);
    }

    static final class Out {
        byte[] b = new byte[64];
        int n;

        void need(int k) { if (n + k > b.length) b = Arrays.copyOf(b, Math.max(b.length * 2, n + k)); }

        void u8(int v) { need(1); b[n++] = (byte) v; }

        void uv(long v) {
            while (true) {
                int c = (int) (v & 0x7F);
                v >>>= 7;
                if (v != 0) u8(c | 0x80); else { u8(c); return; }
            }
        }

        void raw(byte[] x) { need(x.length); System.arraycopy(x, 0, b, n, x.length); n += x.length; }

        void bytes(byte[] x) { uv(x.length); raw(x); }

        byte[] done() { return Arrays.copyOf(b, n); }
    }

    // ------------------------------------------------------------------ formulas
    static final int A_MATCH = 0, A_CMP1 = 1, A_ISIN = 2, A_MEMBER = 3, A_ANY = 4, A_BOOL1 = 5;
    static final int T = 1, F = 2, U = 4;                  // truth values as bits of a set

    static final class Atom {
        int kind, fn, mbp, cf;
        Val[] consts;
        int[] keys;
    }

    static final class Form {
        int tag;                // 0 true, 1 atom, 2 not, 3 and, 4 or
        Atom a;
        Form[] parts;
    }

    static Form decFormula(Rd r, int depth) throws Bad {
        if (depth > 64) throw new Bad("formula depth");
        Form f = new Form();
        f.tag = r.u8();
        if (f.tag == 0) return f;
        if (f.tag == 1) {
            Atom a = f.a = new Atom();
            a.kind = r.u8();
            a.fn = r.u8();
            if (a.kind > 5 || a.fn > 25 || a.fn == 9) throw new Bad("atom");
            a.consts = decValues(r);
            int nk = r.u8();
            if (nk != (a.kind == A_ANY ? 2 : 1)) throw new Bad("atom keys");
            a.keys = new int[nk];
            for (int i = 0; i < nk; i++) a.keys[i] = r.idx();
            a.mbp = r.u8();
            a.cf = r.u8();
            if ((a.mbp >> nk) != 0 || a.cf > 1) throw new Bad("atom flags");
            if (((a.kind == A_MATCH || a.kind == A_CMP1 || a.kind == A_ANY) && a.fn == 0)
                    || ((a.kind == A_MATCH || a.kind == A_CMP1 || a.kind == A_ISIN) && a.consts.length == 0))
                throw new Bad("atom shape");
            return f;
        }
        if (f.tag == 2) {
            f.parts = new Form[] {decFormula(r, depth + 1)};
            return f;
        }
        if (f.tag == 3 || f.tag == 4) {
            f.parts = new Form[r.count(1)];
            for (int i = 0; i < f.parts.length; i++) f.parts[i] = decFormula(r, depth + 1);
            return f;
        }
        throw new Bad("formula tag");
    }

    static boolean pred(int fn, Val a, Val b) throws IllTyped {
        if (fn <= 8) return veq(a, b);
        int c = vcmp(a, b);
        switch ((fn - 10) & 3) {
            case 0: return c > 0;
            case 1: return c < 0;
            case 2: return c >= 0;
            default: return c <= 0;
        }
    }

    // ------------------------------------------------------------------ states and algorithms
    static final int NA = 0, P = 1, D = 2, IP = 3, ID = 4, IDP = 5, SN = 6, SE = 7;      // 8 + v: exactly one, value v
    static final int V6MASK = 0x3F;
    static final int[] PSI = {NA, IP, ID, IP, ID, IDP};
    static final int[] SWAP = {NA, D, P, ID, IP, IDP};
    static final int DO = 0, PO = 1, FA = 2, OOA = 3, DUP = 4, PUD = 5;

    static final class Alg {
        int id, unit, domain;
        int[][] op = new int[14][14];
        int[] gamma = new int[6], fin = new int[14];
        boolean[] walkAbs = new boolean[14];
    }

    static final Alg[] ALG = new Alg[10];

    static {
        int[] up = {0x3F, (1 << P) | (1 << IDP) | (1 << D), 1 << D, (1 << IP) | (1 << P) | (1 << IDP) | (1 << D),
                (1 << ID) | (1 << IDP) | (1 << D), (1 << IDP) | (1 << D)};
        int[][] jdo = new int[6][6], jpo = new int[6][6];
        for (int a = 0; a < 6; a++)
            for (int b = 0; b < 6; b++) {
                int c = up[a] & up[b];
                for (int v = 0; v < 6; v++)
                    if (((c >> v) & 1) != 0 && (c & ~up[v]) == 0) { jdo[a][b] = v; break; }
            }
        for (int a = 0; a < 6; a++)
            for (int b = 0; b < 6; b++) jpo[a][b] = SWAP[jdo[SWAP[a]][SWAP[b]]];
        int[][] chains = {{NA, IP, P, IDP, D}, {NA, ID, D, IDP, P}, {NA, P, D}, {NA, IDP, D, P}};
        int[][] gmaps = {{NA, P, D, IP, IDP, IDP}, {NA, P, D, IDP, ID, IDP}, {NA, P, D, D, D, D}, {NA, P, D, IDP, IDP, IDP}};
        for (int id = 0; id < 10; id++) {
            Alg g = ALG[id] = new Alg();
            g.id = id;
            for (int[] row : g.op) Arrays.fill(row, -1);
            for (int v = 0; v < 6; v++) { g.gamma[v] = v; g.fin[v] = v; }
            g.unit = NA;
            g.domain = V6MASK;
            if (id == DO || id == PUD || id == PO || id == DUP) {
                int[][] j = (id == DO || id == PUD) ? jdo : jpo;
                int top = (id == DO || id == PUD) ? D : P;
                for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) g.op[a][b] = j[a][b];
                g.walkAbs[top] = true;
                if (id == DUP) for (int v = 0; v < 6; v++) g.fin[v] = v == P ? P : D;
                if (id == PUD) for (int v = 0; v < 6; v++) g.fin[v] = v == D ? D : P;
            } else if (id == FA) {
                for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) g.op[a][b] = a != NA ? a : b;
                for (int v = 1; v < 6; v++) g.walkAbs[v] = true;
            } else if (id == OOA) {
                g.unit = SN;
                g.domain = 0x3FC0;
                for (int a = 6; a < 14; a++) for (int b = 6; b < 14; b++) g.op[a][b] = a == SN ? b : b == SN ? a : SE;
                g.fin[SN] = NA;
                g.fin[SE] = IDP;
                for (int v = 0; v < 6; v++) g.fin[8 + v] = v;
                for (int a = 7; a < 14; a++) g.walkAbs[a] = true;
            } else {
                int[] chain = chains[id - 6];
                int[] pos = new int[6];
                Arrays.fill(pos, -1);
                g.domain = 0;
                for (int i = 0; i < chain.length; i++) { pos[chain[i]] = i; g.domain |= 1 << chain[i]; }
                for (int a : chain) for (int b : chain) g.op[a][b] = pos[a] >= pos[b] ? a : b;
                g.gamma = gmaps[id - 6];
                g.walkAbs[chain[chain.length - 1]] = true;
            }
        }
    }

    static int foldSets(Alg g, int[] sets) {
        int acc = 1 << g.unit;
        for (int s : sets) {
            int nx = 0;
            for (int a = 0; a < 14; a++)
                if (((acc >> a) & 1) != 0)
                    for (int b = 0; b < 14; b++)
                        if (((s >> b) & 1) != 0) nx |= 1 << g.op[a][b];
            acc = nx;
        }
        return acc;
    }

    // ------------------------------------------------------------------ slots and pages
    static final int KR = 0, KP = 1, KS = 2;

    static final class Con {
        int key;
        Val[] vals;
    }

    static final class Slot {
        byte[] child;
        ByteBuffer hk;
        int kind, mask, ob, lmask;
        Con[] own, lift;
    }

    static final class Assign {
        byte[] aid, text;
        int xk, key, flag;
    }

    static final class ObExpr {
        int kind, eff;
        byte[] oid;
        Assign[] assigns;
    }

    static final class Page {
        byte[] hash;
        int kind, alg, effect, size;
        boolean ordered, rc;
        Form target, cond;
        ObExpr[] obs = new ObExpr[0];
        Slot[] slots = new Slot[0];
    }

    static Con[] decCons(Rd r) throws Bad {
        Con[] out = new Con[r.count(2)];
        for (int i = 0; i < out.length; i++) {
            Con c = out[i] = new Con();
            c.key = r.idx();
            c.vals = decValues(r);
        }
        return out;
    }

    static int decMask(Rd r) throws Bad {
        int m = (r.u8() << 8) | r.u8();
        if ((m >> 14) != 0) throw new Bad("mask");
        return m;
    }

    static Slot decSlot(Rd r) throws Bad {
        Slot s = new Slot();
        s.child = r.take(32);
        s.hk = ByteBuffer.wrap(s.child);
        s.kind = r.u8();
        if (s.kind > 2) throw new Bad("slot kind");
        s.mask = decMask(r);
        s.ob = r.u8();
        if (s.ob > 3) throw new Bad("ob bits");
        s.own = decCons(r);
        s.lift = decCons(r);
        if (s.lift.length > 0) s.lmask = decMask(r);
        return s;
    }

    static Page decPage(byte[] data) throws Bad {
        Rd r = new Rd(data);
        if (r.u8() != 'P' || r.u8() != '2') throw new Bad("page magic");
        Page p = new Page();
        p.size = data.length;
        p.kind = r.u8();
        if (p.kind > 2) throw new Bad("page kind");
        r.take(16);
        int fl = r.u8();
        if ((fl >> 4) != 0 || (p.kind == KS && fl != 0) || (p.kind != KP && (fl & 12) != 0) || (p.kind != KR && (fl & 2) != 0))
            throw new Bad("page flags");
        if (p.kind == KR) {
            p.effect = r.u8();
            if (p.effect != 1 && p.effect != 2) throw new Bad("effect");
        } else {
            p.alg = r.u8();
            if (p.alg > 9) throw new Bad("algorithm");
        }
        if (p.kind != KS) {
            if ((fl & 1) != 0) p.target = decFormula(r, 0);
            if ((fl & 2) != 0) p.cond = decFormula(r, 0);
            p.obs = new ObExpr[r.count(4)];
            for (int i = 0; i < p.obs.length; i++) {
                ObExpr o = p.obs[i] = new ObExpr();
                o.kind = r.u8();
                o.oid = r.str();
                o.eff = r.u8();
                if ((o.kind != 0x4F && o.kind != 0x41) || (o.eff != 1 && o.eff != 2)) throw new Bad("obligation");
                o.assigns = new Assign[r.count(3)];
                for (int k = 0; k < o.assigns.length; k++) {
                    Assign a = o.assigns[k] = new Assign();
                    a.aid = r.str();
                    a.xk = r.u8();
                    if (a.xk == 0) a.text = r.str();
                    else if (a.xk == 1 || a.xk == 2) {
                        a.key = r.idx();
                        a.flag = r.u8();
                        if (a.flag > 1) throw new Bad("assign flag");
                    } else throw new Bad("assign kind");
                }
            }
            p.ordered = (fl & 4) != 0;
            p.rc = (fl & 8) != 0;
        }
        if (p.kind != KR) {
            p.slots = new Slot[r.count(38)];
            for (int i = 0; i < p.slots.length; i++) p.slots[i] = decSlot(r);
            int dom = ALG[p.alg].domain;
            for (Slot s : p.slots)
                if (((s.mask | s.lmask) & ~dom) != 0) throw new Bad("mask outside the state space of the algorithm");
        }
        r.end();
        return p;
    }

    // ------------------------------------------------------------------ key entries
    static final int K_RAW = 0, K_PX = 1, K_HPX = 2, K_GLOB = 3, K_ELEM = 4, K_CID = 5, K_CTYPE = 6, K_ANC = 7, K_UNSUP = 8;

    static final class Tok {
        boolean var, wild, hasDefault;
        byte[] text, dflt;      // literal text, or the variable name
    }

    static final class KeyEntry {
        int kind, op, var;
        boolean fold;
        byte[] base;
        Tok[] pat;              // K_GLOB
        Tok[][] pats;           // string operators: one pattern per policy value
        Tok[][][] arns;         // ARN operators: the colon-separated parts of every policy value
        byte[][] vals;          // Bool and Numeric operators
    }

    static Tok[] decPattern(Rd r) throws Bad {
        Tok[] out = new Tok[r.count(2)];
        for (int i = 0; i < out.length; i++) {
            Tok t = out[i] = new Tok();
            int k = r.u8();
            if (k == 0) {
                t.text = r.str();
                int w = r.u8();
                if (w > 1) throw new Bad("pattern flag");
                t.wild = w == 1;
            } else if (k == 1) {
                t.var = true;
                t.text = r.str();
                int h = r.u8();
                if (h > 1) throw new Bad("pattern flag");
                t.hasDefault = h == 1;
                if (t.hasDefault) t.dflt = r.str();
            } else throw new Bad("pattern token");
        }
        return out;
    }

    static KeyEntry decKey(Rd r) throws Bad {
        KeyEntry e = new KeyEntry();
        e.kind = r.u8();
        switch (e.kind) {
            case K_RAW: case K_UNSUP: case K_HPX:
                e.base = r.str();
                return e;
            case K_PX: case K_GLOB: {
                e.base = r.str();
                int f = r.u8();
                if (f > 1) throw new Bad("fold");
                e.fold = f == 1;
                if (e.kind == K_GLOB) e.pat = decPattern(r);
                return e;
            }
            case K_CID: case K_CTYPE: case K_ANC:
                e.var = r.u8();
                if (e.var > 2) throw new Bad("var");
                return e;
            case K_ELEM: {
                e.op = r.u8();
                if (e.op > 10) throw new Bad("op");
                e.base = r.str();
                int n = r.count(1);
                if (e.op >= 1 && e.op <= 3) {
                    e.pats = new Tok[n][];
                    for (int i = 0; i < n; i++) e.pats[i] = decPattern(r);
                } else if (e.op == 4) {
                    e.arns = new Tok[n][][];
                    for (int i = 0; i < n; i++) {
                        e.arns[i] = new Tok[r.count(1)][];
                        for (int k = 0; k < e.arns[i].length; k++) e.arns[i][k] = decPattern(r);
                    }
                } else {
                    e.vals = new byte[n][];
                    for (int i = 0; i < n; i++) e.vals[i] = r.str();
                }
                return e;
            }
            default:
                throw new Bad("key kind");
        }
    }

    // ------------------------------------------------------------------ manifest, trust, epoch
    static final int F_S1D = 1, F_RI = 2, F_OBL = 4, F_KM = 8;

    static final class Manifest {
        byte[] store, keysRoot, rootPageBytes;
        long epoch, recordedAt, tokenCap;
        int k, hmode, obMode, flags, nkeys;
        Slot root;
        KeyEntry[] keys;                         // null with a Merkle key table
        int[] xi;
        KeyEntry[] xiEntries;
        Page rootPage;
    }

    static Manifest decManifest(byte[] data) throws Bad {
        Rd r = new Rd(data);
        if (r.u8() != 'C' || r.u8() != 'H' || r.u8() != 'M' || r.u8() != '2') throw new Bad("manifest magic");
        Manifest m = new Manifest();
        m.store = r.str();
        m.epoch = r.uv();
        m.recordedAt = r.uv();
        m.k = r.u8();
        m.hmode = r.u8();
        m.obMode = r.u8();
        m.flags = r.u8();
        if ((m.hmode != 1 && m.hmode != 2) || m.obMode > 3 || (m.flags >> 4) != 0 || m.k < 2) throw new Bad("manifest header");
        m.tokenCap = r.uv();
        m.root = decSlot(r);
        if (m.root.kind == KS || ((m.root.mask | m.root.lmask) & ~V6MASK) != 0) throw new Bad("root slot");
        long n = r.uv();
        if (n > Integer.MAX_VALUE) throw new Bad("count");
        m.nkeys = (int) n;
        boolean km = (m.flags & F_KM) != 0;
        if (km) m.keysRoot = r.take(32);
        else {
            if (n > r.n - r.i) throw new Bad("count");
            m.keys = new KeyEntry[m.nkeys];
            for (int i = 0; i < m.nkeys; i++) m.keys[i] = decKey(r);
        }
        int nx = r.count(1);
        m.xi = new int[nx];
        m.xiEntries = new KeyEntry[nx];
        long last = -1;
        for (int i = 0; i < nx; i++) {
            long x = r.uv();
            if (x <= last || x >= n) throw new Bad("xi");
            last = x;
            m.xi[i] = (int) x;
            m.xiEntries[i] = km ? decKey(r) : m.keys[(int) x];
        }
        if ((m.flags & F_RI) != 0) m.rootPageBytes = r.bytes();
        r.end();
        return m;
    }

    static final class Trust {
        byte[] publisher, origin, logPk;
        boolean log;
        int threshold;
        byte[][] witNames, witPks;
    }

    static Trust decTrust(byte[] data) throws Bad {
        Rd r = new Rd(data);
        if (r.u8() != 'C' || r.u8() != 'H' || r.u8() != 'T' || r.u8() != '2') throw new Bad("trust magic");
        Trust t = new Trust();
        t.publisher = r.take(32);
        int f = r.u8();
        if (f > 1) throw new Bad("flag");
        if (f == 1) {
            t.log = true;
            t.origin = r.str();
            t.logPk = r.take(32);
            t.threshold = r.u8();
            int n = r.u8();
            t.witNames = new byte[n][];
            t.witPks = new byte[n][];
            for (int i = 0; i < n; i++) { t.witNames[i] = r.str(); t.witPks[i] = r.take(32); }
        }
        r.end();
        return t;
    }

    static final class Epoch {
        Manifest man;
        long pinSize = -1;
        byte[] pinRoot;
    }

    static final class Result {
        int code;
        Epoch epoch;
        int decision;
        byte[] obs;                              // canonical encoding of the verified obligation list

        Result(int code) { this.code = code; }
    }

    // ------------------------------------------------------------------ hashing, Ed25519, Merkle, checkpoints
    static byte[] sha256(byte[]... parts) {
        try {
            MessageDigest md = MessageDigest.getInstance("SHA-256");
            for (byte[] p : parts) md.update(p);
            return md.digest();
        } catch (GeneralSecurityException e) {
            throw new IllegalStateException(e);
        }
    }

    static final byte[] D_LEAF = {0}, D_NODE = {1}, D_PAGE = {2}, D_KEY = {3};

    static byte[] pageHash(byte[] page) { return sha256(D_PAGE, page); }

    static final BigInteger P25519 = BigInteger.TWO.pow(255).subtract(BigInteger.valueOf(19));
    static final BigInteger ORDER_L = BigInteger.TWO.pow(252).add(new BigInteger("27742317777372353535851937790883648493"));

    static BigInteger le(byte[] b, int from, int to) {
        byte[] r = new byte[to - from];
        for (int i = 0; i < r.length; i++) r[i] = b[to - 1 - i];
        return new BigInteger(1, r);
    }

    /** Canonical encoding of a curve point as far as bytes can tell: y below p, and not the
     *  encodings of x = 0 with the sign bit set (y = 1 or y = p - 1), which RFC 8032 refuses. */
    static boolean canonicalPoint(byte[] b, int off) {
        byte[] c = Arrays.copyOfRange(b, off, off + 32);
        boolean sign = (c[31] & 0x80) != 0;
        c[31] &= 0x7F;
        BigInteger y = le(c, 0, 32);
        if (y.compareTo(P25519) >= 0) return false;
        return !(sign && (y.equals(BigInteger.ONE) || y.equals(P25519.subtract(BigInteger.ONE))));
    }

    /** The one Ed25519 rule of WIRE_SPEC.md on top of java.security. */
    static boolean edVerify(byte[] pk, byte[] msg, byte[] sig) {
        if (pk.length != 32 || sig.length != 64) return false;
        if (!canonicalPoint(pk, 0) || !canonicalPoint(sig, 0)) return false;
        if (le(sig, 32, 64).compareTo(ORDER_L) >= 0) return false;
        try {
            byte[] c = pk.clone();
            boolean xOdd = (c[31] & 0x80) != 0;
            c[31] &= 0x7F;
            PublicKey key = KeyFactory.getInstance("Ed25519").generatePublic(
                    new EdECPublicKeySpec(NamedParameterSpec.ED25519, new EdECPoint(xOdd, le(c, 0, 32))));
            Signature s = Signature.getInstance("Ed25519");
            s.initVerify(key);
            s.update(msg);
            return s.verify(sig);
        } catch (GeneralSecurityException | RuntimeException e) {
            return false;
        }
    }

    /** java.security alone, without the canonical-encoding checks above (diagnostic frame J only). */
    static boolean edVerifyJdkOnly(byte[] pk, byte[] msg, byte[] sig) {
        if (pk.length != 32 || sig.length != 64) return false;
        try {
            byte[] c = pk.clone();
            boolean xOdd = (c[31] & 0x80) != 0;
            c[31] &= 0x7F;
            PublicKey key = KeyFactory.getInstance("Ed25519").generatePublic(
                    new EdECPublicKeySpec(NamedParameterSpec.ED25519, new EdECPoint(xOdd, le(c, 0, 32))));
            Signature s = Signature.getInstance("Ed25519");
            s.initVerify(key);
            s.update(msg);
            return s.verify(sig);
        } catch (GeneralSecurityException | RuntimeException e) {
            return false;
        }
    }

    static byte[] node(byte[] a, byte[] b) { return sha256(D_NODE, a, b); }

    static boolean verifyInclusion(long index, long size, byte[] leaf, List<byte[]> proof, byte[] root) {
        if (index < 0 || index >= size) return false;
        long fn = index, sn = size - 1;
        byte[] r = leaf;
        for (byte[] p : proof) {
            if (sn == 0) return false;
            if ((fn & 1) == 1 || fn == sn) {
                r = node(p, r);
                if ((fn & 1) == 0)
                    while (fn != 0 && (fn & 1) == 0) { fn >>= 1; sn >>= 1; }
            } else r = node(r, p);
            fn >>= 1;
            sn >>= 1;
        }
        return sn == 0 && Arrays.equals(r, root);
    }

    static boolean verifyConsistency(long first, long second, byte[] h1, byte[] h2, List<byte[]> proof) {
        if (first > second) return false;
        if (first == second) return proof.isEmpty() && Arrays.equals(h1, h2);
        if (first == 0) return proof.isEmpty();
        List<byte[]> path = new ArrayList<>(proof);
        if ((first & (first - 1)) == 0) path.add(0, h1);
        if (path.isEmpty()) return false;
        long fn = first - 1, sn = second - 1;
        while ((fn & 1) == 1) { fn >>= 1; sn >>= 1; }
        byte[] fr = path.get(0), sr = path.get(0);
        for (int i = 1; i < path.size(); i++) {
            byte[] c = path.get(i);
            if (sn == 0) return false;
            if ((fn & 1) == 1 || fn == sn) {
                fr = node(c, fr);
                sr = node(c, sr);
                if ((fn & 1) == 0)
                    while (fn != 0 && (fn & 1) == 0) { fn >>= 1; sn >>= 1; }
            } else sr = node(sr, c);
            fn >>= 1;
            sn >>= 1;
        }
        return Arrays.equals(fr, h1) && Arrays.equals(sr, h2) && sn == 0;
    }

    static final String B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

    /** Canonical base64 with padding (RFC 4648 section 3.5); null otherwise. */
    static byte[] b64d(byte[] s, int from, int to) {
        int n = to - from;
        if (n % 4 != 0) return null;
        int pad = 0;
        if (n > 0 && s[to - 1] == '=') pad++;
        if (n > 1 && s[to - 2] == '=') pad++;
        byte[] out = new byte[n / 4 * 3 - pad];
        int o = 0;
        for (int i = from; i < to; i += 4) {
            int v = 0;
            for (int k = 0; k < 4; k++) {
                int c = s[i + k] & 0xFF;
                int d;
                if (c == '=' && i + k >= to - pad) d = 0;
                else {
                    d = c < 128 ? B64.indexOf((char) c) : -1;
                    if (d < 0) return null;
                }
                v = (v << 6) | d;
            }
            boolean last = i + 4 == to;
            if (last && pad == 1 && (v & 0xFF) != 0) return null;
            if (last && pad == 2 && (v & 0xFFFF) != 0) return null;
            if (o < out.length) out[o++] = (byte) (v >> 16);
            if (o < out.length) out[o++] = (byte) (v >> 8);
            if (o < out.length) out[o++] = (byte) v;
        }
        return out;
    }

    static byte[] keyId(byte[] name, int typ, byte[] pk) {
        return Arrays.copyOf(sha256(name, new byte[] {'\n', (byte) typ}, pk), 4);
    }

    static final class Checkpoint {
        byte[] origin, root, text;
        long size;
        List<byte[]> names = new ArrayList<>(), blobs = new ArrayList<>();
    }

    static int find(byte[] s, int from, int to, int ch) {
        for (int i = from; i < to; i++) if (s[i] == ch) return i;
        return -1;
    }

    static Checkpoint parseCheckpoint(byte[] s) {
        if (!utf8(s)) return null;
        int n = s.length, cut = -1;
        for (int i = 0; i + 1 < n; i++) if (s[i] == '\n' && s[i + 1] == '\n') { cut = i; break; }
        if (cut < 0 || s[n - 1] != '\n') return null;
        Checkpoint cp = new Checkpoint();
        cp.text = Arrays.copyOf(s, cut + 1);
        int a = find(s, 0, cut, '\n');
        if (a <= 0) return null;                             // needs three lines, the first non-empty
        int b = find(s, a + 1, cut, '\n');
        if (b < 0 || find(s, b + 1, cut, '\n') >= 0) return null;
        cp.origin = Arrays.copyOf(s, a);
        int dl = b - a - 1;
        if (dl < 1 || dl > 18 || (dl > 1 && s[a + 1] == '0')) return null;
        long size = 0;
        for (int i = a + 1; i < b; i++) {
            if (s[i] < '0' || s[i] > '9') return null;
            size = size * 10 + (s[i] - '0');
        }
        cp.size = size;
        cp.root = b64d(s, b + 1, cut);
        if (cp.root == null || cp.root.length != 32) return null;
        int i = cut + 2;
        if (i >= n) return null;                             // no signature line
        while (i < n) {
            int e = find(s, i, n, '\n');
            if (e - i < 4 || (s[i] & 0xFF) != 0xE2 || (s[i + 1] & 0xFF) != 0x80 || (s[i + 2] & 0xFF) != 0x94 || s[i + 3] != ' ')
                return null;
            int sp = find(s, i + 4, e, ' ');
            if (sp < 0 || sp == i + 4 || find(s, sp + 1, e, ' ') >= 0) return null;
            byte[] blob = b64d(s, sp + 1, e);
            if (blob == null || blob.length < 5) return null;
            byte[] name = Arrays.copyOfRange(s, i + 4, sp);
            for (int k = 0; k < cp.names.size(); k++)
                if (Arrays.equals(cp.names.get(k), name) && Arrays.equals(Arrays.copyOf(cp.blobs.get(k), 4), Arrays.copyOf(blob, 4)))
                    return null;
            cp.names.add(name);
            cp.blobs.add(blob);
            i = e + 1;
        }
        return cp;
    }

    static byte[] cat(byte[]... parts) {
        int n = 0;
        for (byte[] p : parts) n += p.length;
        byte[] out = new byte[n];
        int o = 0;
        for (byte[] p : parts) { System.arraycopy(p, 0, out, o, p.length); o += p.length; }
        return out;
    }

    static final byte[] SIGN_CONTEXT = "u3/manifest/v2\n".getBytes(StandardCharsets.US_ASCII);

    /** Check an epoch bundle against the trust anchors; pinSize &lt; 0: no earlier checkpoint is pinned. */
    static Result verifyBundle(byte[] trustBytes, byte[] bundle, long pinSize, byte[] pinRoot) {
        Trust t;
        try {
            t = decTrust(trustBytes);
        } catch (Bad e) {
            return new Result(R_TRUST);
        }
        byte[] man, sig, checkpoint = null;
        long index = 0, oldSize = 0;
        boolean hasTr, hasCons = false;
        List<byte[]> incl = new ArrayList<>(), cons = new ArrayList<>();
        try {
            Rd r = new Rd(bundle);
            if (r.u8() != 'C' || r.u8() != 'H' || r.u8() != 'B' || r.u8() != '2') throw new Bad("bundle magic");
            man = r.bytes();
            sig = r.take(64);
            int f = r.u8();
            if (f > 1) throw new Bad("flag");
            hasTr = f == 1;
            if (hasTr) {
                checkpoint = r.bytes();
                index = r.uv();
                for (int k = r.u8(); k > 0; k--) incl.add(r.take(32));
                int c = r.u8();
                if (c > 1) throw new Bad("flag");
                hasCons = c == 1;
                if (hasCons) {
                    oldSize = r.uv();
                    for (int k = r.u8(); k > 0; k--) cons.add(r.take(32));
                }
            }
            r.end();
        } catch (Bad e) {
            return new Result(R_BUNDLE_PARSE);
        }
        if (!edVerify(t.publisher, cat(SIGN_CONTEXT, man), sig)) return new Result(R_SIG);
        Epoch ep = new Epoch();
        try {
            Manifest m = ep.man = decManifest(man);
            if (m.rootPageBytes != null) {
                if (!Arrays.equals(pageHash(m.rootPageBytes), m.root.child)) throw new Bad("root page");
                m.rootPage = decPage(m.rootPageBytes);
                m.rootPage.hash = m.root.child;
                if (m.rootPage.kind != m.root.kind) throw new Bad("root page kind");
            }
        } catch (Bad e) {
            return new Result(R_MANIFEST);
        }
        if (t.log) {
            if (!hasTr) return new Result(R_TRANSPARENCY_MISSING);
            Checkpoint cp = parseCheckpoint(checkpoint);
            if (cp == null || !Arrays.equals(cp.origin, t.origin)) return new Result(R_CHECKPOINT);
            byte[] lid = keyId(t.origin, 1, t.logPk);
            boolean logOk = false;
            for (int k = 0; k < cp.names.size() && !logOk; k++) {
                byte[] b = cp.blobs.get(k);
                logOk = Arrays.equals(cp.names.get(k), t.origin) && Arrays.equals(Arrays.copyOf(b, 4), lid) && b.length == 68
                        && edVerify(t.logPk, cp.text, Arrays.copyOfRange(b, 4, 68));
            }
            if (!logOk) return new Result(R_CHECKPOINT);
            int good = 0;
            for (int w = 0; w < t.witNames.length; w++) {
                boolean dup = false;
                for (int v = 0; v < w; v++)
                    dup |= Arrays.equals(t.witNames[v], t.witNames[w]) && Arrays.equals(t.witPks[v], t.witPks[w]);
                if (dup) continue;
                byte[] wid = keyId(t.witNames[w], 4, t.witPks[w]);
                for (int k = 0; k < cp.names.size(); k++) {
                    byte[] b = cp.blobs.get(k);
                    if (Arrays.equals(cp.names.get(k), t.witNames[w]) && Arrays.equals(Arrays.copyOf(b, 4), wid) && b.length == 76) {
                        BigInteger ts = new BigInteger(1, Arrays.copyOfRange(b, 4, 12));
                        byte[] msg = cat(("cosignature/v1\ntime " + ts + "\n").getBytes(StandardCharsets.US_ASCII), cp.text);
                        if (edVerify(t.witPks[w], msg, Arrays.copyOfRange(b, 12, 76))) good++;
                        break;
                    }
                }
            }
            if (good < t.threshold) return new Result(R_WITNESS);
            if (!verifyInclusion(index, cp.size, sha256(D_LEAF, man), incl, cp.root)) return new Result(R_INCLUSION);
            if (pinSize >= 0) {
                if (!hasCons || oldSize != pinSize || !verifyConsistency(pinSize, cp.size, pinRoot, cp.root, cons))
                    return new Result(R_CONSISTENCY);
            }
            ep.pinSize = cp.size;
            ep.pinRoot = cp.root;
        }
        Result res = new Result(OK);
        res.epoch = ep;
        return res;
    }

    // ------------------------------------------------------------------ the raw request and the derived bags
    static final class Request {
        HashMap<ByteBuffer, Val[]> attrs = new HashMap<>();
        HashMap<ByteBuffer, byte[][]> parents = new HashMap<>();

        Val[] get(byte[] name) {
            Val[] v = attrs.get(ByteBuffer.wrap(name));
            return v == null ? NOVALS : v;
        }
    }

    static final Val[] NOVALS = new Val[0];

    static Request decRequest(byte[] data) throws Bad {
        Rd r = new Rd(data);
        if (r.u8() != 'C' || r.u8() != 'H' || r.u8() != 'R' || r.u8() != '2') throw new Bad("request magic");
        Request q = new Request();
        byte[] last = null;
        for (int n = r.count(2); n > 0; n--) {
            byte[] name = r.str();
            if (last != null && Arrays.compareUnsigned(name, last) <= 0) throw new Bad("attribute order");
            last = name;
            q.attrs.put(ByteBuffer.wrap(name), decValues(r));
        }
        last = null;
        for (int n = r.count(2); n > 0; n--) {
            byte[] u = r.str();
            if (last != null && Arrays.compareUnsigned(u, last) <= 0) throw new Bad("entity order");
            last = u;
            byte[][] ps = new byte[r.count(1)][];
            for (int i = 0; i < ps.length; i++) ps[i] = r.str();
            q.parents.put(ByteBuffer.wrap(u), ps);
        }
        r.end();
        return q;
    }

    static final byte[][] VARS = {"principal".getBytes(StandardCharsets.US_ASCII), "action".getBytes(StandardCharsets.US_ASCII),
            "resource".getBytes(StandardCharsets.US_ASCII)};

    static byte[] asciiLower(byte[] s) throws Unsupported {
        byte[] o = s.clone();
        for (int i = 0; i < o.length; i++) {
            if (o[i] < 0) throw new Unsupported();
            if (o[i] >= 'A' && o[i] <= 'Z') o[i] += 32;
        }
        return o;
    }

    static byte[] boolLower(byte[] s) {
        byte[] o = s.clone();
        for (int i = 0; i < o.length; i++) if (o[i] >= 'A' && o[i] <= 'Z') o[i] += 32;
        return o;
    }

    static void closure(List<Val> out, byte[] x) {
        out.add(Val.str(cat(new byte[] {'='}, x)));
        for (int i = 0; i <= x.length; i++)
            if (i == x.length || (x[i] & 0xC0) != 0x80) {       // every prefix that ends on a character boundary
                byte[] t = new byte[i + 1];
                t[0] = '^';
                System.arraycopy(x, 0, t, 1, i);
                out.add(Val.str(t));
            }
    }

    static byte[][] strs(Val[] bag) throws Unsupported {
        byte[][] o = new byte[bag.length][];
        for (int i = 0; i < bag.length; i++) {
            if (bag[i].tag != 1) throw new Unsupported();
            o[i] = bag[i].s;
        }
        return o;
    }

    static int[] cps(byte[] s) {
        int[] o = new int[s.length];
        int n = 0, i = 0;
        while (i < s.length) {
            int c = s[i] & 0xFF, k = c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
            int v = k == 1 ? c : c & (0xFF >> (k + 1));
            for (int j = 1; j < k; j++) v = (v << 6) | (s[i + j] & 0x3F);
            o[n++] = v;
            i += k;
        }
        return Arrays.copyOf(o, n);
    }

    static final int ONE = -1, RUN = -2;

    /** Pattern tokens -> code points with ONE ('?') and RUN ('*') marks; null: unresolved variable. */
    static int[] expand(Tok[] toks, Request q) throws Unsupported {
        int[] out = new int[16];
        int n = 0;
        for (Tok t : toks) {
            int[] add;
            if (t.var) {
                Val[] b = q.get(t.text);
                Val v;
                if (b.length == 1) v = b[0];
                else if (t.hasDefault && b.length == 0) v = Val.str(t.dflt);
                else return null;
                if (v.tag != 1) throw new Unsupported();
                add = cps(v.s);
            } else {
                add = cps(t.text);
                if (t.wild) for (int i = 0; i < add.length; i++) add[i] = add[i] == '*' ? RUN : add[i] == '?' ? ONE : add[i];
            }
            if (n + add.length > out.length) out = Arrays.copyOf(out, Math.max(out.length * 2, n + add.length));
            System.arraycopy(add, 0, out, n, add.length);
            n += add.length;
        }
        return Arrays.copyOf(out, n);
    }

    static int lowerCp(int c) throws Unsupported {
        if (c >= 0x80) throw new Unsupported();
        return c >= 'A' && c <= 'Z' ? c + 32 : c;
    }

    static boolean glob(int[] items, byte[] xb, boolean fold) throws Unsupported {
        if (items == null) return false;
        int[] x = cps(xb);
        if (fold) {
            for (int i = 0; i < x.length; i++) x[i] = lowerCp(x[i]);
            items = items.clone();
            for (int i = 0; i < items.length; i++) if (items[i] >= 0) items[i] = lowerCp(items[i]);
        }
        int i = 0, j = 0, star = -1, mark = 0;
        while (j < x.length) {
            if (i < items.length && (items[i] == ONE || items[i] == x[j])) { i++; j++; }
            else if (i < items.length && items[i] == RUN) { star = i; mark = j; i++; }
            else if (star >= 0) { i = star + 1; mark++; j = mark; }
            else return false;
        }
        while (i < items.length && items[i] == RUN) i++;
        return i == items.length;
    }

    /** The strict decimal grammar of WIRE_SPEC.md; null when the text is not a number. */
    static Double num(byte[] s) {
        int i = 0, n = s.length;
        if (i < n && (s[i] == '+' || s[i] == '-')) i++;
        int d1 = 0, d2 = 0;
        while (i < n && s[i] >= '0' && s[i] <= '9') { i++; d1++; }
        if (i < n && s[i] == '.') {
            i++;
            while (i < n && s[i] >= '0' && s[i] <= '9') { i++; d2++; }
        }
        if (d1 == 0 && d2 == 0) return null;
        if (i < n && (s[i] == 'e' || s[i] == 'E')) {
            i++;
            if (i < n && (s[i] == '+' || s[i] == '-')) i++;
            int d3 = 0;
            while (i < n && s[i] >= '0' && s[i] <= '9') { i++; d3++; }
            if (d3 == 0) return null;
        }
        if (i != n) return null;
        return Double.parseDouble(new String(s, StandardCharsets.US_ASCII));
    }

    static boolean elem(KeyEntry e, int vi, byte[] x, Request q) throws Unsupported {
        switch (e.op) {
            case 1: case 3:
                return glob(expand(e.pats[vi], q), x, false);
            case 2:
                return glob(expand(e.pats[vi], q), x, true);
            case 4: {
                Tok[][] parts = e.arns[vi];
                byte[][] xs = new byte[6][];
                int from = 0, k = 0;
                for (; k < 5; k++) {
                    int c = find(x, from, x.length, ':');
                    if (c < 0) break;
                    xs[k] = Arrays.copyOfRange(x, from, c);
                    from = c + 1;
                }
                if (k != 5 || parts.length != 6) return false;
                xs[5] = Arrays.copyOfRange(x, from, x.length);
                for (int i = 0; i < 6; i++) if (!glob(expand(parts[i], q), xs[i], false)) return false;
                return true;
            }
            case 5: {
                byte[] xl = boolLower(x);
                String t = new String(xl, StandardCharsets.ISO_8859_1);
                return (t.equals("true") || t.equals("false")) && Arrays.equals(xl, boolLower(e.vals[vi]));
            }
            default: {
                Double a = num(x), b = num(e.vals[vi]);
                if (a == null || b == null) return false;
                double u = a, v = b;
                switch (e.op) {
                    case 6: return u == v;
                    case 7: return u < v;
                    case 8: return u <= v;
                    case 9: return u > v;
                    default: return u >= v;
                }
            }
        }
    }

    static Val[] flags01(boolean zero, boolean one) {
        List<Val> o = new ArrayList<>(2);
        if (zero) o.add(Val.str(new byte[] {'0'}));
        if (one) o.add(Val.str(new byte[] {'1'}));
        return o.toArray(NOVALS);
    }

    static final char[] HEX = "0123456789abcdef".toCharArray();

    static Val[] derive(KeyEntry e, Request q) throws Unsupported {
        switch (e.kind) {
            case K_RAW:
                return q.get(e.base);
            case K_UNSUP:
                throw new Unsupported();
            case K_PX: {
                List<Val> out = new ArrayList<>();
                for (byte[] x : strs(q.get(e.base))) closure(out, e.fold ? asciiLower(x) : x);
                return out.toArray(NOVALS);
            }
            case K_HPX: {
                List<Val> out = new ArrayList<>();
                for (Val v : q.get(e.base)) {
                    byte[] s;
                    if (v.tag == 1) s = v.s;
                    else if (v.tag == 3) s = Long.toString(v.n).getBytes(StandardCharsets.US_ASCII);
                    else throw new Unsupported();
                    byte[] h = sha256(s), y = new byte[7 + s.length];
                    for (int i = 0; i < 3; i++) { y[2 * i] = (byte) HEX[(h[i] >> 4) & 15]; y[2 * i + 1] = (byte) HEX[h[i] & 15]; }
                    y[6] = '~';
                    System.arraycopy(s, 0, y, 7, s.length);
                    closure(out, y);
                }
                return out.toArray(NOVALS);
            }
            case K_GLOB: {
                byte[][] bag = strs(q.get(e.base));
                if (bag.length == 0) return NOVALS;
                int[] items = expand(e.pat, q);
                boolean z = false, o = false;
                for (byte[] x : bag) { if (glob(items, x, e.fold)) o = true; else z = true; }
                return flags01(z, o);
            }
            case K_ELEM: {
                Val[] raw = q.get(e.base);
                if (e.op == 0) return raw.length > 0 ? flags01(false, true) : NOVALS;
                int nv = e.op >= 1 && e.op <= 3 ? e.pats.length : e.op == 4 ? e.arns.length : e.vals.length;
                boolean z = false, o = false;
                for (byte[] x : strs(raw)) {
                    boolean hit = false;
                    for (int vi = 0; vi < nv && !hit; vi++) hit = elem(e, vi, x, q);
                    if (hit) o = true; else z = true;
                }
                return flags01(z, o);
            }
            default: {
                byte[][] bag = strs(q.get(VARS[e.var]));
                if (e.kind == K_CID) {
                    Val[] o = new Val[bag.length];
                    for (int i = 0; i < o.length; i++) o[i] = Val.str(bag[i]);
                    return o;
                }
                if (e.kind == K_CTYPE) {
                    Val[] o = new Val[bag.length];
                    for (int i = 0; i < o.length; i++) {
                        byte[] u = bag[i];
                        int at = -1;
                        for (int k = 0; k + 2 < u.length; k++) if (u[k] == ':' && u[k + 1] == ':' && u[k + 2] == '"') { at = k; break; }
                        if (at < 0) throw new Unsupported();
                        o[i] = Val.str(Arrays.copyOf(u, at));
                    }
                    return o;
                }
                HashSet<ByteBuffer> seen = new HashSet<>();
                ArrayList<byte[]> todo = new ArrayList<>(Arrays.asList(bag)), all = new ArrayList<>();
                while (!todo.isEmpty()) {
                    byte[] u = todo.remove(todo.size() - 1);
                    if (seen.add(ByteBuffer.wrap(u))) {
                        all.add(u);
                        byte[][] ps = q.parents.get(ByteBuffer.wrap(u));
                        if (ps != null) todo.addAll(Arrays.asList(ps));
                    }
                }
                all.sort(Arrays::compareUnsigned);
                Val[] o = new Val[all.size()];
                for (int i = 0; i < o.length; i++) o[i] = Val.str(all.get(i));
                return o;
            }
        }
    }

    static byte[][] bagKey(Val[] bag) {
        byte[][] o = new byte[bag.length][];
        for (int i = 0; i < bag.length; i++) {
            Out w = new Out();
            encValue(w, bag[i]);
            o[i] = w.done();
        }
        Arrays.sort(o, Arrays::compareUnsigned);
        return o;
    }

    // ------------------------------------------------------------------ cuts: the abstract value V(C)
    static final class Info {
        int tvs, vT, vset, states;
    }

    static final class Cut {
        final Slot root;
        final Function<ByteBuffer, Page> lookup;         // an opened page by hash
        final HashSet<ByteBuffer> opened = new HashSet<>();
        final HashMap<Integer, Val[]> known = new HashMap<>();
        final IdentityHashMap<Page, Info> memo = new IdentityHashMap<>();

        Cut(Slot root, Function<ByteBuffer, Page> lookup) { this.root = root; this.lookup = lookup; }

        Page page(Slot s) { return opened.contains(s.hk) ? lookup.apply(s.hk) : null; }

        int aset(Atom a) throws IllTyped {
            for (int k : a.keys)
                if (!known.containsKey(k)) return (a.kind == A_CMP1 || a.kind == A_BOOL1 || a.mbp != 0) ? (T | F | U) : (T | F);
            Val[] b = known.get(a.keys[0]);
            Val[] c = a.consts;
            if (a.kind == A_ANY) {
                Val[] b1 = known.get(a.keys[1]);
                if ((b.length == 0 && (a.mbp & 1) != 0) || (b1.length == 0 && (a.mbp & 2) != 0)) return U;
                for (Val x : b) for (Val y : b1) if (pred(a.fn, x, y)) return T;
                return F;
            }
            if (a.kind == A_CMP1 || a.kind == A_BOOL1) {
                if (b.length != 1) return U;
                if (a.kind == A_BOOL1) return (b[0].tag == 2 && b[0].n == 1) ? T : F;
                return (a.cf == 1 ? pred(a.fn, c[0], b[0]) : pred(a.fn, b[0], c[0])) ? T : F;
            }
            if (b.length == 0) return (a.mbp & 1) != 0 ? U : F;
            if (a.kind == A_MATCH) {
                for (Val x : b) if (pred(a.fn, c[0], x)) return T;
                return F;
            }
            if (a.kind == A_ISIN) {
                for (Val x : b) if (veq(c[0], x)) return T;
                return F;
            }
            for (Val x : b) for (Val y : c) if (veq(x, y)) return T;
            return F;
        }

        int fset(Form f) throws IllTyped {
            if (f == null || f.tag == 0) return T;
            if (f.tag == 1) return aset(f.a);
            if (f.tag == 2) {
                int s = fset(f.parts[0]);
                return ((s & T) != 0 ? F : 0) | ((s & F) != 0 ? T : 0) | (s & U);
            }
            boolean and = f.tag == 3;
            int acc = and ? T : F, stop = and ? F : T;
            for (Form p : f.parts) {
                int s = fset(p), nx = 0;
                for (int a = 1; a <= 4; a <<= 1)
                    if ((acc & a) != 0)
                        for (int b = 1; b <= 4; b <<= 1)
                            if ((s & b) != 0) {
                                if (and) nx |= (a == F || b == F) ? F : (a == U || b == U) ? U : T;
                                else nx |= (a == T || b == T) ? T : (a == U || b == U) ? U : F;
                            }
                acc = nx;
                if (acc == stop) break;
            }
            return acc;
        }

        boolean violated(Con[] cons) {
            for (Con c : cons) {
                Val[] b = known.get(c.key);
                if (b == null || b.length == 0) continue;
                boolean meet = false;
                for (Val x : b) {
                    for (Val y : c.vals) if (veq(x, y)) { meet = true; break; }
                    if (meet) break;
                }
                if (!meet) return true;
            }
            return false;
        }

        /** 0 ok, 1 indeterminate, 2 a key is still needed (rule F5 for the own expressions of effect d). */
        int f5Status(Page pg, int d) {
            boolean need = false;
            for (ObExpr o : pg.obs) {
                if (o.eff != d) continue;
                for (Assign a : o.assigns) {
                    if (a.xk == 0 || (a.xk == 1 && a.flag == 0)) continue;
                    Val[] b = known.get(a.key);
                    if (b == null) need = true;
                    else if ((a.xk == 1 && b.length == 0) || (a.xk == 2 && b.length != 1)) return 1;
                }
            }
            return need ? 2 : 0;
        }

        int f5(Page pg, int vT) {
            if (pg.obs.length == 0) return vT;
            int out = vT;
            for (int d = P; d <= D; d++)
                if (((vT >> d) & 1) != 0) {
                    int st = f5Status(pg, d);
                    if (st == 1) out = (out & ~(1 << d)) | (1 << PSI[d]);
                    else if (st == 2) out |= 1 << PSI[d];
                }
            return out;
        }

        Info info(Page pg) throws IllTyped {
            Info r = memo.get(pg);
            if (r != null) return r;
            r = new Info();
            int vT = 0;
            if (pg.kind != KR) {
                Alg g = ALG[pg.alg];
                int[] sets = new int[pg.slots.length];
                for (int i = 0; i < sets.length; i++) sets[i] = slotSet(pg.slots[i], g);
                int states = foldSets(g, sets);
                if (pg.kind == KS) {
                    r.states = states;
                    memo.put(pg, r);
                    return r;
                }
                for (int s = 0; s < 14; s++) if (((states >> s) & 1) != 0) vT |= 1 << g.fin[s];
            }
            int tvs = fset(pg.target);
            if (pg.kind == KR) {
                if (pg.cond == null) vT = 1 << pg.effect;
                else {
                    int cvs = fset(pg.cond);
                    if ((cvs & T) != 0) vT |= 1 << pg.effect;
                    if ((cvs & F) != 0) vT |= 1 << NA;
                    if ((cvs & U) != 0) vT |= 1 << PSI[pg.effect];
                }
            }
            vT = f5(pg, vT);
            int vset = 0;
            if ((tvs & T) != 0) vset |= vT;
            if ((tvs & U) != 0) {
                if (pg.kind == KR) vset |= 1 << PSI[pg.effect];
                else for (int v = 0; v < 6; v++) if (((vT >> v) & 1) != 0) vset |= 1 << PSI[v];
            }
            if ((tvs & F) != 0) vset |= 1 << NA;
            r.tvs = tvs;
            r.vT = vT;
            r.vset = vset;
            memo.put(pg, r);
            return r;
        }

        /** Contribution set of a slot to a fold of algorithm g (null: the value set of the root). */
        int slotSet(Slot s, Alg g) throws IllTyped {
            if (violated(s.own)) return 1 << (g == null ? NA : g.unit);
            Page pg = page(s);
            if (s.lift.length > 0 && pg == null && violated(s.lift)) return s.lmask;
            if (pg == null) return s.mask;
            Info in = info(pg);
            if (s.kind == KS) return in.states;
            if (g == null) return in.vset;
            int out = 0;
            if (g.id == OOA) {
                if ((in.tvs & F) != 0) out |= 1 << SN;
                if ((in.tvs & U) != 0) out |= 1 << SE;
                if ((in.tvs & T) != 0) out |= in.vT << 8;
                return out;
            }
            for (int v = 0; v < 6; v++) if (((in.vset >> v) & 1) != 0) out |= 1 << g.gamma[v];
            return out;
        }

        int values() throws IllTyped { return slotSet(root, null); }

        // -------------------------------------------------- obligations and advice (Theorem 7, rule L)
        List<byte[][]> own(Page pg, int d) {
            List<byte[][]> out = new ArrayList<>();
            for (ObExpr o : pg.obs) {
                if (o.eff != d) continue;
                List<byte[][]> pairs = new ArrayList<>();
                for (Assign a : o.assigns) {
                    if (a.xk == 0) { pairs.add(new byte[][] {a.aid, a.text}); continue; }
                    Val[] b = known.get(a.key);
                    if (b == null) return null;
                    for (Val v : b) pairs.add(new byte[][] {a.aid, text(v)});
                }
                pairs.sort((x, y) -> {
                    int c = Arrays.compareUnsigned(x[0], y[0]);
                    return c != 0 ? c : Arrays.compareUnsigned(x[1], y[1]);
                });
                byte[][] ob = new byte[2 + 2 * pairs.size()][];
                ob[0] = new byte[] {(byte) o.kind};
                ob[1] = o.oid;
                for (int i = 0; i < pairs.size(); i++) { ob[2 + 2 * i] = pairs.get(i)[0]; ob[3 + 2 * i] = pairs.get(i)[1]; }
                out.add(ob);
            }
            return out;
        }

        void units(Page pg, List<Slot> out) {
            for (Slot s : pg.slots) {
                if (s.kind == KS) {
                    if (violated(s.own)) continue;
                    Page c = page(s);
                    if (c != null) { units(c, out); continue; }
                }
                out.add(s);
            }
        }

        /** {maybe, sure, any state walk-absorbing, all states walk-absorbing} of unit u for decision d. */
        boolean[] status(Slot u, Alg g, int d, int cd, boolean inj) throws IllTyped {
            int ks = slotSet(u, g);
            boolean any = false, all = true;
            for (int s = 0; s < 14; s++)
                if (((ks >> s) & 1) != 0) { if (g.walkAbs[s]) any = true; else all = false; }
            boolean carrier = ((u.ob >> (d - 1)) & 1) != 0, maybe, sure;
            Page c = u.kind == KS ? null : page(u);
            if (u.kind == KS) {
                maybe = carrier && (g.walkAbs[cd] ? ((ks >> cd) & 1) != 0 : ks != (1 << g.unit));
                sure = false;
            } else if (c != null) {
                int vs = violated(u.own) ? 1 << NA : info(c).vset;
                maybe = carrier && ((vs >> d) & 1) != 0;
                sure = vs == (1 << d);
            } else {
                maybe = carrier && ((ks >> cd) & 1) != 0;
                sure = inj && ks == (1 << cd);
            }
            return new boolean[] {maybe, sure, any, all};
        }

        /** Obligation instances fixed by the cut below slot s for decision d, or null when they are not fixed. */
        List<byte[][]> ob(Slot s, int d, int mode, boolean ruleL) throws IllTyped {
            if (((s.ob >> (d - 1)) & 1) == 0) return new ArrayList<>();
            Page pg = page(s);
            if (pg == null) return null;
            List<byte[][]> out = own(pg, d);
            if (out == null || pg.kind == KR) return out;
            Alg g = ALG[pg.alg];
            boolean first = mode != 2 || pg.ordered;
            int cd = g.id == OOA ? 8 + d : g.gamma[d];
            boolean inj = g.id == OOA;
            if (!inj) {
                int same = 0;
                for (int v = 0; v < 6; v++) if (g.gamma[v] == g.gamma[d]) same++;
                inj = same == 1;
            }
            boolean fc = mode == 3 && pg.rc && (g.id == DO || g.id == PO || g.id == DUP || g.id == PUD) && g.walkAbs[cd];
            List<Slot> us = new ArrayList<>();
            units(pg, us);
            for (int i = 0; i < us.size(); i++) {
                Slot u = us.get(i);
                if (fc && ((u.ob >> (d - 1)) & 1) == 0) continue;
                boolean[] st = status(u, g, d, cd, inj);
                if (!st[0]) {
                    if (first && !fc && st[2]) {
                        if (st[3]) break;
                        if (!ruleL) return null;
                        boolean fixed = true;
                        for (int j = i + 1; j < us.size(); j++) {
                            boolean[] t = status(us.get(j), g, d, cd, inj);
                            if (t[0]) { fixed = false; break; }
                            if (t[2] && t[3]) break;
                        }
                        if (fixed) break;
                        return null;
                    }
                    continue;
                }
                if (u.kind == KS || !st[1]) return null;
                List<byte[][]> sub = ob(u, d, mode, ruleL);
                if (sub == null) return null;
                out.addAll(sub);
                if (fc || (first && st[3])) break;
            }
            return out;
        }
    }

    static byte[] text(Val v) {
        if (v.tag == 1 || v.tag == 5) return v.s;
        if (v.tag == 2) return (v.n == 1 ? "true" : "false").getBytes(StandardCharsets.US_ASCII);
        return Long.toString(v.n).getBytes(StandardCharsets.US_ASCII);
    }

    static int cmpOb(byte[][] a, byte[][] b) {
        for (int i = 0; i < Math.min(a.length, b.length); i++) {
            int c = Arrays.compareUnsigned(a[i], b[i]);
            if (c != 0) return c;
        }
        return Integer.compare(a.length, b.length);
    }

    static byte[] encObs(List<byte[][]> obs) {
        Out o = new Out();
        o.uv(obs.size());
        for (byte[][] ob : obs) {
            o.raw(ob[0]);
            o.bytes(ob[1]);
            o.uv((ob.length - 2) / 2);
            for (int i = 2; i < ob.length; i++) o.bytes(ob[i]);
        }
        return o.done();
    }

    // ------------------------------------------------------------------ certificates
    static final class Cert {
        int decision, obMode;
        List<byte[][]> obs = new ArrayList<>();
        byte[][] pages;
        int[] supKey;
        KeyEntry[] supEntry;
        byte[][] supEntryBytes;
        List<List<byte[]>> supProof = new ArrayList<>();
        Val[][] supBag;
    }

    static Cert decCert(byte[] data) throws Bad {
        Rd r = new Rd(data);
        if (r.u8() != 'C' || r.u8() != 'H' || r.u8() != 'C' || r.u8() != '2') throw new Bad("certificate magic");
        Cert c = new Cert();
        c.decision = r.u8();
        c.obMode = r.u8();
        if (c.decision > 5 || c.obMode > 3) throw new Bad("certificate header");
        for (int n = r.count(3); n > 0; n--) {
            int kind = r.u8();
            byte[] oid = r.str();
            if (kind != 0x4F && kind != 0x41) throw new Bad("obligation kind");
            int np = r.count(2);
            byte[][] ob = new byte[2 + 2 * np][];
            ob[0] = new byte[] {(byte) kind};
            ob[1] = oid;
            for (int i = 0; i < 2 * np; i++) ob[2 + i] = r.str();
            c.obs.add(ob);
        }
        if (c.obMode == 0 && !c.obs.isEmpty()) throw new Bad("obligations in a decision-only certificate");
        c.pages = new byte[r.count(1)][];
        for (int i = 0; i < c.pages.length; i++) c.pages[i] = r.bytes();
        int ns = r.count(2);
        c.supKey = new int[ns];
        c.supEntry = new KeyEntry[ns];
        c.supEntryBytes = new byte[ns][];
        c.supBag = new Val[ns][];
        long last = -1;
        for (int i = 0; i < ns; i++) {
            long k = r.uv();
            int fl = r.u8();
            if (k <= last || fl > 3 || k > Integer.MAX_VALUE) throw new Bad("support");
            last = k;
            c.supKey[i] = (int) k;
            List<byte[]> proof = null;
            if ((fl & 1) != 0) {
                int at = r.i;
                c.supEntry[i] = decKey(r);
                c.supEntryBytes[i] = Arrays.copyOfRange(r.b, at, r.i);
                proof = new ArrayList<>();
                for (int n = r.u8(); n > 0; n--) proof.add(r.take(32));
            }
            c.supProof.add(proof);
            if ((fl & 2) != 0) c.supBag[i] = decValues(r);
        }
        r.end();
        return c;
    }

    /** Check a certificate against a verified epoch and the raw request. */
    static Result verifyCert(Epoch ep, byte[] certBytes, byte[] reqBytes) {
        if (ep == null) return new Result(R_NO_EPOCH);
        Request q;
        try {
            q = decRequest(reqBytes);
        } catch (Bad e) {
            return new Result(R_REQUEST);
        }
        Cert c;
        try {
            c = decCert(certBytes);
        } catch (Bad e) {
            return new Result(R_PARSE);
        }
        Manifest m = ep.man;
        if (m.obMode != 0 && c.obMode != m.obMode) return new Result(R_OBMODE);
        int np = c.pages.length;
        byte[][] hs = new byte[np][];
        for (int i = 0; i < np; i++) {
            hs[i] = pageHash(c.pages[i]);
            if ((i > 0 && Arrays.compareUnsigned(hs[i - 1], hs[i]) >= 0) || (m.rootPage != null && Arrays.equals(hs[i], m.root.child)))
                return new Result(R_PAGE_ORDER);
        }
        HashMap<ByteBuffer, Page> pages = new HashMap<>();
        try {
            for (int i = 0; i < np; i++) {
                Page p = decPage(c.pages[i]);
                p.hash = hs[i];
                pages.put(ByteBuffer.wrap(hs[i]), p);
            }
        } catch (Bad e) {
            return new Result(R_PAGE_PARSE);
        }
        if (m.rootPage != null) pages.put(m.root.hk, m.rootPage);
        HashSet<ByteBuffer> reach = new HashSet<>();
        ArrayList<ByteBuffer> todo = new ArrayList<>();
        todo.add(m.root.hk);
        while (!todo.isEmpty()) {
            ByteBuffer h = todo.remove(todo.size() - 1);
            Page p = pages.get(h);
            if (p != null && reach.add(h)) for (Slot s : p.slots) todo.add(s.hk);
        }
        if (reach.size() != pages.size()) return new Result(R_UNLINKED);
        Page rp = pages.get(m.root.hk);
        if (rp != null && rp.kind != m.root.kind) return new Result(R_KIND);
        for (Page par : pages.values())
            for (Slot s : par.slots) {
                Page ch = pages.get(s.hk);
                if (ch != null && (ch.kind != s.kind || (s.kind == KS && ch.alg != par.alg))) return new Result(R_KIND);
            }
        boolean km = (m.flags & F_KM) != 0;
        int ns = c.supKey.length;
        KeyEntry[] entries = new KeyEntry[ns];
        for (int i = 0; i < ns; i++) {
            int k = c.supKey[i];
            if (k >= m.nkeys) return new Result(R_KEY);
            int xiAt = Arrays.binarySearch(m.xi, k);
            if (km && xiAt < 0) {
                if (c.supEntry[i] == null) return new Result(R_KEY);
                if (!verifyInclusion(k, m.nkeys, sha256(D_KEY, c.supEntryBytes[i]), c.supProof.get(i), m.keysRoot))
                    return new Result(R_KEYPROOF);
                entries[i] = c.supEntry[i];
            } else {
                if (c.supEntry[i] != null) return new Result(R_KEY);
                entries[i] = km ? m.xiEntries[xiAt] : m.keys[k];
            }
        }
        Cut cut = new Cut(m.root, pages::get);
        cut.opened.addAll(reach);
        try {
            for (int i = 0; i < ns; i++) {
                Val[] mine = derive(entries[i], q);
                if (c.supBag[i] != null) {
                    byte[][] a = bagKey(c.supBag[i]), b = bagKey(mine);
                    if (a.length != b.length) return new Result(R_BAG);
                    for (int k = 0; k < a.length; k++) if (!Arrays.equals(a[k], b[k])) return new Result(R_BAG);
                }
                cut.known.put(c.supKey[i], mine);
            }
            for (int i = 0; i < m.xi.length; i++) cut.known.put(m.xi[i], derive(m.xiEntries[i], q));
        } catch (Unsupported e) {
            return new Result(R_UNSUPPORTED);
        }
        int d = c.decision;
        List<byte[][]> obs = new ArrayList<>();
        try {
            if (cut.values() != (1 << d)) return new Result(R_VALUE);
            if (c.obMode != 0) {
                if (d != P && d != D) {
                    if (!c.obs.isEmpty()) return new Result(R_OB_CLAIM);
                } else {
                    obs = cut.ob(m.root, d, c.obMode, (m.flags & F_OBL) != 0);
                    if (obs == null) return new Result(R_OB_OPEN);
                    obs.sort(StandaloneVerifier::cmpOb);
                    if (obs.size() != c.obs.size()) return new Result(R_OB_DIFF);
                    for (int i = 0; i < obs.size(); i++) if (cmpOb(obs.get(i), c.obs.get(i)) != 0) return new Result(R_OB_DIFF);
                }
            }
        } catch (IllTyped e) {
            return new Result(R_ILLTYPED);
        }
        Result res = new Result(OK);
        res.decision = d;
        res.obs = encObs(obs);
        return res;
    }

    static final String[] STATE = {"NA", "P", "D", "IP", "ID", "IDP"};

    static String hex(byte[] b, int n) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < n; i++) sb.append(HEX[(b[i] >> 4) & 15]).append(HEX[b[i] & 15]);
        return sb.toString();
    }

    static String line(Result r) {
        return r.code == OK ? "0 " + STATE[r.decision] + " " + hex(sha256(r.obs), 8) : Integer.toString(r.code);
    }

    // ------------------------------------------------------------------ frames: the test and benchmark streams
    static List<byte[]> records(byte[] data) {
        List<byte[]> out = new ArrayList<>();
        int i = 0;
        while (i + 4 <= data.length) {
            int n = ((data[i] & 0xFF) << 24) | ((data[i + 1] & 0xFF) << 16) | ((data[i + 2] & 0xFF) << 8) | (data[i + 3] & 0xFF);
            out.add(Arrays.copyOfRange(data, i + 4, i + 4 + n));
            i += 4 + n;
        }
        return out;
    }

    static byte[][] parts(byte[] rec) throws Bad {
        Rd r = new Rd(rec);
        r.u8();
        List<byte[]> p = new ArrayList<>();
        while (r.i < r.n) p.add(r.bytes());
        return p.toArray(new byte[0][]);
    }

    /** One verdict line per B / C / F / S frame.  T: trust anchors; P: pin (size as decimal text, root) or clear;
     *  B: bundle (installs the epoch when accepted); C: certificate, request; F: bundle, certificate, request
     *  from scratch; S: Ed25519 public key, message, signature. */
    static void stream(byte[] data, PrintStream out) throws Bad {
        byte[] trust = new byte[0], pinRoot = null;
        long pinSize = -1;
        Epoch ep = null;
        for (byte[] rec : records(data)) {
            byte[][] p = parts(rec);
            switch (rec[0]) {
                case 'T': trust = p[0]; break;
                case 'P':
                    if (p.length == 0) { pinSize = -1; pinRoot = null; }
                    else { pinSize = Long.parseLong(new String(p[0], StandardCharsets.US_ASCII)); pinRoot = p[1]; }
                    break;
                case 'B': {
                    Result r = verifyBundle(trust, p[0], pinSize, pinRoot);
                    ep = r.code == OK ? r.epoch : null;
                    out.println(r.code);
                    break;
                }
                case 'C': out.println(line(verifyCert(ep, p[0], p[1]))); break;
                case 'F': {
                    Result r = verifyBundle(trust, p[0], pinSize, pinRoot);
                    out.println(r.code != OK ? Integer.toString(r.code) : line(verifyCert(r.epoch, p[1], p[2])));
                    break;
                }
                case 'S': out.println(edVerify(p[0], p[1], p[2]) ? "1" : "0"); break;
                case 'J': out.println(edVerifyJdkOnly(p[0], p[1], p[2]) ? "1" : "0"); break;
                default: throw new Bad("frame kind");
            }
        }
    }

    /** Times every C and F frame `reps` times after `warm` warm-up passes; prints one JSON line. */
    static void bench(byte[] data, int warm, int reps, PrintStream out) throws Bad {
        List<byte[]> recs = records(data);
        byte[] trust = new byte[0];
        Epoch ep = null;
        List<byte[][]> cs = new ArrayList<>(), fs = new ArrayList<>();
        for (byte[] rec : recs) {
            byte[][] p = parts(rec);
            if (rec[0] == 'T') trust = p[0];
            else if (rec[0] == 'B') ep = verifyBundle(trust, p[0], -1, null).epoch;
            else if (rec[0] == 'C') cs.add(p);
            else if (rec[0] == 'F') fs.add(p);
        }
        long sink = 0;
        long[] tc = new long[cs.size() * reps], tf = new long[fs.size() * reps], tb = new long[fs.size() * reps];
        for (int pass = -warm; pass < reps; pass++) {
            for (int i = 0; i < cs.size(); i++) {
                long t0 = System.nanoTime();
                Result r = verifyCert(ep, cs.get(i)[0], cs.get(i)[1]);
                long t1 = System.nanoTime();
                sink += r.code;
                if (pass >= 0) tc[pass * cs.size() + i] = t1 - t0;
            }
            for (int i = 0; i < fs.size(); i++) {
                byte[][] p = fs.get(i);
                long t0 = System.nanoTime();
                Result b = verifyBundle(trust, p[0], -1, null);
                long t1 = System.nanoTime();
                Result r = b.code == OK ? verifyCert(b.epoch, p[1], p[2]) : b;
                long t2 = System.nanoTime();
                sink += r.code;
                if (pass >= 0) { tf[pass * fs.size() + i] = t2 - t0; tb[pass * fs.size() + i] = t1 - t0; }
            }
        }
        out.println("{\"impl\":\"java\",\"errors\":" + sink + ",\"cached_ns\":" + stats(tc) + ",\"full_ns\":" + stats(tf)
                + ",\"bundle_ns\":" + stats(tb) + "}");
    }

    static String stats(long[] t) {
        if (t.length == 0) return "null";
        long[] s = t.clone();
        Arrays.sort(s);
        double sum = 0;
        for (long v : s) sum += v;
        return "{\"n\":" + s.length + ",\"p50\":" + s[rank(s.length, 50)] + ",\"p95\":" + s[rank(s.length, 95)] + ",\"p99\":"
                + s[rank(s.length, 99)] + ",\"mean\":" + Math.round(sum / s.length) + ",\"min\":" + s[0] + ",\"max\":" + s[s.length - 1] + "}";
    }

    static int rank(int n, int p) {
        return Math.min(n - 1, Math.max(0, (int) ((p * (long) n + 99) / 100) - 1));
    }

    public static void main(String[] args) throws IOException, Bad {
        PrintStream out = new PrintStream(new BufferedOutputStream(System.out, 1 << 16), false, "UTF-8");
        if (args.length >= 2 && args[0].equals("stream")) stream(Files.readAllBytes(Paths.get(args[1])), out);
        else if (args.length >= 4 && args[0].equals("bench"))
            bench(Files.readAllBytes(Paths.get(args[1])), Integer.parseInt(args[2]), Integer.parseInt(args[3]), out);
        else {
            out.println("usage: StandaloneVerifier stream <frames> | bench <frames> <warm-up passes> <timed passes>");
            out.flush();
            System.exit(2);
        }
        out.flush();
    }
}
