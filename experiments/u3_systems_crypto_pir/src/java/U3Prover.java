import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.TreeSet;
import java.util.concurrent.ConcurrentHashMap;

/**
 * Cert-Hier provers over a page source (not part of the trusted base: whatever a prover
 * outputs is checked by StandaloneVerifier).  A port of u1_search.py:
 *   B0  exhaustive baseline, one batch per index level;
 *   S0  Select of the paper;  S1  constraint-first;  S1D  S1 with a decision-first root;
 *   S1H S1 or S1D as the manifest flag says;  S2  one batch per round (the ambiguous frontier).
 * Reading a key costs nothing here: the enforcement point derives every bag from its own raw
 * request (StandaloneVerifier.derive).  A round trip is one batch of pages.
 */
final class U3Prover {
    private U3Prover() { }

    /** Pages by hash, one call = one round trip.  A missing page is null. */
    interface Source {
        byte[][] fetch(List<byte[]> hashes) throws IOException;
    }

    /** A store on disk: pages.bin (h32 + page per record), bundles, trust anchors, requests. */
    static final class Store implements Source {
        final String name;
        final Path dir;
        final Map<ByteBuffer, byte[]> raw = new ConcurrentHashMap<>();      // pages are only ever added
        final ConcurrentHashMap<ByteBuffer, StandaloneVerifier.Page> parsed = new ConcurrentHashMap<>();
        final HashMap<String, byte[]> files = new HashMap<>();
        long pageBytes;
        int maxPage;

        Store(Path dir) throws IOException {
            this.dir = dir;
            this.name = dir.getFileName().toString();
            for (byte[] rec : StandaloneVerifier.records(Files.readAllBytes(dir.resolve("pages.bin")))) {
                byte[] pg = Arrays.copyOfRange(rec, 32, rec.length);
                raw.put(ByteBuffer.wrap(Arrays.copyOf(rec, 32)), pg);
                pageBytes += pg.length;
                maxPage = Math.max(maxPage, pg.length);
            }
        }

        byte[] file(String f) throws IOException {
            byte[] b = files.get(f);
            if (b == null) {
                b = Files.readAllBytes(dir.resolve(f));
                synchronized (files) { files.put(f, b); }
            }
            return b;
        }

        /** requests.bin: [decision byte + raw request]. */
        List<byte[]> requests() throws IOException {
            return StandaloneVerifier.records(file("requests.bin"));
        }

        @Override
        public byte[][] fetch(List<byte[]> hashes) {
            byte[][] out = new byte[hashes.size()][];
            for (int i = 0; i < out.length; i++) out[i] = raw.get(ByteBuffer.wrap(hashes.get(i)));
            return out;
        }

        StandaloneVerifier.Page page(ByteBuffer h) {
            StandaloneVerifier.Page p = parsed.get(h);
            if (p == null) {
                byte[] b = raw.get(h);
                if (b == null) return null;
                try {
                    p = StandaloneVerifier.decPage(b);
                } catch (StandaloneVerifier.Bad e) {
                    throw new IllegalStateException("store page does not parse", e);
                }
                parsed.put(h, p);
            }
            return p;
        }
    }

    static final class Outcome {
        int decision = -1, rounds, pages, keysRead, fallbackSteps;
        long pageBytesFetched;
        byte[] cert;
        boolean failed;
        String why;
    }

    static final class Act {
        final StandaloneVerifier.Slot slot;      // open this slot, or
        final int key;                            // read this key (slot == null)

        Act(StandaloneVerifier.Slot s, int k) { slot = s; key = k; }
    }

    static final int[] RANK_DO = {0, 3, 5, 1, 2, 4}, RANK_PO = {0, 5, 3, 2, 1, 4};

    static int rank(StandaloneVerifier.Alg g, int s) {
        switch (g.id) {
            case StandaloneVerifier.DO: case StandaloneVerifier.PUD: return RANK_DO[s];
            case StandaloneVerifier.PO: case StandaloneVerifier.DUP: return RANK_PO[s];
            case StandaloneVerifier.OOA: return s == StandaloneVerifier.SN ? 0 : s == StandaloneVerifier.SE ? 2 : 1;
            case StandaloneVerifier.FA: return s == StandaloneVerifier.NA ? 0 : 1;
            default: {
                int[][] chains = {{0, 3, 1, 5, 2}, {0, 4, 2, 5, 1}, {0, 1, 2}, {0, 5, 2, 1}};
                int[] c = chains[g.id - 6];
                for (int i = 0; i < c.length; i++) if (c[i] == s) return i;
                return 0;
            }
        }
    }

    /** One request against one epoch. */
    static final class Run {
        final StandaloneVerifier.Manifest m;
        final StandaloneVerifier.Request q;
        final Source src;
        final StandaloneVerifier.Cut cut;
        final HashMap<ByteBuffer, StandaloneVerifier.Page> got = new HashMap<>();
        final HashMap<ByteBuffer, byte[]> bytes = new HashMap<>();
        final TreeSet<Integer> read = new TreeSet<>();
        final Store local;                        // non-null: pages come parsed from a local store
        final Outcome out = new Outcome();
        final HashSet<Integer> xi = new HashSet<>();

        Run(StandaloneVerifier.Epoch ep, StandaloneVerifier.Request q, Source src) throws StandaloneVerifier.Unsupported {
            this.m = ep.man;
            this.q = q;
            this.src = src;
            this.local = src instanceof Store ? (Store) src : null;
            this.cut = new StandaloneVerifier.Cut(m.root, got::get);
            for (int i = 0; i < m.xi.length; i++) {
                cut.known.put(m.xi[i], StandaloneVerifier.derive(m.xiEntries[i], q));
                xi.add(m.xi[i]);
            }
            if (m.rootPage != null) {                    // root_inline: the root page came with the manifest
                got.put(m.root.hk, m.rootPage);
                cut.opened.add(m.root.hk);
            }
        }

        boolean known(int k) { return cut.known.containsKey(k); }

        void readKey(int k) throws StandaloneVerifier.Unsupported {
            if (known(k)) return;
            if (m.keys == null) throw new StandaloneVerifier.Unsupported();   // Merkle key table: one-shot only
            cut.known.put(k, StandaloneVerifier.derive(m.keys[k], q));
            cut.memo.clear();
            read.add(k);
        }

        /** One round trip for a batch of slots. */
        void open(List<StandaloneVerifier.Slot> slots) throws IOException {
            List<byte[]> hs = new ArrayList<>();
            List<StandaloneVerifier.Slot> need = new ArrayList<>();
            HashSet<ByteBuffer> seen = new HashSet<>();
            for (StandaloneVerifier.Slot s : slots)
                if (!cut.opened.contains(s.hk) && seen.add(s.hk)) { hs.add(s.child); need.add(s); }
            if (need.isEmpty()) return;
            out.rounds++;
            if (local != null) {
                for (StandaloneVerifier.Slot s : need) {
                    StandaloneVerifier.Page p = local.page(s.hk);
                    if (p == null) throw new IOException("page missing in the store");
                    byte[] b = local.raw.get(s.hk);
                    got.put(s.hk, p);
                    bytes.put(s.hk, b);
                    out.pageBytesFetched += b.length;
                    cut.opened.add(s.hk);
                }
            } else {
                byte[][] pages = src.fetch(hs);
                for (int i = 0; i < need.size(); i++) {
                    byte[] b = pages[i];
                    if (b == null || !Arrays.equals(StandaloneVerifier.pageHash(b), need.get(i).child))
                        throw new IOException("the store returned a page that does not match its hash");
                    StandaloneVerifier.Page p;
                    try {
                        p = StandaloneVerifier.decPage(b);
                    } catch (StandaloneVerifier.Bad e) {
                        throw new IOException("the store returned a malformed page");
                    }
                    if (p.kind != need.get(i).kind) throw new IOException("page kind differs from its header");
                    got.put(need.get(i).hk, p);
                    bytes.put(need.get(i).hk, b);
                    out.pageBytesFetched += b.length;
                    cut.opened.add(need.get(i).hk);
                }
            }
            out.pages += need.size();
            cut.memo.clear();
        }

        void doAct(Act a) throws IOException, StandaloneVerifier.Unsupported {
            if (a.slot != null) open(List.of(a.slot)); else readKey(a.key);
        }

        // -------------------------------------------------- Select (u1_search.select and helpers)
        int nextKey(StandaloneVerifier.Form f) throws StandaloneVerifier.IllTyped {
            if (f == null || f.tag == 0) return -1;
            if (f.tag == 1) {
                for (int k : f.a.keys) if (!known(k)) return k;
                return -1;
            }
            if (f.tag == 2) return nextKey(f.parts[0]);
            if (Integer.bitCount(cut.fset(f)) == 1) return -1;
            for (StandaloneVerifier.Form p : f.parts)
                if (Integer.bitCount(cut.fset(p)) > 1) {
                    int k = nextKey(p);
                    if (k >= 0) return k;
                }
            return -1;
        }

        int f5Key(StandaloneVerifier.Page pg) {
            for (int d = StandaloneVerifier.P; d <= StandaloneVerifier.D; d++) {
                int need = -1;
                boolean indet = false;
                for (StandaloneVerifier.ObExpr o : pg.obs) {
                    if (o.eff != d || indet) continue;
                    for (StandaloneVerifier.Assign a : o.assigns) {
                        if (a.xk == 0 || (a.xk == 1 && a.flag == 0)) continue;
                        StandaloneVerifier.Val[] b = cut.known.get(a.key);
                        if (b == null) { if (need < 0) need = a.key; }
                        else if ((a.xk == 1 && b.length == 0) || (a.xk == 2 && b.length != 1)) { indet = true; break; }
                    }
                }
                if (!indet && need >= 0) return need;
            }
            return -1;
        }

        int pick(StandaloneVerifier.Alg g, int[] sets) {
            if (g.id == StandaloneVerifier.FA) {
                for (int i = 0; i < sets.length; i++)
                    if (sets[i] != 1) return Integer.bitCount(sets[i]) > 1 ? i : -1;
                return -1;
            }
            int best = -1, bestRank = -1;
            for (int i = 0; i < sets.length; i++) {
                if (Integer.bitCount(sets[i]) <= 1) continue;
                if (g.id == StandaloneVerifier.OOA) return i;
                int r = 0;
                for (int s = 0; s < 14; s++) if (((sets[i] >> s) & 1) != 0) r = Math.max(r, rank(g, s));
                if (r > bestRank) { bestRank = r; best = i; }
            }
            return best;
        }

        static int ruleValues(int cvs, boolean hasCond, int effect, int t) {
            if (t == StandaloneVerifier.F) return 1 << StandaloneVerifier.NA;
            if (t == StandaloneVerifier.U) return 1 << StandaloneVerifier.PSI[effect];
            if (!hasCond) return 1 << effect;
            int v = 0;
            if ((cvs & StandaloneVerifier.T) != 0) v |= 1 << effect;
            if ((cvs & StandaloneVerifier.F) != 0) v |= 1 << StandaloneVerifier.NA;
            if ((cvs & StandaloneVerifier.U) != 0) v |= 1 << StandaloneVerifier.PSI[effect];
            return v;
        }

        static int table7(int cset, int t) {
            if (t == StandaloneVerifier.F) return 1 << StandaloneVerifier.NA;
            if (t == StandaloneVerifier.T) return cset;
            int v = 0;
            for (int c = 0; c < 6; c++) if (((cset >> c) & 1) != 0) v |= 1 << StandaloneVerifier.PSI[c];
            return v;
        }

        static boolean differs(int tvs, java.util.function.IntUnaryOperator f) {
            int first = -1;
            for (int t = 1; t <= 4; t <<= 1)
                if ((tvs & t) != 0) {
                    int v = f.applyAsInt(t);
                    if (first == -1) first = v; else if (v != first) return true;
                }
            return false;
        }

        Act select(StandaloneVerifier.Slot s, StandaloneVerifier.Alg palg) throws StandaloneVerifier.IllTyped {
            StandaloneVerifier.Page pg = cut.page(s);
            if (pg == null) return new Act(s, -1);
            if (pg.kind == StandaloneVerifier.KR) {
                int k = -1;
                int tvs = cut.fset(pg.target);
                if (Integer.bitCount(tvs) > 1) {
                    int cvs = pg.cond == null ? 0 : cut.fset(pg.cond);
                    boolean hc = pg.cond != null;
                    if (differs(tvs, t -> ruleValues(cvs, hc, pg.effect, t))) k = nextKey(pg.target);
                }
                if (k < 0) k = nextKey(pg.cond);
                if (k < 0) k = f5Key(pg);
                if (k < 0) k = nextKey(pg.target);
                return k < 0 ? null : new Act(null, k);
            }
            StandaloneVerifier.Alg g = StandaloneVerifier.ALG[pg.alg];
            int[] sets = new int[pg.slots.length];
            for (int i = 0; i < sets.length; i++) sets[i] = cut.slotSet(pg.slots[i], g);
            if (pg.kind == StandaloneVerifier.KP) {
                int tvs = cut.fset(pg.target);
                if (Integer.bitCount(tvs) > 1) {
                    int k = -1;
                    if (palg != null && palg.id == StandaloneVerifier.OOA) k = nextKey(pg.target);
                    else {
                        int states = StandaloneVerifier.foldSets(g, sets), cs = 0;
                        for (int x = 0; x < 14; x++) if (((states >> x) & 1) != 0) cs |= 1 << g.fin[x];
                        final int cset = cs;
                        if (differs(tvs, t -> table7(cset, t))) k = nextKey(pg.target);
                    }
                    if (k >= 0) return new Act(null, k);
                }
            }
            int i = pick(g, sets);
            if (i >= 0) {
                Act r = select(pg.slots[i], g);
                if (r != null) return r;
            }
            if (pg.kind == StandaloneVerifier.KP) {
                int k = f5Key(pg);
                if (k < 0) k = nextKey(pg.target);
                if (k >= 0) return new Act(null, k);
            }
            for (int j = 0; j < sets.length; j++)
                if (j != i && Integer.bitCount(sets[j]) > 1) {
                    Act r = select(pg.slots[j], g);
                    if (r != null) return r;
                }
            return null;
        }

        Act constraintFirst(Act a, boolean rootFirst) {
            if (a.slot != null && !(rootFirst && a.slot == m.root)) {
                for (StandaloneVerifier.Con c : a.slot.own) if (!known(c.key)) return new Act(null, c.key);
                for (StandaloneVerifier.Con c : a.slot.lift) if (!known(c.key)) return new Act(null, c.key);
            }
            return a;
        }

        void frontier(StandaloneVerifier.Slot s, StandaloneVerifier.Alg palg, List<StandaloneVerifier.Slot> opens, TreeSet<Integer> reads)
                throws StandaloneVerifier.IllTyped {
            StandaloneVerifier.Page pg = cut.page(s);
            if (pg == null) {
                boolean any = false;
                for (StandaloneVerifier.Con c : s.own) if (!known(c.key)) { reads.add(c.key); any = true; }
                for (StandaloneVerifier.Con c : s.lift) if (!known(c.key)) { reads.add(c.key); any = true; }
                if (!any) opens.add(s);
                return;
            }
            if (pg.kind == StandaloneVerifier.KR) {
                Act a = select(s, palg);
                if (a != null) { if (a.slot != null) opens.add(a.slot); else reads.add(a.key); }
                return;
            }
            if (pg.kind == StandaloneVerifier.KP && Integer.bitCount(cut.fset(pg.target)) > 1) {
                int k = nextKey(pg.target);
                if (k >= 0) reads.add(k);
            }
            StandaloneVerifier.Alg g = StandaloneVerifier.ALG[pg.alg];
            for (StandaloneVerifier.Slot x : pg.slots) {
                int ss = cut.slotSet(x, g);
                if (Integer.bitCount(ss) > 1) frontier(x, g, opens, reads);
                if (g.id == StandaloneVerifier.FA && ((ss >> g.unit) & 1) == 0) break;
            }
        }

        /** Grow the cut until V(C) is a singleton. */
        void decide(String strategy) throws IOException, StandaloneVerifier.IllTyped, StandaloneVerifier.Unsupported {
            boolean s1d = strategy.equals("S1D") || (strategy.equals("S1H") && (m.flags & StandaloneVerifier.F_S1D) != 0);
            for (int step = 0; step < 200000; step++) {
                int vs = cut.values();
                if (Integer.bitCount(vs) == 1) {
                    out.decision = Integer.numberOfTrailingZeros(vs);
                    return;
                }
                if (strategy.equals("S2")) {
                    List<StandaloneVerifier.Slot> opens = new ArrayList<>();
                    TreeSet<Integer> reads = new TreeSet<>();
                    frontier(m.root, null, opens, reads);
                    if (opens.isEmpty() && reads.isEmpty()) {
                        Act a = select(m.root, null);
                        if (a == null) throw new IllegalStateException("no progress possible");
                        if (a.slot != null) opens.add(a.slot); else reads.add(a.key);
                    }
                    open(opens);
                    for (int k : reads) readKey(k);
                    continue;
                }
                Act a = select(m.root, null);
                if (a == null) throw new IllegalStateException("no progress possible");
                if (!strategy.equals("S0")) a = constraintFirst(a, s1d);
                doAct(a);
            }
            throw new IllegalStateException("step budget exhausted");
        }

        // -------------------------------------------------- B0, one batch per index level
        boolean bad(StandaloneVerifier.Con[] cons) {
            for (StandaloneVerifier.Con c : cons) {
                if (!xi.contains(c.key)) continue;
                StandaloneVerifier.Val[] b = cut.known.get(c.key);
                if (b == null || b.length == 0) continue;
                boolean meet = false;
                for (StandaloneVerifier.Val x : b) {
                    for (StandaloneVerifier.Val y : c.vals) if (StandaloneVerifier.veq(x, y)) { meet = true; break; }
                    if (meet) break;
                }
                if (!meet) return true;
            }
            return false;
        }

        void atomKeys(StandaloneVerifier.Form f) throws StandaloneVerifier.Unsupported {
            if (f == null || f.tag == 0) return;
            if (f.tag == 1) { for (int k : f.a.keys) readKey(k); return; }
            for (StandaloneVerifier.Form p : f.parts) atomKeys(p);
        }

        void b0() throws IOException, StandaloneVerifier.IllTyped, StandaloneVerifier.Unsupported {
            List<StandaloneVerifier.Slot> level = new ArrayList<>();
            level.add(m.root);
            while (!level.isEmpty()) {
                List<StandaloneVerifier.Slot> todo = new ArrayList<>();
                for (StandaloneVerifier.Slot s : level)
                    if (!(bad(s.own) || (s.lift.length > 0 && bad(s.lift) && Integer.bitCount(s.lmask) == 1))) todo.add(s);
                open(todo);
                List<StandaloneVerifier.Slot> next = new ArrayList<>();
                for (StandaloneVerifier.Slot s : todo) {
                    StandaloneVerifier.Page pg = cut.page(s);
                    if (pg.kind != StandaloneVerifier.KS) {
                        atomKeys(pg.target);
                        int tv = cut.fset(pg.target);
                        if (tv == StandaloneVerifier.F) continue;
                        if (pg.kind == StandaloneVerifier.KR && tv == StandaloneVerifier.T) atomKeys(pg.cond);
                        for (StandaloneVerifier.ObExpr o : pg.obs)
                            for (StandaloneVerifier.Assign a : o.assigns)
                                if (a.xk == 2 || (a.xk == 1 && a.flag == 1)) readKey(a.key);
                    }
                    next.addAll(Arrays.asList(pg.slots));
                }
                level = next;
            }
            int before = out.pages + read.size();
            decide("S1");                                 // normally a no-op: the exhaustive cut already decides
            out.fallbackSteps = out.pages + read.size() - before;
        }

        /** The certificate of the finished run (decision only), pages in hash order. */
        byte[] certificate() {
            List<byte[]> pages = new ArrayList<>();
            List<byte[]> hs = new ArrayList<>(bytes.size());
            for (ByteBuffer h : bytes.keySet()) hs.add(h.array());
            hs.sort(Arrays::compareUnsigned);
            for (byte[] h : hs) pages.add(bytes.get(ByteBuffer.wrap(h)));
            StandaloneVerifier.Out o = new StandaloneVerifier.Out();
            o.raw(new byte[] {'C', 'H', 'C', '2', (byte) out.decision, 0});
            o.uv(0);
            o.uv(pages.size());
            for (byte[] p : pages) o.bytes(p);
            o.uv(read.size());
            for (int k : read) { o.uv(k); o.u8(0); }
            return o.done();
        }
    }

    /** Run one strategy; the outcome carries the decision-only certificate. */
    static Outcome prove(StandaloneVerifier.Epoch ep, StandaloneVerifier.Request q, String strategy, Source src) {
        Run run = null;
        try {
            run = new Run(ep, q, src);
            if (strategy.equals("B0")) run.b0(); else run.decide(strategy);
            run.out.keysRead = run.read.size();
            run.out.cert = run.certificate();
            return run.out;
        } catch (IOException | StandaloneVerifier.IllTyped | StandaloneVerifier.Unsupported | RuntimeException e) {
            Outcome o = run == null ? new Outcome() : run.out;
            o.failed = true;
            o.why = String.valueOf(e);
            return o;
        }
    }

    /**
     * prove-all <store dir> <requests> <strategy> ...: one line per strategy and request,
     * "strategy index decision pages keys sha256(certificate)[:16]".  The same lines are written by the
     * Python provers (build_u3_stores.py) and must be equal on every platform.
     */
    public static void main(String[] a) throws Exception {
        if (a.length < 4 || !a[0].equals("prove-all")) {
            System.err.println("usage: U3Prover prove-all <store dir> <requests> <strategy> ...");
            System.exit(2);
        }
        Store st = new Store(java.nio.file.Paths.get(a[1]));
        StandaloneVerifier.Result r = StandaloneVerifier.verifyBundle(st.file("trust.bin"), st.file("bundle.bin"), -1, null);
        if (r.code != 0) throw new IOException("bundle rejected: " + r.code);
        List<byte[]> reqs = st.requests();
        int n = Math.min(Integer.parseInt(a[2]), reqs.size());
        StringBuilder sb = new StringBuilder();
        for (int s = 3; s < a.length; s++)
            for (int i = 0; i < n; i++) {
                byte[] rq = Arrays.copyOfRange(reqs.get(i), 1, reqs.get(i).length);
                Outcome oc = prove(r.epoch, StandaloneVerifier.decRequest(rq), a[s], st);
                if (oc.failed) { sb.append(a[s]).append(' ').append(i).append(" FAILED ").append(oc.why).append('\n'); continue; }
                StandaloneVerifier.Result v = StandaloneVerifier.verifyCert(r.epoch, oc.cert, rq);
                sb.append(a[s]).append(' ').append(i).append(' ').append(v.code == 0 ? StandaloneVerifier.STATE[v.decision] : "REJECTED" + v.code)
                  .append(' ').append(oc.pages).append(' ').append(oc.keysRead).append(' ')
                  .append(StandaloneVerifier.hex(StandaloneVerifier.sha256(oc.cert), 8)).append('\n');
            }
        System.out.print(sb);
        System.out.flush();
    }

    static Map<String, Store> loadStores(Path root, List<String> names) throws IOException {
        Map<String, Store> out = new HashMap<>();
        for (String n : names) out.put(n, new Store(root.resolve(n)));
        return out;
    }
}
