import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.PrintStream;
import java.net.InetSocketAddress;
import java.net.Socket;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.zip.GZIPOutputStream;
import javax.net.ssl.SSLContext;

/**
 * U4: the enforcement-point client over the real Internet, and offline tools, on top of u3.jar
 * (same unnamed package; no class of U3 is changed, the server is U3Net unchanged).
 *
 *   e4x    <stores> <host> <port> <pin> <cells file> <out file> <threads>
 *          E4 cells with every request kept (latency, network round trips, whether a connection was
 *          opened), three additions to U3: lazy connect, inlined tiers L >= 2, and the hybrid
 *          local-first one-shot (HYB).
 *   wan    <host> <port> <pin> <n> <file target>      the path: TCP connect, TLS 1.3 cold / resumed handshakes,
 *          keep-alive round trips (jitter), throughput on a fresh and on a warm connection.  One JSON object.
 *   fetch  <host> <port> <pin> <target> <reps>        E5: pull a file over a fresh TLS 1.3 connection, broken down
 *          into connect + handshake, first byte, last byte.  One JSON line.
 *   tiers  <stores> <out json> <requests> <store>...  offline: page levels under the root, epoch bytes when the
 *          first L levels travel with the manifest, network round trips per request for every L.
 *   frames <stores> <out dir> <nc> <nf> <store[:variant]>...   verifier speed frames (T, B, C x nc, F x nf); the
 *          same file is timed on every machine with StandaloneVerifier bench and verifier bench.
 *
 * A cached page is accepted only through U3Prover's own check (its hash must equal the hash in the
 * slot that points to it), so caching the top tiers changes cost, never soundness.
 */
final class U4Net {
    private U4Net() { }

    static final String NEED = "NEED_NETWORK";
    static final int CONNECT_TIMEOUT_MS = 10000, READ_TIMEOUT_MS = 20000;

    // ------------------------------------------------------------------ one TLS 1.3 connection (U3Net.Conn plus timeouts)
    /** As U3Net.Conn (same byte counting, same HTTP/1.1 framing, abortive close), plus a connect timeout and a
     *  read timeout: over the real Internet a stalled connection must end one cell, not the whole run. */
    static final class Conn implements AutoCloseable {
        final U3Net.CountingSocket raw = new U3Net.CountingSocket();
        final javax.net.ssl.SSLSocket ssl;
        final InputStream in;
        final java.io.OutputStream out;
        final String store;
        long appUp, appDown, handshakeIn, handshakeOut;
        int roundTrips;

        Conn(SSLContext ctx, String host, int port, String store) throws IOException {
            this.store = store;
            raw.setTcpNoDelay(true);
            raw.setSoTimeout(READ_TIMEOUT_MS);
            raw.connect(new InetSocketAddress(host, port), CONNECT_TIMEOUT_MS);
            ssl = (javax.net.ssl.SSLSocket) ctx.getSocketFactory().createSocket(raw, host, port, true);
            ssl.setEnabledProtocols(new String[] {"TLSv1.3"});
            ssl.setSoTimeout(READ_TIMEOUT_MS);
            ssl.startHandshake();
            handshakeIn = raw.bytesIn;
            handshakeOut = raw.bytesOut;
            in = new java.io.BufferedInputStream(ssl.getInputStream(), 1 << 16);
            out = ssl.getOutputStream();
        }

        U3Net.Msg call(String method, String target, byte[] body) throws IOException {
            appUp += U3Net.writeMsg(out, method + " " + target + " HTTP/1.1", "Host: u3\r\n", body);
            U3Net.Msg m = U3Net.readMsg(in);
            if (m == null || !m.line.contains(" 200 ")) throw new IOException("request failed: " + target + " -> " + (m == null ? "closed" : m.line));
            appDown += m.wireBytes;
            roundTrips++;
            return m;
        }

        byte[][] fetch(List<byte[]> hashes) throws IOException {
            byte[] body = new byte[hashes.size() * 32];
            for (int i = 0; i < hashes.size(); i++) System.arraycopy(hashes.get(i), 0, body, i * 32, 32);
            U3Net.Msg m = call("POST", "/pages?s=" + store, body);
            byte[][] o = new byte[hashes.size()][];
            try {
                StandaloneVerifier.Rd r = new StandaloneVerifier.Rd(m.body);
                for (int i = 0; i < o.length; i++) {
                    byte[] pg = r.bytes();
                    o[i] = pg.length == 0 ? null : pg;
                }
            } catch (StandaloneVerifier.Bad e) {
                throw new IOException("malformed page batch");
            }
            return o;
        }

        @Override
        public void close() {
            try { raw.setSoLinger(true, 0); } catch (IOException e) { }
            try { raw.close(); } catch (IOException e) { }
        }
    }

    // ------------------------------------------------------------------ page sources
    /** A page source over one TLS connection that is opened on first use (lazy) or by ensure() (eager). */
    static final class Link implements U3Prover.Source, AutoCloseable {
        final SSLContext ctx;
        final String host, store;
        final int port;
        final Map<ByteBuffer, byte[]> cache;
        Conn conn;
        int netRounds, opens;
        long netPages, netPageBytes, handshakeIn, handshakeOut, wireIn, wireOut;

        Link(SSLContext ctx, String host, int port, String store, Map<ByteBuffer, byte[]> cache) {
            this.ctx = ctx;
            this.host = host;
            this.port = port;
            this.store = store;
            this.cache = cache;
        }

        void ensure() throws IOException {
            if (conn == null) {
                conn = new Conn(ctx, host, port, store);
                opens++;
                handshakeIn += conn.handshakeIn;
                handshakeOut += conn.handshakeOut;
            }
        }

        @Override
        public byte[][] fetch(List<byte[]> hashes) throws IOException {
            byte[][] out = new byte[hashes.size()][];
            List<byte[]> miss = new ArrayList<>();
            List<Integer> at = new ArrayList<>();
            for (int i = 0; i < out.length; i++) {
                byte[] b = cache == null ? null : cache.get(ByteBuffer.wrap(hashes.get(i)));
                if (b != null) out[i] = b;
                else { miss.add(hashes.get(i)); at.add(i); }
            }
            if (!miss.isEmpty()) {
                ensure();
                byte[][] got = conn.fetch(miss);
                netRounds++;
                for (int j = 0; j < got.length; j++) {
                    out[at.get(j)] = got[j];
                    netPages++;
                    if (got[j] != null) netPageBytes += got[j].length;
                }
            }
            return out;
        }

        U3Net.Msg call(String method, String target, byte[] body) throws IOException {
            ensure();
            U3Net.Msg m = conn.call(method, target, body);
            netRounds++;
            return m;
        }

        long bytesIn() { return conn == null ? wireIn : wireIn + conn.raw.bytesIn; }

        long bytesOut() { return conn == null ? wireOut : wireOut + conn.raw.bytesOut; }

        @Override
        public void close() {
            if (conn != null) {
                wireIn += conn.raw.bytesIn;
                wireOut += conn.raw.bytesOut;
                conn.close();
                conn = null;
            }
        }
    }

    /** Pages that are already at the enforcement point; anything else ends the attempt (HYB, local first). */
    static final class LocalOnly implements U3Prover.Source {
        final Map<ByteBuffer, byte[]> cache;

        LocalOnly(Map<ByteBuffer, byte[]> cache) { this.cache = cache; }

        @Override
        public byte[][] fetch(List<byte[]> hashes) throws IOException {
            byte[][] out = new byte[hashes.size()][];
            for (int i = 0; i < out.length; i++) {
                byte[] b = cache == null ? null : cache.get(ByteBuffer.wrap(hashes.get(i)));
                if (b == null) throw new IOException(NEED);
                out[i] = b;
            }
            return out;
        }
    }

    /** Offline: a local store with no cache that records, for every batch, the deepest level among its pages. */
    static final class Recording implements U3Prover.Source {
        final U3Prover.Store st;
        final Map<ByteBuffer, Integer> depthOf;
        final List<Integer> batchMaxLevel = new ArrayList<>();

        Recording(U3Prover.Store st, Map<ByteBuffer, Integer> depthOf) { this.st = st; this.depthOf = depthOf; }

        @Override
        public byte[][] fetch(List<byte[]> hashes) {
            byte[][] out = new byte[hashes.size()][];
            int mx = -1;
            for (int i = 0; i < out.length; i++) {
                ByteBuffer h = ByteBuffer.wrap(hashes.get(i));
                out[i] = st.raw.get(h);
                Integer d = depthOf.get(h);
                mx = Math.max(mx, d == null ? Integer.MAX_VALUE : d);
            }
            batchMaxLevel.add(mx);
            return out;
        }
    }

    /** Offline: a local store behind a tier cache; counts the batches that would cross the network. */
    static final class Counting implements U3Prover.Source {
        final U3Prover.Store st;
        final Map<ByteBuffer, byte[]> cache;
        int rounds;
        long pages, bytes;

        Counting(U3Prover.Store st, Map<ByteBuffer, byte[]> cache) { this.st = st; this.cache = cache; }

        @Override
        public byte[][] fetch(List<byte[]> hashes) {
            byte[][] out = new byte[hashes.size()][];
            boolean net = false;
            for (int i = 0; i < out.length; i++) {
                ByteBuffer h = ByteBuffer.wrap(hashes.get(i));
                byte[] b = cache == null ? null : cache.get(h);
                if (b == null) {
                    b = st.raw.get(h);
                    net = true;
                    pages++;
                    if (b != null) bytes += b.length;
                }
                out[i] = b;
            }
            if (net) rounds++;
            return out;
        }
    }

    // ------------------------------------------------------------------ inlined tiers
    /** Pages of levels 1 .. L-1 below the root (the root page itself travels in an RI manifest, level 0).
     *  One batch per level from src; every page is checked against the hash of the slot that points to it.
     *  info: {pages, bytes, batches}. */
    static LinkedHashMap<ByteBuffer, byte[]> tierPages(StandaloneVerifier.Manifest m, U3Prover.Source src, int L, long[] info) throws Exception {
        LinkedHashMap<ByteBuffer, byte[]> cache = new LinkedHashMap<>();
        if (L <= 1) return cache;
        if (m.rootPage == null) throw new IOException("tiers need a manifest that carries the root page");
        List<StandaloneVerifier.Page> level = List.of(m.rootPage);
        for (int lv = 1; lv < L; lv++) {
            List<byte[]> want = new ArrayList<>();
            List<StandaloneVerifier.Slot> slots = new ArrayList<>();
            java.util.HashSet<ByteBuffer> seen = new java.util.HashSet<>();
            for (StandaloneVerifier.Page p : level)
                for (StandaloneVerifier.Slot s : p.slots)
                    if (!cache.containsKey(s.hk) && seen.add(s.hk)) { want.add(s.child); slots.add(s); }
            if (want.isEmpty()) break;
            byte[][] got = src.fetch(want);
            info[2]++;
            List<StandaloneVerifier.Page> next = new ArrayList<>();
            for (int i = 0; i < got.length; i++) {
                byte[] b = got[i];
                if (b == null || !Arrays.equals(StandaloneVerifier.pageHash(b), want.get(i))) throw new IOException("tier page does not match its hash");
                StandaloneVerifier.Page p = StandaloneVerifier.decPage(b);
                if (p.kind != slots.get(i).kind) throw new IOException("tier page kind differs from its slot");
                cache.put(ByteBuffer.wrap(want.get(i)), b);
                info[0]++;
                info[1] += b.length;
                next.add(p);
            }
            level = next;
        }
        return cache;
    }

    // ------------------------------------------------------------------ E4 cells
    static String arr(long[] v, int n) { return Arrays.toString(Arrays.copyOf(v, n)).replace(" ", ""); }

    static String q(String s) { return "\"" + s.replace("\\", "/").replace("\"", "'") + "\""; }

    /** store | strategy | variant | tls | n | warm | label | eager|lazy | tiers L | tag */
    static String cell(Path root, String host, int port, String pin, String spec) throws Exception {
        String[] f = spec.split("\\|", -1);
        String store = f[0], strategy = f[1], variant = f[2], mode = f[3], label = f[6];
        int n = Integer.parseInt(f[4]), warm = Integer.parseInt(f[5]);
        boolean lazy = f.length > 7 && f[7].equals("lazy");
        int L = f.length > 8 && !f[8].isEmpty() ? Integer.parseInt(f[8]) : (variant.contains("_ri") ? 1 : 0);
        String tag = f.length > 9 ? f[9] : "";
        Path dir = root.resolve(store);
        List<byte[]> reqs = StandaloneVerifier.records(Files.readAllBytes(dir.resolve("requests.bin")));
        byte[] trust = Files.readAllBytes(dir.resolve("trust.bin"));
        long startedMs = System.currentTimeMillis();
        // ---- epoch: bundle (and the inlined tiers) over a fresh connection with an empty session cache
        StandaloneVerifier.Epoch ep;
        Map<ByteBuffer, byte[]> cache;
        long[] tinfo = new long[3];
        long eConnect, eBundle, eTiers, bundleBytes, epochWireIn;
        {
            long t0 = System.nanoTime();
            Link e = new Link(U3Net.clientContext(pin), host, port, store, null);
            try {
                e.ensure();
                long t1 = System.nanoTime();
                byte[] bundle = e.call("GET", "/bundle?s=" + store + "&v=" + variant, new byte[0]).body;
                StandaloneVerifier.Result r = StandaloneVerifier.verifyBundle(trust, bundle, -1, null);
                if (r.code != 0) throw new IOException("bundle rejected: " + r.code);
                ep = r.epoch;
                bundleBytes = bundle.length;
                long t2 = System.nanoTime();
                cache = tierPages(ep.man, e, L, tinfo);
                long t3 = System.nanoTime();
                eConnect = (t1 - t0) / 1000;
                eBundle = (t2 - t1) / 1000;
                eTiers = (t3 - t2) / 1000;
                epochWireIn = e.bytesIn();
            } finally {
                e.close();
            }
        }
        if (cache.isEmpty()) cache = null;
        SSLContext shared = U3Net.clientContext(pin);
        int total = warm + n;
        long[] lat = new long[n], rts = new long[n], opened = new long[n], pages = new long[n], netPages = new long[n], dec = new long[n],
                local = new long[n], wireIn = new long[n], wireOut = new long[n], verifyUs = new long[n], hsIn = new long[n];
        int wrong = 0, failed = 0, certRejected = 0, localDecided = 0;
        Link keep = mode.equals("keepalive") ? new Link(shared, host, port, store, cache) : null;
        if (keep != null) keep.ensure();
        try {
            for (int i = 0; i < total; i++) {
                byte[] rec = reqs.get((int) ((i * 7919L) % reqs.size()));      // the fixed pseudo-random order of U3
                int want = rec[0];
                byte[] rq = Arrays.copyOfRange(rec, 1, rec.length);
                StandaloneVerifier.Request qq = StandaloneVerifier.decRequest(rq);
                SSLContext cctx = mode.equals("cold") ? U3Net.clientContext(pin) : shared;    // cold: an empty session cache
                Link c = keep != null ? keep : new Link(cctx, host, port, store, cache);
                int r0 = c.netRounds, o0 = c.opens;
                long p0 = c.netPages, wi0 = c.bytesIn(), wo0 = c.bytesOut(), h0 = c.handshakeIn;
                int decision = -1, npages = 0, isLocal = 0;
                long vus = 0;
                long t0 = System.nanoTime();
                try {
                    if (!lazy && keep == null) c.ensure();
                    if (strategy.equals("PING")) {
                        c.call("GET", "/ping", new byte[0]);
                        decision = want;
                    } else if (strategy.equals("ONESHOT") || strategy.equals("HYB")) {
                        byte[] cert = null;
                        if (strategy.equals("HYB")) {
                            LocalOnly lo = new LocalOnly(cache);
                            for (String st : new String[] {"S1H", "S2"}) {
                                U3Prover.Outcome oc = U3Prover.prove(ep, qq, st, lo);
                                if (!oc.failed) { cert = oc.cert; npages = oc.pages; isLocal = 1; break; }
                                if (oc.why == null || !oc.why.contains(NEED)) break;
                            }
                        }
                        if (cert == null) {
                            U3Net.Msg m = c.call("POST", "/prove?s=" + store + "&v=" + variant + "&st=S1H", rq);
                            cert = m.body;
                            npages = Integer.parseInt(m.headers.getOrDefault("x-pages", "0"));
                        }
                        long v0 = System.nanoTime();
                        StandaloneVerifier.Result r = StandaloneVerifier.verifyCert(ep, cert, rq);
                        vus = (System.nanoTime() - v0) / 1000;
                        if (r.code != 0) certRejected++;
                        decision = r.code == 0 ? r.decision : -1;
                    } else {
                        U3Prover.Outcome oc = U3Prover.prove(ep, qq, strategy, c);
                        decision = oc.failed ? -1 : oc.decision;
                        npages = oc.pages;
                        if (oc.failed && failed < 3) System.err.println("prove failed: " + store + " " + strategy + " " + oc.why);
                    }
                } finally {
                    if (keep == null) c.close();
                }
                long t1 = System.nanoTime();
                if (decision < 0) failed++;
                else if (decision != want) wrong++;
                if (i >= warm) {
                    int k = i - warm;
                    lat[k] = (t1 - t0) / 1000;
                    rts[k] = c.netRounds - r0;
                    opened[k] = c.opens - o0;
                    pages[k] = npages;
                    netPages[k] = c.netPages - p0;
                    dec[k] = decision;
                    local[k] = isLocal;
                    localDecided += isLocal;
                    wireIn[k] = c.bytesIn() - wi0;
                    wireOut[k] = c.bytesOut() - wo0;
                    verifyUs[k] = vus;
                    hsIn[k] = c.handshakeIn - h0;
                }
            }
        } finally {
            if (keep != null) keep.close();
        }
        StringBuilder sb = new StringBuilder(4096 + 64 * n);
        sb.append("{\"store\":").append(q(store)).append(",\"strategy\":").append(q(strategy)).append(",\"variant\":").append(q(variant))
          .append(",\"tls\":").append(q(mode)).append(",\"label\":").append(q(label)).append(",\"connect\":").append(q(lazy ? "lazy" : "eager"))
          .append(",\"tiers\":").append(L).append(",\"tag\":").append(q(tag)).append(",\"n\":").append(n).append(",\"warm\":").append(warm)
          .append(",\"started_ms\":").append(startedMs).append(",\"wrong\":").append(wrong).append(",\"failed\":").append(failed)
          .append(",\"cert_rejected\":").append(certRejected).append(",\"local_decided\":").append(localDecided)
          .append(",\"latency_us\":").append(U3Net.stat(lat, n)).append(",\"round_trips\":").append(U3Net.mean(rts, n))
          .append(",\"connections\":").append(U3Net.mean(opened, n)).append(",\"pages\":").append(U3Net.mean(pages, n))
          .append(",\"net_pages\":").append(U3Net.mean(netPages, n)).append(",\"wire_bytes_in\":").append(U3Net.mean(wireIn, n))
          .append(",\"wire_bytes_out\":").append(U3Net.mean(wireOut, n)).append(",\"handshake_bytes_in\":").append(U3Net.mean(hsIn, n))
          .append(",\"verify_us\":").append(U3Net.mean(verifyUs, n))
          .append(",\"epoch\":{\"connect_us\":").append(eConnect).append(",\"bundle_us\":").append(eBundle).append(",\"tiers_us\":").append(eTiers)
          .append(",\"bundle_bytes\":").append(bundleBytes).append(",\"tier_pages\":").append(tinfo[0]).append(",\"tier_bytes\":").append(tinfo[1])
          .append(",\"tier_batches\":").append(tinfo[2]).append(",\"wire_bytes_in\":").append(epochWireIn).append("}")
          .append(",\"per_request\":{\"latency_us\":").append(arr(lat, n)).append(",\"round_trips\":").append(arr(rts, n))
          .append(",\"connections\":").append(arr(opened, n)).append(",\"decision\":").append(arr(dec, n)).append(",\"local\":").append(arr(local, n))
          .append(",\"net_pages\":").append(arr(netPages, n)).append(",\"wire_in\":").append(arr(wireIn, n)).append("}}");
        return sb.toString();
    }

    /** Client JVM warm-up before anything is timed: TLS provider, key exchange, the HTTP path (not recorded). */
    static void warmUp(String host, int port, String pin, int threads) throws Exception {
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        List<Future<?>> fs = new ArrayList<>();
        for (int t = 0; t < threads; t++)
            fs.add(pool.submit(() -> {
                for (int i = 0; i < 3; i++)
                    try (Conn c = new Conn(U3Net.clientContext(pin), host, port, "")) {
                        for (int j = 0; j < 3; j++) c.call("GET", "/ping", new byte[0]);
                    }
                return null;
            }));
        for (Future<?> f : fs) f.get();
        pool.shutdown();
    }

    /** epochs <stores> <host> <port> <pin> <out> <reps> <store:L,L,...>...  E(L), one at a time, nothing else running:
     *  fresh connection (empty session cache), bundle, and the inlined tiers for L >= 2. */
    static void epochs(String[] a) throws Exception {
        Path root = Paths.get(a[1]);
        String host = a[2], pin = U3Net.pinOf(a[4]);
        int port = Integer.parseInt(a[3]), reps = Integer.parseInt(a[6]);
        warmUp(host, port, pin, 1);
        try (PrintStream out = new PrintStream(Files.newOutputStream(Paths.get(a[5])), false, "UTF-8")) {
            for (int s = 7; s < a.length; s++) {
                String store = a[s].substring(0, a[s].indexOf(':'));
                byte[] trust = Files.readAllBytes(root.resolve(store).resolve("trust.bin"));
                for (String ls : a[s].substring(a[s].indexOf(':') + 1).split(",")) {
                    int L = Integer.parseInt(ls);
                    String variant = L == 0 ? "" : "_ri";
                    double[] conn = new double[reps], bun = new double[reps], tie = new double[reps], tot = new double[reps];
                    long bytes = 0, tbytes = 0, tpages = 0, wire = 0;
                    for (int r = 0; r < reps; r++) {
                        long[] tinfo = new long[3];
                        long t0 = System.nanoTime();
                        Link e = new Link(U3Net.clientContext(pin), host, port, store, null);
                        try {
                            e.ensure();
                            long t1 = System.nanoTime();
                            byte[] bundle = e.call("GET", "/bundle?s=" + store + "&v=" + variant, new byte[0]).body;
                            StandaloneVerifier.Result res = StandaloneVerifier.verifyBundle(trust, bundle, -1, null);
                            if (res.code != 0) throw new IOException("bundle rejected: " + res.code);
                            long t2 = System.nanoTime();
                            tierPages(res.epoch.man, e, L, tinfo);
                            long t3 = System.nanoTime();
                            conn[r] = (t1 - t0) / 1e6;
                            bun[r] = (t2 - t1) / 1e6;
                            tie[r] = (t3 - t2) / 1e6;
                            tot[r] = (t3 - t0) / 1e6;
                            bytes = bundle.length;
                            tbytes = tinfo[1];
                            tpages = tinfo[0];
                            wire = e.bytesIn();
                        } finally {
                            e.close();
                        }
                    }
                    out.println("{\"store\":" + q(store) + ",\"L\":" + L + ",\"reps\":" + reps + ",\"bundle_bytes\":" + bytes + ",\"tier_pages\":" + tpages
                            + ",\"tier_bytes\":" + tbytes + ",\"wire_bytes_in\":" + wire + ",\"connect_ms\":" + statD(conn) + ",\"bundle_ms\":" + statD(bun)
                            + ",\"tiers_ms\":" + statD(tie) + ",\"total_ms\":" + statD(tot) + "}");
                    out.flush();
                }
            }
        }
    }

    static void cells(String[] a) throws Exception {
        Path root = Paths.get(a[1]);
        String host = a[2], pin = U3Net.pinOf(a[4]);
        int port = Integer.parseInt(a[3]), threads = Integer.parseInt(a[7]);
        List<String> specs = new ArrayList<>();
        for (String ln : Files.readAllLines(Paths.get(a[5]), StandardCharsets.UTF_8)) if (!ln.isBlank()) specs.add(ln.trim());
        warmUp(host, port, pin, threads);
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        java.util.concurrent.ExecutorCompletionService<String> ecs = new java.util.concurrent.ExecutorCompletionService<>(pool);
        for (String spec : specs)
            ecs.submit(() -> {
                try {
                    return cell(root, host, port, pin, spec);
                } catch (Throwable e) {
                    return "{\"spec\":" + q(spec) + ",\"error\":" + q(String.valueOf(e)) + "}";
                }
            });
        try (PrintStream out = new PrintStream(Files.newOutputStream(Paths.get(a[6])), false, "UTF-8")) {
            for (int i = 0; i < specs.size(); i++) { out.println(ecs.take().get()); out.flush(); }      // in completion order
        }
        pool.shutdown();
    }

    // ------------------------------------------------------------------ the path itself, and E5 pulls
    static final class Timed {
        long ttfbNs, bodyNs, bytes, status;
    }

    /** GET target on c; times the first response byte and the last body byte. */
    static Timed timedGet(Conn c, String target) throws IOException {
        long t0 = System.nanoTime();
        U3Net.writeMsg(c.out, "GET " + target + " HTTP/1.1", "Host: u3\r\n", new byte[0]);
        InputStream in = c.in;
        int first = in.read();
        long t1 = System.nanoTime();
        if (first < 0) throw new IOException("closed");
        ByteArrayOutputStream head = new ByteArrayOutputStream(256);
        head.write(first);
        int state = first == '\r' ? 1 : 0, ch;
        while (state < 4) {
            ch = in.read();
            if (ch < 0) throw new IOException("closed");
            head.write(ch);
            state = (ch == '\r' && (state == 0 || state == 2)) ? state + 1 : (ch == '\n' && (state == 1 || state == 3)) ? state + 1 : 0;
        }
        String h = head.toString("ISO-8859-1");
        int len = 0;
        for (String ln : h.split("\r\n")) if (ln.toLowerCase(Locale.ROOT).startsWith("content-length:")) len = Integer.parseInt(ln.substring(15).trim());
        byte[] body = in.readNBytes(len);
        long t2 = System.nanoTime();
        if (body.length != len || !h.startsWith("HTTP/1.1 200")) throw new IOException("bad response for " + target);
        Timed t = new Timed();
        t.ttfbNs = t1 - t0;
        t.bodyNs = t2 - t1;
        t.bytes = len;
        return t;
    }

    static String statD(double[] v) {
        double[] s = v.clone();
        Arrays.sort(s);
        int n = s.length;
        double sum = 0;
        for (double x : s) sum += x;
        return String.format(Locale.ROOT, "{\"n\":%d,\"min\":%.3f,\"p10\":%.3f,\"p50\":%.3f,\"p90\":%.3f,\"p95\":%.3f,\"p99\":%.3f,\"max\":%.3f,\"mean\":%.3f}",
                n, s[0], s[StandaloneVerifier.rank(n, 10)], s[StandaloneVerifier.rank(n, 50)], s[StandaloneVerifier.rank(n, 90)],
                s[StandaloneVerifier.rank(n, 95)], s[StandaloneVerifier.rank(n, 99)], s[n - 1], sum / n);
    }

    static String rawD(double[] v) {
        StringBuilder sb = new StringBuilder("[");
        for (int i = 0; i < v.length; i++) sb.append(i == 0 ? "" : ",").append(String.format(Locale.ROOT, "%.3f", v[i]));
        return sb.append("]").toString();
    }

    static void wan(String host, int port, String pin, int n, String file) throws Exception {
        warmUp(host, port, pin, 1);
        StringBuilder sb = new StringBuilder("{");
        // TCP connect (SYN / SYN-ACK), closed with RST
        double[] tcp = new double[n];
        for (int i = 0; i < n; i++) {
            Socket s = new Socket();
            s.setTcpNoDelay(true);
            long t0 = System.nanoTime();
            s.connect(new InetSocketAddress(host, port), 10000);
            tcp[i] = (System.nanoTime() - t0) / 1e6;
            s.setSoLinger(true, 0);
            s.close();
        }
        sb.append("\"tcp_connect_ms\":").append(statD(tcp)).append(",\"tcp_connect_ms_raw\":").append(rawD(tcp));
        // TLS 1.3 cold handshakes (TCP + TLS) and resumed handshakes
        double[] cold = new double[n], res = new double[n];
        long coldIn = 0, resIn = 0;
        int resumedSmall = 0;
        for (int i = 0; i < n; i++) {
            long t0 = System.nanoTime();
            try (Conn c = new Conn(U3Net.clientContext(pin), host, port, "")) {
                cold[i] = (System.nanoTime() - t0) / 1e6;
                coldIn += c.handshakeIn;
            }
        }
        SSLContext shared = U3Net.clientContext(pin);
        try (Conn c = new Conn(shared, host, port, "")) { c.call("GET", "/ping", new byte[0]); }      // ticket
        for (int i = 0; i < n; i++) {
            long t0 = System.nanoTime();
            try (Conn c = new Conn(shared, host, port, "")) {
                res[i] = (System.nanoTime() - t0) / 1e6;
                resIn += c.handshakeIn;
                if (c.handshakeIn < 600) resumedSmall++;
                c.call("GET", "/ping", new byte[0]);          // read the next ticket, as a real client would
            }
        }
        sb.append(",\"tls_cold_handshake_ms\":").append(statD(cold)).append(",\"tls_cold_handshake_bytes_in\":").append(coldIn / n)
          .append(",\"tls_resumed_handshake_ms\":").append(statD(res)).append(",\"tls_resumed_handshake_bytes_in\":").append(resIn / n)
          .append(",\"tls_resumed_small_handshakes\":").append(resumedSmall);
        // keep-alive round trips
        double[] rtt = new double[n * 3];
        try (Conn c = new Conn(shared, host, port, "")) {
            for (int i = 0; i < 20; i++) c.call("GET", "/ping", new byte[0]);
            for (int i = 0; i < rtt.length; i++) {
                long t0 = System.nanoTime();
                c.call("GET", "/ping", new byte[0]);
                rtt[i] = (System.nanoTime() - t0) / 1e6;
            }
        }
        double jit = 0, sum = 0, sq = 0;
        for (int i = 1; i < rtt.length; i++) jit += Math.abs(rtt[i] - rtt[i - 1]);
        for (double x : rtt) { sum += x; sq += x * x; }
        double mean = sum / rtt.length;
        sb.append(",\"https_ping_rtt_ms\":").append(statD(rtt)).append(",\"https_ping_rtt_ms_raw\":").append(rawD(rtt))
          .append(String.format(Locale.ROOT, ",\"jitter_ms_mean_abs_successive\":%.3f,\"rtt_stdev_ms\":%.3f", jit / (rtt.length - 1),
                  Math.sqrt(Math.max(0, sq / rtt.length - mean * mean))));
        // throughput: a fresh connection (slow start included) and a warm keep-alive connection
        int reps = 5;
        double[] freshTot = new double[reps], freshMbps = new double[reps], warmMbps = new double[reps], warmTot = new double[reps];
        long bytes = 0;
        for (int i = 0; i < reps; i++) {
            long t0 = System.nanoTime();
            try (Conn c = new Conn(U3Net.clientContext(pin), host, port, "")) {
                Timed t = timedGet(c, file);
                freshTot[i] = (System.nanoTime() - t0) / 1e6;
                freshMbps[i] = t.bytes * 8.0 / (t.bodyNs / 1e9) / 1e6;
                bytes = t.bytes;
            }
        }
        try (Conn c = new Conn(shared, host, port, "")) {
            timedGet(c, file);                                    // open the congestion window
            for (int i = 0; i < reps; i++) {
                long t0 = System.nanoTime();
                Timed t = timedGet(c, file);
                warmTot[i] = (System.nanoTime() - t0) / 1e6;
                warmMbps[i] = t.bytes * 8.0 / (t.bodyNs / 1e9) / 1e6;
            }
        }
        sb.append(",\"throughput_file\":").append(q(file)).append(",\"throughput_file_bytes\":").append(bytes)
          .append(",\"fresh_connection_total_ms\":").append(statD(freshTot)).append(",\"fresh_connection_body_mbit_s\":").append(statD(freshMbps))
          .append(",\"warm_connection_total_ms\":").append(statD(warmTot)).append(",\"warm_connection_body_mbit_s\":").append(statD(warmMbps));
        sb.append(",\"java\":").append(q(System.getProperty("java.version"))).append("}");
        System.out.println(sb);
    }

    static void fetch(String host, int port, String pin, String target, int reps) throws Exception {
        warmUp(host, port, pin, 1);
        double[] tot = new double[reps], hs = new double[reps], ttfb = new double[reps], body = new double[reps], mbps = new double[reps];
        long size = 0, wire = 0;
        for (int i = 0; i < reps; i++) {
            long t0 = System.nanoTime();
            try (Conn c = new Conn(U3Net.clientContext(pin), host, port, "")) {
                long t1 = System.nanoTime();
                Timed t = timedGet(c, target);
                long t2 = System.nanoTime();
                tot[i] = (t2 - t0) / 1e6;
                hs[i] = (t1 - t0) / 1e6;
                ttfb[i] = t.ttfbNs / 1e6;
                body[i] = t.bodyNs / 1e6;
                mbps[i] = t.bytes * 8.0 / Math.max(1e-9, t.bodyNs / 1e9) / 1e6;
                size = t.bytes;
                wire += c.raw.bytesIn;
            }
        }
        System.out.println("{\"target\":" + q(target) + ",\"bytes\":" + size + ",\"wire_bytes_in\":" + (wire / reps) + ",\"total_ms\":" + statD(tot)
                + ",\"connect_and_handshake_ms\":" + statD(hs) + ",\"first_byte_ms\":" + statD(ttfb) + ",\"body_ms\":" + statD(body)
                + ",\"body_mbit_s\":" + statD(mbps) + ",\"total_ms_raw\":" + rawD(tot) + "}");
    }

    // ------------------------------------------------------------------ offline: tiers
    static int gz(byte[] b) throws IOException {
        ByteArrayOutputStream bo = new ByteArrayOutputStream();
        try (GZIPOutputStream g = new GZIPOutputStream(bo)) { g.write(b); }
        return bo.size();
    }

    static void tiers(Path root, Path out, int nreq, List<String> names) throws Exception {
        StringBuilder sb = new StringBuilder("{");
        boolean firstStore = true;
        for (String name : names) {
            U3Prover.Store st = new U3Prover.Store(root.resolve(name));
            byte[] trust = st.file("trust.bin");
            StandaloneVerifier.Result r0 = StandaloneVerifier.verifyBundle(trust, st.file("bundle.bin"), -1, null);
            StandaloneVerifier.Result r1 = StandaloneVerifier.verifyBundle(trust, st.file("bundle_ri.bin"), -1, null);
            if (r0.code != 0 || r1.code != 0) throw new IOException("bundle rejected: " + name);
            // levels by breadth-first search from the root page (a shared page counts at its first level)
            List<long[]> levels = new ArrayList<>();
            LinkedHashMap<ByteBuffer, Integer> depthOf = new LinkedHashMap<>();
            List<StandaloneVerifier.Page> lv = List.of(r1.epoch.man.rootPage);
            depthOf.put(r1.epoch.man.root.hk, 0);
            levels.add(new long[] {1, r1.epoch.man.rootPageBytes.length});
            while (true) {
                List<StandaloneVerifier.Page> next = new ArrayList<>();
                long cnt = 0, bytes = 0;
                for (StandaloneVerifier.Page p : lv)
                    for (StandaloneVerifier.Slot s : p.slots)
                        if (!depthOf.containsKey(s.hk)) {
                            depthOf.put(s.hk, levels.size());
                            byte[] b = st.raw.get(s.hk);
                            cnt++;
                            bytes += b.length;
                            next.add(StandaloneVerifier.decPage(b));
                        }
                if (next.isEmpty()) break;
                levels.add(new long[] {cnt, bytes});
                lv = next;
            }
            int depth = levels.size() - 1;
            List<byte[]> reqs = st.requests();
            int nr = Math.min(nreq, reqs.size());
            if (!firstStore) sb.append(",");
            firstStore = false;
            sb.append(q(name)).append(":{\"pages\":").append(st.raw.size()).append(",\"page_bytes\":").append(st.pageBytes)
              .append(",\"bundle_bytes\":").append(st.file("bundle.bin").length).append(",\"bundle_ri_bytes\":").append(st.file("bundle_ri.bin").length)
              .append(",\"root_page_bytes\":").append(r1.epoch.man.rootPageBytes.length).append(",\"depth\":").append(depth)
              .append(",\"requests\":").append(nr).append(",\"levels\":[");
            for (int i = 0; i < levels.size(); i++) sb.append(i == 0 ? "" : ",").append("{\"pages\":").append(levels.get(i)[0]).append(",\"bytes\":").append(levels.get(i)[1]).append("}");
            sb.append("],\"by_L\":[");
            for (int L = 0; L <= depth + 1; L++) {
                StandaloneVerifier.Epoch ep = L == 0 ? r0.epoch : r1.epoch;
                long[] info = new long[3];
                Map<ByteBuffer, byte[]> cache = L <= 1 ? null : tierPages(ep.man, st, L, info);
                byte[] tierBlob;
                {
                    ByteArrayOutputStream bo = new ByteArrayOutputStream();
                    if (cache != null) for (byte[] b : cache.values()) bo.write(b);
                    tierBlob = bo.toByteArray();
                }
                long epochBytes = (L == 0 ? st.file("bundle.bin").length : st.file("bundle_ri.bin").length) + info[1];
                String[] strats = {"S1H", "S2"};
                double[] rtSum = new double[2], zero = new double[2], netBytes = new double[2];
                int hybLocal = 0, wrongs = 0;
                for (int i = 0; i < nr; i++) {
                    byte[] rec = reqs.get((int) ((i * 7919L) % reqs.size()));
                    byte[] rq = Arrays.copyOfRange(rec, 1, rec.length);
                    StandaloneVerifier.Request qq = StandaloneVerifier.decRequest(rq);
                    for (int s = 0; s < 2; s++) {
                        Counting src = new Counting(st, cache);
                        U3Prover.Outcome oc = U3Prover.prove(ep, qq, strats[s], src);
                        if (oc.failed || oc.decision != rec[0]) wrongs++;
                        rtSum[s] += src.rounds;
                        if (src.rounds == 0) zero[s]++;
                        netBytes[s] += src.bytes;
                    }
                    if (L >= 1) {
                        LocalOnly lo = new LocalOnly(cache);
                        for (String s2 : strats) {
                            U3Prover.Outcome oc = U3Prover.prove(ep, qq, s2, lo);
                            if (!oc.failed) {
                                if (StandaloneVerifier.verifyCert(ep, oc.cert, rq).code != 0 || oc.decision != rec[0]) wrongs++;
                                hybLocal++;
                                break;
                            }
                            if (oc.why == null || !oc.why.contains(NEED)) break;
                        }
                    }
                }
                sb.append(L == 0 ? "" : ",").append(String.format(Locale.ROOT,
                        "{\"L\":%d,\"epoch_bytes\":%d,\"tier_pages\":%d,\"tier_bytes\":%d,\"tier_bytes_gzip\":%d,\"tier_batches\":%d,"
                                + "\"S1H_round_trips\":%.4f,\"S2_round_trips\":%.4f,\"S1H_zero_rt_share\":%.4f,\"S2_zero_rt_share\":%.4f,"
                                + "\"S1H_net_bytes\":%.1f,\"S2_net_bytes\":%.1f,\"HYB_local_share\":%.4f,\"HYB_round_trips\":%.4f,\"wrong_or_failed\":%d}",
                        L, epochBytes, info[0], info[1], cache == null ? 0 : gz(tierBlob), info[2], rtSum[0] / nr, rtSum[1] / nr, zero[0] / nr, zero[1] / nr,
                        netBytes[0] / nr, netBytes[1] / nr, L >= 1 ? hybLocal / (double) nr : 0.0, L >= 1 ? 1.0 - hybLocal / (double) nr : 1.0, wrongs));
            }
            sb.append("]");
            // Tier identity.  A cached page passes the same hash check and feeds the same Select / frontier logic as a
            // fetched one, so the sequence of batches a strategy opens does not depend on L.  Hence, with the first L
            // levels inlined (L >= 1: root in the manifest, levels 1..L-1 cached), the network round trips of a request
            // are exactly the batches of its uncached run whose deepest page lies at level >= L (and all of them at L = 0).
            // Checked here request by request, for both strategies and every L, against the counted round trips.
            {
                String[] strats = {"S1H", "S2"};
                List<Map<ByteBuffer, byte[]>> caches = new ArrayList<>();
                for (int L = 0; L <= depth + 1; L++) caches.add(L <= 1 ? null : tierPages(r1.epoch.man, st, L, new long[3]));
                long checks = 0, mismatches = 0;
                double[][] profile = new double[2][depth + 1];         // mean number of batches whose deepest page is at level l
                for (int i = 0; i < nr; i++) {
                    byte[] rec = reqs.get((int) ((i * 7919L) % reqs.size()));
                    byte[] rq = Arrays.copyOfRange(rec, 1, rec.length);
                    StandaloneVerifier.Request qq = StandaloneVerifier.decRequest(rq);
                    for (int s = 0; s < 2; s++) {
                        Recording rec0 = new Recording(st, depthOf);
                        U3Prover.Outcome o0 = U3Prover.prove(r0.epoch, qq, strats[s], rec0);
                        for (int x : rec0.batchMaxLevel) if (x >= 0 && x <= depth) profile[s][x] += 1.0 / nr;
                        for (int L = 0; L <= depth + 1; L++) {
                            int pred = 0;
                            for (int x : rec0.batchMaxLevel) if (L == 0 || x >= L) pred++;
                            Counting cnt = new Counting(st, caches.get(L));
                            U3Prover.Outcome o = U3Prover.prove(L == 0 ? r0.epoch : r1.epoch, qq, strats[s], cnt);
                            checks++;
                            if (cnt.rounds != pred || o.failed || o0.failed || o.decision != o0.decision) mismatches++;
                        }
                    }
                }
                sb.append(",\"tier_identity\":{\"checks\":").append(checks).append(",\"mismatches\":").append(mismatches).append(",\"batch_level_profile\":{");
                for (int s = 0; s < 2; s++) {
                    sb.append(s == 0 ? "" : ",").append(q(strats[s])).append(":[");
                    for (int l = 0; l <= depth; l++) sb.append(l == 0 ? "" : ",").append(String.format(Locale.ROOT, "%.4f", profile[s][l]));
                    sb.append("]");
                }
                sb.append("}}");
            }
            sb.append("}");
            System.err.println("tiers " + name + " depth=" + depth);
        }
        Files.writeString(out, sb.append("}").toString());
    }

    // ------------------------------------------------------------------ offline: verifier speed frames
    static byte[] frame(char kind, byte[]... parts) {
        StandaloneVerifier.Out o = new StandaloneVerifier.Out();
        o.u8(kind);
        for (byte[] p : parts) o.bytes(p);
        byte[] body = o.done();
        byte[] all = new byte[body.length + 4];
        all[0] = (byte) (body.length >>> 24);
        all[1] = (byte) (body.length >>> 16);
        all[2] = (byte) (body.length >>> 8);
        all[3] = (byte) body.length;
        System.arraycopy(body, 0, all, 4, body.length);
        return all;
    }

    static void frames(Path root, Path outDir, int nc, int nf, List<String> specs) throws Exception {
        Files.createDirectories(outDir);
        StringBuilder sb = new StringBuilder("{");
        boolean first = true;
        for (String spec : specs) {
            String name = spec.contains(":") ? spec.substring(0, spec.indexOf(':')) : spec;
            String variant = spec.contains(":") ? spec.substring(spec.indexOf(':') + 1) : "";
            U3Prover.Store st = new U3Prover.Store(root.resolve(name));
            byte[] trust = st.file("trust.bin"), bundle = st.file("bundle" + variant + ".bin");
            StandaloneVerifier.Result r = StandaloneVerifier.verifyBundle(trust, bundle, -1, null);
            if (r.code != 0) throw new IOException("bundle rejected: " + spec);
            List<byte[]> reqs = st.requests();
            ByteArrayOutputStream bo = new ByteArrayOutputStream();
            bo.write(frame('T', trust));
            bo.write(frame('B', bundle));
            List<byte[][]> items = new ArrayList<>();
            long certBytes = 0;
            for (int i = 0; items.size() < nc && i < reqs.size() * 4; i++) {
                byte[] rec = reqs.get((int) ((i * 7919L) % reqs.size()));
                byte[] rq = Arrays.copyOfRange(rec, 1, rec.length);
                U3Prover.Outcome oc = U3Prover.prove(r.epoch, StandaloneVerifier.decRequest(rq), "S1H", st);
                if (oc.failed) continue;
                if (StandaloneVerifier.verifyCert(r.epoch, oc.cert, rq).code != 0) throw new IOException("own certificate rejected: " + spec);
                items.add(new byte[][] {oc.cert, rq});
                certBytes += oc.cert.length;
            }
            for (byte[][] it : items) bo.write(frame('C', it[0], it[1]));
            for (int i = 0; i < Math.min(nf, items.size()); i++) bo.write(frame('F', bundle, items.get(i)[0], items.get(i)[1]));
            String file = name + variant + ".frames";
            Files.write(outDir.resolve(file), bo.toByteArray());
            if (!first) sb.append(",");
            first = false;
            sb.append(q(name + variant)).append(":{\"file\":").append(q(file)).append(",\"certificates\":").append(items.size())
              .append(",\"full_checks\":").append(Math.min(nf, items.size())).append(",\"mean_certificate_bytes\":")
              .append(String.format(Locale.ROOT, "%.1f", certBytes / (double) Math.max(1, items.size()))).append(",\"bundle_bytes\":").append(bundle.length)
              .append(",\"frames_bytes\":").append(bo.size()).append("}");
        }
        Files.writeString(outDir.resolve("frames_index.json"), sb.append("}").toString());
    }

    public static void main(String[] a) throws Exception {
        if (a.length == 8 && a[0].equals("e4x")) cells(a);
        else if (a.length >= 8 && a[0].equals("epochs")) epochs(a);
        else if (a.length == 6 && a[0].equals("wan")) wan(a[1], Integer.parseInt(a[2]), U3Net.pinOf(a[3]), Integer.parseInt(a[4]), a[5]);
        else if (a.length == 6 && a[0].equals("fetch")) fetch(a[1], Integer.parseInt(a[2]), U3Net.pinOf(a[3]), a[4], Integer.parseInt(a[5]));
        else if (a.length >= 5 && a[0].equals("tiers")) tiers(Paths.get(a[1]), Paths.get(a[2]), Integer.parseInt(a[3]), Arrays.asList(a).subList(4, a.length));
        else if (a.length >= 6 && a[0].equals("frames"))
            frames(Paths.get(a[1]), Paths.get(a[2]), Integer.parseInt(a[3]), Integer.parseInt(a[4]), Arrays.asList(a).subList(5, a.length));
        else {
            System.err.println("usage: U4Net e4x|wan|fetch|tiers|frames ... (see the class comment)");
            System.exit(2);
        }
    }
}
