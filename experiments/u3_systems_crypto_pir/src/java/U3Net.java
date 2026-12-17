import java.io.BufferedInputStream;
import java.io.ByteArrayOutputStream;
import java.io.FilterInputStream;
import java.io.FilterOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.io.PrintStream;
import java.net.InetSocketAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.security.KeyStore;
import java.security.MessageDigest;
import java.security.cert.X509Certificate;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ConcurrentLinkedQueue;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.locks.LockSupport;
import javax.net.ssl.KeyManagerFactory;
import javax.net.ssl.SSLContext;
import javax.net.ssl.SSLServerSocket;
import javax.net.ssl.SSLSocket;
import javax.net.ssl.TrustManager;
import javax.net.ssl.X509TrustManager;

/**
 * Profile V on the wire: a page store / one-shot prover behind HTTPS (TLS 1.3 only, HTTP/1.1
 * written by hand so that every byte is counted), a round-trip-time emulator, and the
 * enforcement-point client that runs the provers of U3Prover over the network.
 *
 *   server <stores dir> <port> <keystore.p12> <store> ...     (binds 127.0.0.1; -Du3.bind=0.0.0.0 to serve a network)
 *   relay  <listen port> <host> <port> <round-trip time in ms>
 *   e4     <stores dir> <host> <port> <server certificate sha-256 hex | keystore.p12> <cells file> <out file> <threads>
 *   a1     same arguments, cells of the padding / pacing experiment
 *   fetch  <host> <port> <pin> <path> <repetitions>      (E5: time to pull a file over a fresh TLS connection)
 *   pin    <keystore.p12>                                (the SHA-256 of the server certificate, for clients)
 *
 * Endpoints: GET /ping, GET /bundle?s=&v=, POST /pages?s=, POST /prove?s=&v=&pad=&pace=,
 * GET /file?s=&f=.   Not part of the trusted base.
 */
final class U3Net {
    private U3Net() { }

    static final char[] PASS = "changeit".toCharArray();      // a local test keystore, generated per machine

    // ------------------------------------------------------------------ byte-counting sockets
    static final class CountingSocket extends Socket {
        volatile long bytesIn, bytesOut;

        @Override
        public InputStream getInputStream() throws IOException {
            return new FilterInputStream(super.getInputStream()) {
                @Override
                public int read() throws IOException {
                    int r = super.read();
                    if (r >= 0) bytesIn++;
                    return r;
                }

                @Override
                public int read(byte[] b, int off, int len) throws IOException {
                    int r = super.read(b, off, len);
                    if (r > 0) bytesIn += r;
                    return r;
                }
            };
        }

        @Override
        public OutputStream getOutputStream() throws IOException {
            return new FilterOutputStream(super.getOutputStream()) {
                @Override
                public void write(int b) throws IOException {
                    out.write(b);
                    bytesOut++;
                }

                @Override
                public void write(byte[] b, int off, int len) throws IOException {
                    out.write(b, off, len);
                    bytesOut += len;
                }
            };
        }
    }

    // ------------------------------------------------------------------ HTTP/1.1, just enough
    static final class Msg {
        String line;
        Map<String, String> headers = new HashMap<>();
        byte[] body = new byte[0];
        long wireBytes;
    }

    static Msg readMsg(InputStream in) throws IOException {
        ByteArrayOutputStream head = new ByteArrayOutputStream(256);
        int state = 0, c;
        while (state < 4) {
            c = in.read();
            if (c < 0) return null;
            head.write(c);
            state = (c == '\r' && (state == 0 || state == 2)) ? state + 1 : (c == '\n' && (state == 1 || state == 3)) ? state + 1 : 0;
        }
        String[] lines = head.toString("ISO-8859-1").split("\r\n");
        Msg m = new Msg();
        m.line = lines[0];
        for (int i = 1; i < lines.length; i++) {
            int k = lines[i].indexOf(':');
            if (k > 0) m.headers.put(lines[i].substring(0, k).trim().toLowerCase(), lines[i].substring(k + 1).trim());
        }
        int n = Integer.parseInt(m.headers.getOrDefault("content-length", "0"));
        m.body = in.readNBytes(n);
        if (m.body.length != n) return null;
        m.wireBytes = head.size() + n;
        return m;
    }

    static long writeMsg(OutputStream out, String line, String extra, byte[] body) throws IOException {
        byte[] head = (line + "\r\nContent-Length: " + body.length + "\r\n" + extra + "\r\n").getBytes(StandardCharsets.ISO_8859_1);
        byte[] all = new byte[head.length + body.length];
        System.arraycopy(head, 0, all, 0, head.length);
        System.arraycopy(body, 0, all, head.length, body.length);
        out.write(all);
        out.flush();
        return all.length;
    }

    static Map<String, String> query(String target) {
        Map<String, String> q = new HashMap<>();
        int i = target.indexOf('?');
        if (i >= 0)
            for (String kv : target.substring(i + 1).split("&")) {
                int e = kv.indexOf('=');
                if (e > 0) q.put(kv.substring(0, e), kv.substring(e + 1));
            }
        return q;
    }

    // ------------------------------------------------------------------ TLS contexts
    static SSLContext serverContext(Path keystore) throws Exception {
        KeyStore ks = KeyStore.getInstance("PKCS12");
        try (InputStream in = Files.newInputStream(keystore)) {
            ks.load(in, PASS);
        }
        KeyManagerFactory kmf = KeyManagerFactory.getInstance(KeyManagerFactory.getDefaultAlgorithm());
        kmf.init(ks, PASS);
        SSLContext ctx = SSLContext.getInstance("TLSv1.3");
        ctx.init(kmf.getKeyManagers(), null, null);
        return ctx;
    }

    static String sha256Hex(byte[] b) throws Exception {
        return StandaloneVerifier.hex(MessageDigest.getInstance("SHA-256").digest(b), 32);
    }

    /** The pin of a server: the SHA-256 of its certificate, given as hex or read from a keystore. */
    static String pinOf(String arg) throws Exception {
        if (arg.matches("[0-9a-fA-F]{64}")) return arg.toLowerCase();
        KeyStore ks = KeyStore.getInstance("PKCS12");
        try (InputStream in = Files.newInputStream(Paths.get(arg))) {
            ks.load(in, PASS);
        }
        return sha256Hex(ks.getCertificate(ks.aliases().nextElement()).getEncoded());
    }

    static SSLContext clientContext(String pin) throws Exception {
        TrustManager tm = new X509TrustManager() {
            @Override
            public void checkClientTrusted(X509Certificate[] chain, String authType) { }

            @Override
            public void checkServerTrusted(X509Certificate[] chain, String authType) throws java.security.cert.CertificateException {
                try {
                    if (chain.length == 0 || !sha256Hex(chain[0].getEncoded()).equals(pin))
                        throw new java.security.cert.CertificateException("server certificate does not match the pin");
                } catch (java.security.cert.CertificateException e) {
                    throw e;
                } catch (Exception e) {
                    throw new java.security.cert.CertificateException(e);
                }
            }

            @Override
            public X509Certificate[] getAcceptedIssuers() { return new X509Certificate[0]; }
        };
        SSLContext ctx = SSLContext.getInstance("TLSv1.3");
        ctx.init(null, new TrustManager[] {tm}, null);
        return ctx;
    }

    // ------------------------------------------------------------------ server
    static void server(Path root, int port, Path keystore, List<String> names) throws Exception {
        Map<String, U3Prover.Store> stores = U3Prover.loadStores(root, names);
        Map<String, StandaloneVerifier.Epoch> epochs = new java.util.concurrent.ConcurrentHashMap<>();
        SSLContext ctx = serverContext(keystore);
        SSLServerSocket ss = (SSLServerSocket) ctx.getServerSocketFactory().createServerSocket();
        ss.setEnabledProtocols(new String[] {"TLSv1.3"});
        ss.setReuseAddress(true);
        ss.bind(new InetSocketAddress(System.getProperty("u3.bind", "127.0.0.1"), port), 512);
        ExecutorService pool = Executors.newCachedThreadPool(r -> {
            Thread t = new Thread(r);
            t.setDaemon(true);
            return t;
        });
        System.out.println("READY port=" + port + " stores=" + names.size() + " pin=" + pinOf(keystore.toString()));
        System.out.flush();
        long life = Long.getLong("u3.exitAfterSeconds", 0L);
        if (life > 0) {
            Thread t = new Thread(() -> {
                LockSupport.parkNanos(life * 1_000_000_000L);
                System.exit(0);
            });
            t.setDaemon(true);
            t.start();
        }
        while (true) {
            Socket s = ss.accept();
            pool.execute(() -> serve(s, stores, epochs));
        }
    }

    static void serve(Socket s, Map<String, U3Prover.Store> stores, Map<String, StandaloneVerifier.Epoch> epochs) {
        try (Socket sock = s) {
            sock.setTcpNoDelay(true);
            InputStream in = new BufferedInputStream(sock.getInputStream(), 1 << 16);
            OutputStream out = sock.getOutputStream();
            Msg m;
            while ((m = readMsg(in)) != null) {
                long arrived = System.nanoTime();
                String[] rl = m.line.split(" ");
                String target = rl.length > 1 ? rl[1] : "/";
                String path = target.contains("?") ? target.substring(0, target.indexOf('?')) : target;
                Map<String, String> q = query(target);
                U3Prover.Store st = stores.get(q.getOrDefault("s", ""));
                byte[] body;
                String extra = "";
                if (path.equals("/ping")) body = "pong".getBytes(StandardCharsets.US_ASCII);
                else if (st == null) body = null;
                else if (path.equals("/bundle")) body = st.file("bundle" + q.getOrDefault("v", "") + ".bin");
                else if (path.equals("/file")) {
                    String f = q.getOrDefault("f", "");
                    body = f.matches("[A-Za-z0-9_.\\-]+") && Files.exists(st.dir.resolve(f)) ? st.file(f) : null;
                } else if (path.equals("/pages")) {
                    int n = m.body.length / 32;
                    StandaloneVerifier.Out o = new StandaloneVerifier.Out();
                    for (int i = 0; i < n; i++) {
                        byte[] pg = st.raw.get(ByteBuffer.wrap(m.body, i * 32, 32).slice());
                        o.bytes(pg == null ? new byte[0] : pg);
                    }
                    body = o.done();
                } else if (path.equals("/prove")) {
                    String v = q.getOrDefault("v", "");
                    StandaloneVerifier.Epoch ep = epochs.get(st.name + v);
                    if (ep == null) {
                        StandaloneVerifier.Result r = StandaloneVerifier.verifyBundle(st.file("trust.bin"), st.file("bundle" + v + ".bin"), -1, null);
                        if (r.code != 0) throw new IOException("the store's own bundle does not verify: " + r.code);
                        epochs.put(st.name + v, ep = r.epoch);
                    }
                    int pad = Integer.parseInt(q.getOrDefault("pad", "0"));
                    byte[] req = m.body;
                    if (pad > 0) {                         // padded request: uv length, request, zeros
                        StandaloneVerifier.Rd rd = new StandaloneVerifier.Rd(m.body);
                        req = rd.bytes();
                    }
                    long t0 = System.nanoTime();
                    U3Prover.Outcome oc = U3Prover.prove(ep, StandaloneVerifier.decRequest(req), q.getOrDefault("st", "S1H"), st);
                    long t1 = System.nanoTime();
                    if (oc.failed) body = null;
                    else if (pad == 0) body = oc.cert;
                    else {
                        int pagesInCert = oc.pages;
                        int bucket = Integer.highestOneBit(Math.max(1, pagesInCert) * 2 - 1);     // next power of two
                        StandaloneVerifier.Out o = new StandaloneVerifier.Out();
                        o.bytes(oc.cert);
                        int size = bucket * pad + 64;
                        body = Arrays.copyOf(o.done(), Math.max(size, o.n));
                    }
                    // Diagnostic headers. In a padded response they are fixed-width: a decimal of varying
                    // length would put the proving time and the page count back into the size channel
                    // (measured in the first A1 run: one byte, and the number of distinct sizes doubled).
                    extra = pad > 0 && !q.containsKey("vw") ? String.format("X-Prove-Ns: %012d\r\nX-Pages: %06d\r\n", t1 - t0, oc.pages)
                                    : "X-Prove-Ns: " + (t1 - t0) + "\r\nX-Pages: " + oc.pages + "\r\n";
                    long pace = Long.parseLong(q.getOrDefault("pace", "0"));
                    if (pace > 0) sleepUntil(arrived + pace * 1_000_000L);
                } else body = null;
                if (body == null) writeMsg(out, "HTTP/1.1 404 Not Found", "", new byte[0]);
                else writeMsg(out, "HTTP/1.1 200 OK", extra, body);
            }
        } catch (Exception e) {
            // a client that closes mid-request ends the connection; nothing to report
        }
    }

    static void sleepUntil(long deadlineNs) {
        while (true) {
            long left = deadlineNs - System.nanoTime();
            if (left <= 0) return;
            if (left > 2_000_000L) LockSupport.parkNanos(left - 1_500_000L);
            else Thread.onSpinWait();
        }
    }

    // ------------------------------------------------------------------ round-trip-time emulator
    /** Forwards TCP both ways and delays every chunk by rtt/2; the first client chunk waits one more
     *  round trip, standing for the TCP handshake that the loopback interface hides. */
    static void relay(int listen, String host, int port, double rttMs) throws IOException {
        long oneWay = (long) (rttMs * 500_000.0);
        try (ServerSocket ss = new ServerSocket()) {
            ss.setReuseAddress(true);
            ss.bind(new InetSocketAddress(System.getProperty("u3.bind", "127.0.0.1"), listen), 512);
            System.out.println("READY relay=" + listen + " rtt_ms=" + rttMs);
            System.out.flush();
            while (true) {
                Socket a = ss.accept();
                Thread t = new Thread(() -> {
                    try {
                        Socket b = new Socket();
                        b.setTcpNoDelay(true);
                        a.setTcpNoDelay(true);
                        b.connect(new InetSocketAddress(host, port));
                        pump(a, b, oneWay, 2 * oneWay);
                        pump(b, a, oneWay, 0);
                    } catch (IOException e) {
                        try { a.close(); } catch (IOException x) { }
                    }
                });
                t.setDaemon(true);
                t.start();
            }
        }
    }

    static void pump(Socket from, Socket to, long delayNs, long firstExtraNs) {
        ConcurrentLinkedQueue<Object[]> q = new ConcurrentLinkedQueue<>();
        Thread reader = new Thread(() -> {
            byte[] buf = new byte[1 << 16];
            boolean first = true;
            try {
                InputStream in = from.getInputStream();
                int n;
                while ((n = in.read(buf)) > 0) {
                    q.add(new Object[] {System.nanoTime() + delayNs + (first ? firstExtraNs : 0), Arrays.copyOf(buf, n)});
                    first = false;
                }
            } catch (IOException e) {
                // fall through to the end marker
            }
            q.add(new Object[] {System.nanoTime() + delayNs, null});
        });
        Thread writer = new Thread(() -> {
            try {
                OutputStream out = to.getOutputStream();
                while (true) {
                    Object[] item = q.poll();
                    if (item == null) { LockSupport.parkNanos(50_000L); continue; }
                    sleepUntil((Long) item[0]);
                    if (item[1] == null) break;
                    out.write((byte[]) item[1]);
                    out.flush();
                }
            } catch (IOException e) {
                // closed by the peer
            }
            try { to.setSoLinger(true, 0); to.close(); } catch (IOException e) { }
            try { from.setSoLinger(true, 0); from.close(); } catch (IOException e) { }
        });
        reader.setDaemon(true);
        writer.setDaemon(true);
        reader.start();
        writer.start();
    }

    // ------------------------------------------------------------------ client
    static final class Conn implements AutoCloseable, U3Prover.Source {
        final CountingSocket raw = new CountingSocket();
        final SSLSocket ssl;
        final InputStream in;
        final OutputStream out;
        final String store;
        long appUp, appDown, handshakeIn, handshakeOut;
        int roundTrips;

        Conn(SSLContext ctx, String host, int port, String store) throws IOException {
            this.store = store;
            raw.setTcpNoDelay(true);
            raw.connect(new InetSocketAddress(host, port));
            ssl = (SSLSocket) ctx.getSocketFactory().createSocket(raw, host, port, true);
            ssl.setEnabledProtocols(new String[] {"TLSv1.3"});
            ssl.startHandshake();
            handshakeIn = raw.bytesIn;
            handshakeOut = raw.bytesOut;
            in = new BufferedInputStream(ssl.getInputStream(), 1 << 16);
            out = ssl.getOutputStream();
        }

        Msg call(String method, String target, byte[] body) throws IOException {
            appUp += writeMsg(out, method + " " + target + " HTTP/1.1", "Host: u3\r\n", body);
            Msg m = readMsg(in);
            if (m == null || !m.line.contains(" 200 ")) throw new IOException("request failed: " + target + " -> " + (m == null ? "closed" : m.line));
            appDown += m.wireBytes;
            roundTrips++;
            return m;
        }

        @Override
        public byte[][] fetch(List<byte[]> hashes) throws IOException {
            byte[] body = new byte[hashes.size() * 32];
            for (int i = 0; i < hashes.size(); i++) System.arraycopy(hashes.get(i), 0, body, i * 32, 32);
            Msg m = call("POST", "/pages?s=" + store, body);
            byte[][] out2 = new byte[hashes.size()][];
            try {
                StandaloneVerifier.Rd r = new StandaloneVerifier.Rd(m.body);
                for (int i = 0; i < out2.length; i++) {
                    byte[] pg = r.bytes();
                    out2[i] = pg.length == 0 ? null : pg;
                }
            } catch (StandaloneVerifier.Bad e) {
                throw new IOException("malformed page batch");
            }
            return out2;
        }

        /** Abortive close (RST): the measurement is over, and tens of thousands of short connections
         *  must not sit in TIME_WAIT and exhaust the ephemeral ports of the client. */
        @Override
        public void close() {
            try { raw.setSoLinger(true, 0); } catch (IOException e) { }
            try { raw.close(); } catch (IOException e) { }
        }
    }

    static String stat(long[] v, int n) {
        long[] s = Arrays.copyOf(v, n);
        Arrays.sort(s);
        double sum = 0;
        for (long x : s) sum += x;
        return "{\"p50\":" + s[StandaloneVerifier.rank(n, 50)] + ",\"p95\":" + s[StandaloneVerifier.rank(n, 95)] + ",\"p99\":"
                + s[StandaloneVerifier.rank(n, 99)] + ",\"mean\":" + String.format(java.util.Locale.ROOT, "%.1f", sum / n) + ",\"min\":" + s[0]
                + ",\"max\":" + s[n - 1] + "}";
    }

    static String mean(long[] v, int n) {
        double s = 0;
        for (int i = 0; i < n; i++) s += v[i];
        return String.format(java.util.Locale.ROOT, "%.3f", s / n);
    }

    /** One cell of E4: store | strategy | bundle variant | TLS mode | requests | warm-up | label.
     *  strategy: B0, S0, S1H, S2 (lazy, pages over the network) or ONESHOT (server-side prover). */
    static String cell(Path root, String host, int port, String pin, String spec, boolean perRequest) throws Exception {
        String[] f = spec.split("\\|", -1);
        String store = f[0], strategy = f[1], variant = f[2], mode = f[3], label = f[6];
        int n = Integer.parseInt(f[4]), warm = Integer.parseInt(f[5]);
        int pad = f.length > 7 && !f[7].isEmpty() ? Integer.parseInt(f[7]) : 0;
        long pace = f.length > 8 && !f[8].isEmpty() ? Long.parseLong(f[8]) : 0;
        int reqPad = f.length > 9 && !f[9].isEmpty() ? Integer.parseInt(f[9]) : 0;
        boolean varHeaders = f.length > 10 && f[10].equals("vw");     // ablation: decimal diagnostic headers in a padded response
        Path dir = root.resolve(store);
        List<byte[]> reqs = StandaloneVerifier.records(Files.readAllBytes(dir.resolve("requests.bin")));
        byte[] trust = Files.readAllBytes(dir.resolve("trust.bin"));
        SSLContext shared = clientContext(pin);
        StandaloneVerifier.Epoch ep;
        long bundleBytes, bundleWire, bundleNs;
        try (Conn c = new Conn(shared, host, port, store)) {
            long t0 = System.nanoTime();
            byte[] bundle = c.call("GET", "/bundle?s=" + store + "&v=" + variant, new byte[0]).body;
            StandaloneVerifier.Result r = StandaloneVerifier.verifyBundle(trust, bundle, -1, null);
            bundleNs = System.nanoTime() - t0;
            if (r.code != 0) throw new IOException("bundle rejected: " + r.code);
            ep = r.epoch;
            bundleBytes = bundle.length;
            bundleWire = c.raw.bytesIn;
        }
        int total = warm + n;
        long[] lat = new long[n], rounds = new long[n], pages = new long[n], appUp = new long[n], appDown = new long[n],
                wireUp = new long[n], wireDown = new long[n], verifyNs = new long[n], hsIn = new long[n], proveNs = new long[n],
                dec = new long[n];
        int wrong = 0, failed = 0, fallback = 0;
        Conn keep = mode.equals("keepalive") ? new Conn(shared, host, port, store) : null;
        for (int i = 0; i < total; i++) {
            byte[] rec = reqs.get((int) ((i * 7919L) % reqs.size()));      // a fixed pseudo-random order: any prefix is a fair sample
            int want = rec[0];
            byte[] rq = Arrays.copyOfRange(rec, 1, rec.length);
            StandaloneVerifier.Request q = StandaloneVerifier.decRequest(rq);
            SSLContext cctx = mode.equals("cold") ? clientContext(pin) : shared;     // cold: an empty session cache
            long t0 = System.nanoTime();
            Conn c = keep != null ? keep : new Conn(cctx, host, port, store);
            long u0 = c.appUp, d0 = c.appDown, wu0 = keep != null ? c.raw.bytesOut : 0, wd0 = keep != null ? c.raw.bytesIn : 0;
            int rt0 = c.roundTrips, decision, npages;
            long vns = 0, pns = 0;
            try {
                if (strategy.equals("PING")) {
                    c.call("GET", "/ping", new byte[0]);
                    decision = want;
                    npages = 0;
                } else if (strategy.equals("ONESHOT")) {
                    byte[] body = rq;
                    if (reqPad > 0) {
                        StandaloneVerifier.Out o = new StandaloneVerifier.Out();
                        o.bytes(rq);
                        // a request is padded to reqPad times a power of two (one size for most stores)
                        int blocks = Integer.highestOneBit(Math.max(1, (o.n + reqPad - 1) / reqPad) * 2 - 1);
                        body = Arrays.copyOf(o.done(), blocks * reqPad);
                    }
                    Msg m = c.call("POST", "/prove?s=" + store + "&v=" + variant + "&st=S1H" + (pad > 0 ? "&pad=" + pad : "")
                            + (pace > 0 ? "&pace=" + pace : "") + (varHeaders ? "&vw=1" : ""), body);
                    byte[] cert = m.body;
                    if (pad > 0) cert = new StandaloneVerifier.Rd(m.body).bytes();
                    long v0 = System.nanoTime();
                    StandaloneVerifier.Result r = StandaloneVerifier.verifyCert(ep, cert, rq);
                    vns = System.nanoTime() - v0;
                    decision = r.code == 0 ? r.decision : -1;
                    npages = Integer.parseInt(m.headers.getOrDefault("x-pages", "0"));
                    pns = Long.parseLong(m.headers.getOrDefault("x-prove-ns", "0"));
                } else {
                    U3Prover.Outcome oc = U3Prover.prove(ep, q, strategy, c);
                    decision = oc.failed ? -1 : oc.decision;
                    npages = oc.pages;
                    fallback += oc.fallbackSteps;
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
                rounds[k] = c.roundTrips - rt0;
                pages[k] = npages;
                appUp[k] = c.appUp - u0;
                appDown[k] = c.appDown - d0;
                wireUp[k] = c.raw.bytesOut - wu0;
                wireDown[k] = c.raw.bytesIn - wd0;
                verifyNs[k] = vns / 1000;
                proveNs[k] = pns / 1000;
                hsIn[k] = keep != null ? 0 : c.handshakeIn;
                dec[k] = decision;
            }
        }
        if (keep != null) keep.close();
        StringBuilder sb = new StringBuilder();
        sb.append("{\"store\":\"").append(store).append("\",\"strategy\":\"").append(strategy).append("\",\"variant\":\"").append(variant)
          .append("\",\"tls\":\"").append(mode).append("\",\"label\":\"").append(label).append("\",\"n\":").append(n)
          .append(",\"wrong\":").append(wrong).append(",\"failed\":").append(failed).append(",\"b0_fallback_steps\":").append(fallback)
          .append(",\"latency_us\":").append(stat(lat, n)).append(",\"round_trips\":").append(mean(rounds, n))
          .append(",\"pages\":").append(mean(pages, n)).append(",\"app_bytes_up\":").append(mean(appUp, n))
          .append(",\"app_bytes_down\":").append(mean(appDown, n)).append(",\"wire_bytes_up\":").append(mean(wireUp, n))
          .append(",\"wire_bytes_down\":").append(mean(wireDown, n)).append(",\"handshake_bytes_in\":").append(mean(hsIn, n))
          .append(",\"verify_us\":").append(mean(verifyNs, n)).append(",\"server_prove_us\":").append(mean(proveNs, n))
          .append(",\"bundle_bytes\":").append(bundleBytes).append(",\"bundle_wire_bytes_in\":").append(bundleWire)
          .append(",\"bundle_fetch_and_verify_us\":").append(bundleNs / 1000);
        if (perRequest) {
            sb.append(",\"per_request\":{\"decision\":").append(Arrays.toString(Arrays.copyOf(dec, n)).replace(" ", ""))
              .append(",\"wire_down\":").append(Arrays.toString(Arrays.copyOf(wireDown, n)).replace(" ", ""))
              .append(",\"wire_up\":").append(Arrays.toString(Arrays.copyOf(wireUp, n)).replace(" ", ""))
              .append(",\"app_down\":").append(Arrays.toString(Arrays.copyOf(appDown, n)).replace(" ", ""))
              .append(",\"latency_us\":").append(Arrays.toString(Arrays.copyOf(lat, n)).replace(" ", ""))
              .append(",\"pages\":").append(Arrays.toString(Arrays.copyOf(pages, n)).replace(" ", "")).append("}");
        }
        return sb.append("}").toString();
    }

    static void cells(String[] a, boolean perRequest) throws Exception {
        Path root = Paths.get(a[1]);
        String host = a[2], pin = pinOf(a[4]);
        int port = Integer.parseInt(a[3]), threads = Integer.parseInt(a[7]);
        List<String> specs = new ArrayList<>();
        for (String ln : Files.readAllLines(Paths.get(a[5]), StandardCharsets.UTF_8)) if (!ln.isBlank()) specs.add(ln.trim());
        ExecutorService pool = Executors.newFixedThreadPool(threads);
        List<Future<String>> fs = new ArrayList<>();
        for (String spec : specs)
            fs.add(pool.submit(() -> {
                try {
                    return cell(root, host, port, pin, spec, perRequest);
                } catch (Exception e) {
                    return "{\"spec\":\"" + spec.replace("\"", "'") + "\",\"error\":\"" + String.valueOf(e).replace("\"", "'").replace("\\", "/") + "\"}";
                }
            }));
        try (PrintStream out = new PrintStream(Files.newOutputStream(Paths.get(a[6])), false, "UTF-8")) {
            for (Future<String> fu : fs) out.println(fu.get());
        }
        pool.shutdown();
    }

    /** E5: pull one file over a fresh TLS 1.3 connection, `reps` times; prints one JSON line. */
    static void fetch(String host, int port, String pin, String target, int reps) throws Exception {
        long[] us = new long[reps], wire = new long[reps];
        long size = 0;
        for (int i = 0; i < reps; i++) {
            long t0 = System.nanoTime();
            try (Conn c = new Conn(clientContext(pin), host, port, "")) {
                size = c.call("GET", target, new byte[0]).body.length;
                us[i] = (System.nanoTime() - t0) / 1000;
                wire[i] = c.raw.bytesIn;
            }
        }
        System.out.println("{\"target\":\"" + target + "\",\"bytes\":" + size + ",\"wire_bytes_in\":" + mean(wire, reps) + ",\"us\":" + stat(us, reps) + "}");
    }

    public static void main(String[] a) throws Exception {
        if (a.length >= 4 && a[0].equals("server")) server(Paths.get(a[1]), Integer.parseInt(a[2]), Paths.get(a[3]), Arrays.asList(a).subList(4, a.length));
        else if (a.length == 5 && a[0].equals("relay")) relay(Integer.parseInt(a[1]), a[2], Integer.parseInt(a[3]), Double.parseDouble(a[4]));
        else if (a.length == 8 && a[0].equals("e4")) cells(a, false);
        else if (a.length == 8 && a[0].equals("a1")) cells(a, true);
        else if (a.length == 2 && a[0].equals("pin")) System.out.println(pinOf(a[1]));
        else if (a.length == 6 && a[0].equals("fetch")) fetch(a[1], Integer.parseInt(a[2]), pinOf(a[3]), a[4], Integer.parseInt(a[5]));
        else {
            System.err.println("usage: U3Net server|relay|e4|a1|fetch ... (see the class comment)");
            System.exit(2);
        }
    }
}
