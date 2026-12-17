import java.io.IOException;
import java.math.BigInteger;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.security.KeyPair;
import java.security.KeyPairGenerator;
import java.security.PrivateKey;
import java.security.Signature;
import java.security.interfaces.EdECPublicKey;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Base64;
import java.util.List;
import java.util.Locale;
import java.util.Random;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;
import java.util.concurrent.locks.LockSupport;

/**
 * E6, the certificate side: readers prove and verify against an immutable, content-addressed
 * page store while one publisher thread publishes live epochs.  No reader takes a lock: an
 * epoch is one reference to a verified manifest, pages are only ever added.
 *
 *   closed <store dir> <epochs file> <readers> <period ms> <seconds>
 *   open   <store dir> <epochs file> <arrival rate per second> <period ms> <seconds>     (one server thread)
 *
 * epochs file: records "M" + manifest bytes (unsigned), each followed by records "P" + hash + page
 * for the pages that epoch adds.  At publication time the publisher inserts the pages, signs the
 * manifest (Ed25519), appends it to an RFC 9162 log, signs the checkpoint, collects three witness
 * cosignatures, and the result is checked by StandaloneVerifier.verifyBundle against the previous
 * checkpoint (consistency proof) before readers see it.     Output: one JSON line.
 */
final class U3Live {
    private U3Live() { }

    static byte[] rawPk(KeyPair kp) {
        EdECPublicKey pk = (EdECPublicKey) kp.getPublic();
        byte[] y = pk.getPoint().getY().toByteArray(), out = new byte[32];
        for (int i = 0; i < y.length && i < 32; i++) out[i] = y[y.length - 1 - i];
        if (pk.getPoint().isXOdd()) out[31] |= (byte) 0x80;
        return out;
    }

    static byte[] sign(PrivateKey k, byte[] msg) throws Exception {
        Signature s = Signature.getInstance("Ed25519");
        s.initSign(k);
        s.update(msg);
        return s.sign();
    }

    // ---- RFC 9162 tree, prover side
    static int split(int n) {
        int k = 1;
        while (k * 2 < n) k *= 2;
        return k;
    }

    static byte[] mth(List<byte[]> leaves, int lo, int hi) {
        if (hi - lo == 1) return leaves.get(lo);
        int k = split(hi - lo);
        return StandaloneVerifier.node(mth(leaves, lo, lo + k), mth(leaves, lo + k, hi));
    }

    static List<byte[]> inclusion(List<byte[]> leaves, int m, int n) {
        List<byte[]> out = new ArrayList<>();
        int lo = 0, hi = n;
        while (hi - lo > 1) {
            int k = split(hi - lo);
            if (m < lo + k) { out.add(0, mth(leaves, lo + k, hi)); hi = lo + k; }
            else { out.add(0, mth(leaves, lo, lo + k)); lo = lo + k; }
        }
        return out;
    }

    static List<byte[]> subproof(List<byte[]> leaves, int m, int lo, int hi, boolean b) {
        List<byte[]> out = new ArrayList<>();
        if (m == hi - lo) {
            if (!b) out.add(mth(leaves, lo, hi));
            return out;
        }
        int k = split(hi - lo);
        if (m <= k) {
            out.addAll(subproof(leaves, m, lo, lo + k, b));
            out.add(mth(leaves, lo + k, hi));
        } else {
            out.addAll(subproof(leaves, m - k, lo + k, hi, false));
            out.add(mth(leaves, lo, lo + k));
        }
        return out;
    }

    static final String ORIGIN = "u3.example/live-log";
    static final String[] WITNESS = {"w1.u3.example/witness", "w2.u3.example/witness", "w3.u3.example/witness"};

    static String sigLine(String name, int typ, byte[] pk, byte[] body) {
        byte[] id = StandaloneVerifier.keyId(name.getBytes(StandardCharsets.UTF_8), typ, pk);
        return "— " + name + " " + Base64.getEncoder().encodeToString(StandaloneVerifier.cat(id, body)) + "\n";
    }

    static String stat(long[] v, int n) {
        if (n == 0) return "null";
        long[] s = Arrays.copyOf(v, n);
        Arrays.sort(s);
        double sum = 0, sq = 0;
        for (long x : s) { sum += x; sq += (double) x * x; }
        return String.format(Locale.ROOT, "{\"n\":%d,\"p50\":%d,\"p95\":%d,\"p99\":%d,\"p999\":%d,\"mean\":%.2f,\"second_moment\":%.2f,\"min\":%d,\"max\":%d}",
                n, s[StandaloneVerifier.rank(n, 50)], s[StandaloneVerifier.rank(n, 95)], s[StandaloneVerifier.rank(n, 99)],
                s[Math.min(n - 1, (int) (0.999 * n))], sum / n, sq / n, s[0], s[n - 1]);
    }

    public static void main(String[] a) throws Exception {
        boolean open = a[0].equals("open");
        U3Prover.Store store = new U3Prover.Store(Paths.get(a[1]));
        List<byte[]> recs = StandaloneVerifier.records(Files.readAllBytes(Paths.get(a[2])));
        List<byte[]> manifests = new ArrayList<>();
        List<List<byte[]>> added = new ArrayList<>();
        for (byte[] r : recs) {
            if (r[0] == 'M') {
                manifests.add(Arrays.copyOfRange(r, 1, r.length));
                added.add(new ArrayList<>());
            } else added.get(added.size() - 1).add(Arrays.copyOfRange(r, 1, r.length));
        }
        double rate = open ? Double.parseDouble(a[3]) : 0;
        int readers = open ? 1 : Integer.parseInt(a[3]);
        long periodNs = Long.parseLong(a[4]) * 1_000_000L, durNs = Long.parseLong(a[5]) * 1_000_000_000L;
        List<byte[]> reqRecs = store.requests();
        int nreq = reqRecs.size();
        byte[][] reqBytes = new byte[nreq][];
        StandaloneVerifier.Request[] reqs = new StandaloneVerifier.Request[nreq];
        for (int i = 0; i < nreq; i++) {
            reqBytes[i] = Arrays.copyOfRange(reqRecs.get(i), 1, reqRecs.get(i).length);
            reqs[i] = StandaloneVerifier.decRequest(reqBytes[i]);
        }
        // keys of this run: publisher, log, three witnesses (threshold two)
        KeyPairGenerator g = KeyPairGenerator.getInstance("Ed25519");
        KeyPair pub = g.generateKeyPair(), log = g.generateKeyPair();
        KeyPair[] wit = {g.generateKeyPair(), g.generateKeyPair(), g.generateKeyPair()};
        StandaloneVerifier.Out t = new StandaloneVerifier.Out();
        t.raw(new byte[] {'C', 'H', 'T', '2'});
        t.raw(rawPk(pub));
        t.u8(1);
        t.bytes(ORIGIN.getBytes(StandardCharsets.UTF_8));
        t.raw(rawPk(log));
        t.u8(2);
        t.u8(3);
        for (int i = 0; i < 3; i++) { t.bytes(WITNESS[i].getBytes(StandardCharsets.UTF_8)); t.raw(rawPk(wit[i])); }
        byte[] trust = t.done();
        List<byte[]> leaves = new ArrayList<>();
        AtomicReference<StandaloneVerifier.Epoch> ref = new AtomicReference<>();
        long[] pin = {-1};
        byte[][] pinRoot = {null};
        List<long[]> pubStats = new ArrayList<>();          // {wall ns, cpu ns, pages added, bundle bytes, verify ns}

        java.util.function.IntConsumer publish = e -> {
            try {
                java.lang.management.ThreadMXBean mx = java.lang.management.ManagementFactory.getThreadMXBean();
                long t0 = System.nanoTime(), c0 = mx.getCurrentThreadCpuTime();
                for (byte[] hp : added.get(e)) {
                    byte[] pg = Arrays.copyOfRange(hp, 32, hp.length);
                    byte[] h = Arrays.copyOf(hp, 32);
                    if (!Arrays.equals(StandaloneVerifier.pageHash(pg), h)) throw new IOException("epoch page does not match its hash");
                    store.raw.putIfAbsent(ByteBuffer.wrap(h), pg);
                }
                byte[] man = manifests.get(e);
                byte[] sig = sign(pub.getPrivate(), StandaloneVerifier.cat(StandaloneVerifier.SIGN_CONTEXT, man));
                leaves.add(StandaloneVerifier.sha256(StandaloneVerifier.D_LEAF, man));
                int size = leaves.size();
                byte[] root = mth(leaves, 0, size);
                String text = ORIGIN + "\n" + size + "\n" + Base64.getEncoder().encodeToString(root) + "\n";
                byte[] tb = text.getBytes(StandardCharsets.UTF_8);
                StringBuilder note = new StringBuilder(text).append("\n");
                note.append(sigLine(ORIGIN, 1, rawPk(log), sign(log.getPrivate(), tb)));
                long now = System.currentTimeMillis() / 1000;
                for (int i = 0; i < 3; i++) {
                    byte[] msg = StandaloneVerifier.cat(("cosignature/v1\ntime " + now + "\n").getBytes(StandardCharsets.US_ASCII), tb);
                    byte[] ts = ByteBuffer.allocate(8).putLong(now).array();
                    note.append(sigLine(WITNESS[i], 4, rawPk(wit[i]), StandaloneVerifier.cat(ts, sign(wit[i].getPrivate(), msg))));
                }
                StandaloneVerifier.Out b = new StandaloneVerifier.Out();
                b.raw(new byte[] {'C', 'H', 'B', '2'});
                b.bytes(man);
                b.raw(sig);
                b.u8(1);
                b.bytes(note.toString().getBytes(StandardCharsets.UTF_8));
                b.uv(size - 1);
                List<byte[]> inc = inclusion(leaves, size - 1, size);
                b.u8(inc.size());
                for (byte[] h : inc) b.raw(h);
                if (pin[0] > 0) {
                    List<byte[]> cons = pin[0] == size ? new ArrayList<>() : subproof(leaves, (int) pin[0], 0, size, true);
                    b.u8(1);
                    b.uv(pin[0]);
                    b.u8(cons.size());
                    for (byte[] h : cons) b.raw(h);
                } else b.u8(0);
                byte[] bundle = b.done();
                long v0 = System.nanoTime();
                StandaloneVerifier.Result r = StandaloneVerifier.verifyBundle(trust, bundle, pin[0], pinRoot[0]);
                long v1 = System.nanoTime();
                if (r.code != 0) throw new IOException("published bundle rejected: " + r.code);
                pin[0] = r.epoch.pinSize;
                pinRoot[0] = r.epoch.pinRoot;
                ref.set(r.epoch);
                synchronized (pubStats) {
                    pubStats.add(new long[] {System.nanoTime() - t0, mx.getCurrentThreadCpuTime() - c0, added.get(e).size(), bundle.length, v1 - v0});
                }
            } catch (Exception ex) {
                throw new RuntimeException(ex);
            }
        };
        publish.accept(0);
        // warm-up on epoch 0
        long bad = 0;
        for (int w = 0; w < 6000; w++) {
            U3Prover.Outcome oc = U3Prover.prove(ref.get(), reqs[w % nreq], "S1H", store);
            if (oc.failed || StandaloneVerifier.verifyCert(ref.get(), oc.cert, reqBytes[w % nreq]).code != 0) bad++;
        }
        if (bad > 0) throw new IOException("warm-up certificates rejected: " + bad);
        synchronized (pubStats) { pubStats.clear(); }
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicLong done = new AtomicLong(), rejected = new AtomicLong();
        long start = System.nanoTime() + 200_000_000L;
        Thread publisher = new Thread(() -> {
            int e = 1;
            while (!stop.get()) {
                long due = start + (long) e * periodNs;
                while (System.nanoTime() < due && !stop.get()) LockSupport.parkNanos(Math.min(2_000_000L, Math.max(1L, due - System.nanoTime())));
                if (stop.get() || e >= manifests.size()) break;
                publish.accept(e);
                e++;
            }
        });
        publisher.setDaemon(true);
        Thread[] ts = new Thread[readers];
        List<long[]> lats = new ArrayList<>(), waits = new ArrayList<>();
        for (int r = 0; r < readers; r++) {
            final long[] lat = new long[open ? (int) (rate * durNs / 1e9 * 1.2) + 1000 : 1_500_000];
            final long[] wt = new long[open ? lat.length : 1];
            lats.add(lat);
            waits.add(wt);
            final int id = r;
            ts[r] = new Thread(() -> {
                Random rnd = new Random(20261213L + id);
                int n = 0, i = id * 7919;
                long rej = 0;
                double next = start;
                while (System.nanoTime() < start) Thread.onSpinWait();
                while (true) {
                    long arrival;
                    if (open) {
                        next += -Math.log(1.0 - rnd.nextDouble()) / rate * 1e9;
                        arrival = (long) next;
                        if (arrival - start > durNs) break;
                        while (System.nanoTime() < arrival) Thread.onSpinWait();
                    } else {
                        arrival = System.nanoTime();
                        if (arrival - start > durNs) break;
                    }
                    int k = Math.floorMod(i++, nreq);
                    long began = System.nanoTime();
                    StandaloneVerifier.Epoch ep = ref.get();
                    U3Prover.Outcome oc = U3Prover.prove(ep, reqs[k], "S1H", store);
                    if (oc.failed || StandaloneVerifier.verifyCert(ep, oc.cert, reqBytes[k]).code != 0) rej++;
                    long end = System.nanoTime();
                    if (n < lat.length - 1) {
                        lat[n] = end - arrival;
                        if (open) wt[n] = began - arrival;
                    }
                    n++;
                }
                done.addAndGet(n);
                rejected.addAndGet(rej);
                lat[lat.length - 1] = Math.min(n, lat.length - 1);
            });
        }
        publisher.start();
        for (Thread th : ts) th.start();
        for (Thread th : ts) th.join();
        stop.set(true);
        int total = 0;
        for (long[] l : lats) total += (int) l[l.length - 1];
        long[] all = new long[total], allw = new long[open ? total : 0];
        int k = 0;
        for (int r = 0; r < readers; r++) {
            int n = (int) lats.get(r)[lats.get(r).length - 1];
            System.arraycopy(lats.get(r), 0, all, k, n);
            if (open) System.arraycopy(waits.get(r), 0, allw, k, n);
            k += n;
        }
        long[] svc = new long[open ? total : 0];
        for (int i = 0; i < svc.length; i++) svc[i] = all[i] - allw[i];
        int np = pubStats.size();
        long[] pw = new long[np], pc = new long[np], pp = new long[np], pb = new long[np], pv = new long[np];
        for (int i = 0; i < np; i++) { pw[i] = pubStats.get(i)[0]; pc[i] = pubStats.get(i)[1]; pp[i] = pubStats.get(i)[2]; pb[i] = pubStats.get(i)[3]; pv[i] = pubStats.get(i)[4]; }
        System.out.println("{\"system\":\"cert-hier\",\"mode\":\"" + a[0] + "\",\"readers\":" + readers + ",\"rate_per_s\":" + rate
                + ",\"period_ms\":" + (periodNs / 1_000_000L) + ",\"seconds\":" + (durNs / 1_000_000_000L) + ",\"completed\":" + done.get()
                + ",\"rejected\":" + rejected.get() + ",\"throughput_per_s\":" + String.format(Locale.ROOT, "%.1f", done.get() / (durNs / 1e9))
                + ",\"sojourn_ns\":" + stat(all, total) + ",\"wait_ns\":" + stat(allw, allw.length) + ",\"service_ns\":" + stat(svc, svc.length)
                + ",\"publishes\":" + np + ",\"publish_ns\":" + stat(pw, np) + ",\"publish_cpu_ns\":" + stat(pc, np)
                + ",\"pages_added\":" + stat(pp, np) + ",\"bundle_bytes\":" + stat(pb, np) + ",\"bundle_verify_ns\":" + stat(pv, np)
                + ",\"pages_in_store\":" + store.raw.size() + "}");
        System.exit(0);
    }
}
