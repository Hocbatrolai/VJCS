import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;
import java.util.concurrent.locks.LockSupport;
import java.util.concurrent.locks.ReentrantReadWriteLock;

import org.wso2.balana.Balana;
import org.wso2.balana.PDP;
import org.wso2.balana.PDPConfig;
import org.wso2.balana.ctx.AbstractRequestCtx;
import org.wso2.balana.ctx.RequestCtxFactory;
import org.wso2.balana.finder.PolicyFinder;
import org.wso2.balana.finder.PolicyFinderModule;
import org.wso2.balana.finder.impl.FileBasedPolicyFinderModule;

/**
 * The monolithic baseline of E5 and E6: WSO2 Balana 1.2.29 (sealed jars, read only) holding the
 * whole policy in memory.
 *
 *   load   <policy.xml> <requests.txt> <reloads>
 *          time to build a PDP from the policy file, time of one evaluation (warm)
 *   closed <policy.xml> <requests.txt> <edits.txt> <scratch.xml> <rwlock|swap> <readers> <period ms> <seconds>
 *          readers evaluate in a closed loop; every period the next edited policy is written and loaded,
 *          either in place under the write lock of a read-write lock (rwlock) or beside the old PDP
 *          followed by an atomic swap of the reference (swap)
 *   open   same, one server thread, Poisson arrivals of the given rate (last argument instead of readers)
 *
 * edits.txt: one line per epoch, "find<TAB>replace", applied cumulatively to the policy text.
 * requests.txt: one XACML request per line.   Output: one JSON line.
 */
public class U3Balana {
    static PDP load(String path) {
        Set<String> locations = new HashSet<String>();
        locations.add(new File(path).getAbsolutePath());
        FileBasedPolicyFinderModule module = new FileBasedPolicyFinderModule(locations);
        PolicyFinder finder = new PolicyFinder();
        Set<PolicyFinderModule> modules = new HashSet<PolicyFinderModule>();
        modules.add(module);
        finder.setModules(modules);
        PDPConfig base = Balana.getInstance().getPdpConfig();
        return new PDP(new PDPConfig(base.getAttributeFinder(), finder, base.getResourceFinder(), false));
    }

    static int eval(PDP pdp, String line) throws Exception {
        AbstractRequestCtx request = RequestCtxFactory.getFactory().getRequestCtx(line);
        return pdp.evaluate(request).getResults().iterator().next().getDecision();
    }

    static int rank(int n, int p) {
        return Math.min(n - 1, Math.max(0, (int) ((p * (long) n + 99) / 100) - 1));
    }

    static String stat(long[] v, int n) {
        if (n == 0) return "null";
        long[] s = Arrays.copyOf(v, n);
        Arrays.sort(s);
        double sum = 0, sq = 0;
        for (long x : s) { sum += x; sq += (double) x * x; }
        return String.format(Locale.ROOT, "{\"n\":%d,\"p50\":%d,\"p95\":%d,\"p99\":%d,\"p999\":%d,\"mean\":%.2f,\"second_moment\":%.2f,\"min\":%d,\"max\":%d}",
                n, s[rank(n, 50)], s[rank(n, 95)], s[rank(n, 99)], s[Math.min(n - 1, (int) (0.999 * n))], sum / n, sq / n, s[0], s[n - 1]);
    }

    static List<String> lines(String path) throws Exception {
        List<String> out = new ArrayList<String>();
        for (String s : Files.readAllLines(Paths.get(path), StandardCharsets.UTF_8)) if (!s.trim().isEmpty()) out.add(s);
        return out;
    }

    public static void main(String[] a) throws Exception {
        if (a[0].equals("load")) {
            List<String> reqs = lines(a[2]);
            int reps = Integer.parseInt(a[3]);
            long[] loadUs = new long[reps];
            PDP pdp = null;
            long t00 = System.nanoTime();
            pdp = load(a[1]);
            int d0 = eval(pdp, reqs.get(0));
            long first = (System.nanoTime() - t00) / 1000;
            for (int i = 0; i < reps; i++) {
                long t0 = System.nanoTime();
                pdp = load(a[1]);
                eval(pdp, reqs.get(0));
                loadUs[i] = (System.nanoTime() - t0) / 1000;
            }
            int n = reqs.size();
            long[] ev = new long[n * 3];
            long sink = d0;
            for (int pass = 0; pass < 8; pass++)
                for (int i = 0; i < n; i++) {
                    long t0 = System.nanoTime();
                    sink += eval(pdp, reqs.get(i));
                    if (pass >= 5) ev[(pass - 5) * n + i] = System.nanoTime() - t0;
                }
            System.out.println("{\"engine\":\"WSO2 Balana 1.2.29\",\"policy_bytes\":" + new File(a[1]).length() + ",\"first_load_cold_jvm_us\":" + first
                    + ",\"load_us\":" + stat(loadUs, reps) + ",\"eval_ns\":" + stat(ev, ev.length) + ",\"requests\":" + n + ",\"sink\":" + sink + "}");
            return;
        }
        boolean open = a[0].equals("open");
        String text = new String(Files.readAllBytes(Paths.get(a[1])), StandardCharsets.UTF_8);
        List<String> reqs = lines(a[2]);
        List<String> edits = lines(a[3]);
        Path scratch = Paths.get(a[4]);
        boolean swap = a[5].equals("swap");
        double rate = open ? Double.parseDouble(a[6]) : 0;
        int readers = open ? 1 : Integer.parseInt(a[6]);
        long periodNs = Long.parseLong(a[7]) * 1_000_000L;
        long durNs = Long.parseLong(a[8]) * 1_000_000_000L;
        Files.write(scratch, text.getBytes(StandardCharsets.UTF_8));
        AtomicReference<PDP> ref = new AtomicReference<PDP>(load(scratch.toString()));
        ReentrantReadWriteLock lock = new ReentrantReadWriteLock(true);
        for (int w = 0; w < 4000; w++) eval(ref.get(), reqs.get(w % reqs.size()));           // warm-up
        AtomicBoolean stop = new AtomicBoolean(false);
        List<long[]> lats = new ArrayList<long[]>(), waits = new ArrayList<long[]>();
        AtomicLong done = new AtomicLong();
        List<Long> reloadNs = new ArrayList<Long>(), reloadCpuNs = new ArrayList<Long>();
        long start = System.nanoTime() + 200_000_000L;
        final String[] cur = {text};
        Thread pub = new Thread(() -> {
            int e = 0;
            java.lang.management.ThreadMXBean mx = java.lang.management.ManagementFactory.getThreadMXBean();
            while (!stop.get()) {
                long due = start + (long) (e + 1) * periodNs;
                while (System.nanoTime() < due && !stop.get()) LockSupport.parkNanos(Math.min(2_000_000L, Math.max(1L, due - System.nanoTime())));
                if (stop.get()) break;
                String[] fr = edits.get(e % edits.size()).split("\t", -1);
                cur[0] = cur[0].replace(fr[0], fr[1]);
                long t0 = System.nanoTime(), c0 = mx.getCurrentThreadCpuTime();
                try {
                    if (swap) {
                        Files.write(scratch, cur[0].getBytes(StandardCharsets.UTF_8));
                        PDP p = load(scratch.toString());
                        eval(p, reqs.get(0));
                        ref.set(p);
                    } else {
                        lock.writeLock().lock();
                        try {
                            Files.write(scratch, cur[0].getBytes(StandardCharsets.UTF_8));
                            PDP p = load(scratch.toString());
                            eval(p, reqs.get(0));
                            ref.set(p);
                        } finally {
                            lock.writeLock().unlock();
                        }
                    }
                } catch (Exception ex) {
                    throw new RuntimeException(ex);
                }
                synchronized (reloadNs) {
                    reloadNs.add(System.nanoTime() - t0);
                    reloadCpuNs.add(mx.getCurrentThreadCpuTime() - c0);
                }
                e++;
            }
        });
        pub.setDaemon(true);
        Thread[] ts = new Thread[readers];
        for (int r = 0; r < readers; r++) {
            final long[] lat = new long[open ? (int) (rate * durNs / 1e9 * 1.2) + 1000 : 1_500_000];
            final long[] wt = new long[open ? lat.length : 1];
            lats.add(lat);
            waits.add(wt);
            final int id = r;
            ts[r] = new Thread(() -> {
                Random rnd = new Random(20261213L + id);
                int n = 0, i = id * 7919;
                double next = start;
                try {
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
                        String rq = reqs.get(Math.floorMod(i++, reqs.size()));
                        long began;
                        if (swap) {
                            began = System.nanoTime();
                            eval(ref.get(), rq);
                        } else {
                            lock.readLock().lock();
                            try {
                                began = System.nanoTime();
                                eval(ref.get(), rq);
                            } finally {
                                lock.readLock().unlock();
                            }
                        }
                        long end = System.nanoTime();
                        if (n < lat.length - 1) {
                            lat[n] = end - arrival;
                            if (open) wt[n] = began - arrival;
                        }
                        n++;
                    }
                } catch (Exception ex) {
                    throw new RuntimeException(ex);
                }
                done.addAndGet(n);
                lat[lat.length - 1] = Math.min(n, lat.length - 1);
            });
        }
        pub.start();
        for (Thread t : ts) t.start();
        for (Thread t : ts) t.join();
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
        long[] rl = new long[reloadNs.size()], rc = new long[reloadNs.size()];
        for (int i = 0; i < rl.length; i++) { rl[i] = reloadNs.get(i); rc[i] = reloadCpuNs.get(i); }
        long[] svc = new long[open ? total : 0];
        for (int i = 0; i < svc.length; i++) svc[i] = all[i] - allw[i];
        System.out.println("{\"system\":\"balana-" + a[5] + "\",\"mode\":\"" + a[0] + "\",\"readers\":" + readers + ",\"rate_per_s\":" + rate
                + ",\"period_ms\":" + (periodNs / 1_000_000L) + ",\"seconds\":" + (durNs / 1_000_000_000L) + ",\"completed\":" + done.get()
                + ",\"throughput_per_s\":" + String.format(Locale.ROOT, "%.1f", done.get() / (durNs / 1e9)) + ",\"sojourn_ns\":" + stat(all, total)
                + ",\"wait_ns\":" + stat(allw, allw.length) + ",\"service_ns\":" + stat(svc, svc.length) + ",\"reloads\":" + rl.length
                + ",\"reload_ns\":" + stat(rl, rl.length) + ",\"reload_cpu_ns\":" + stat(rc, rc.length) + "}");
        System.exit(0);
    }
}
