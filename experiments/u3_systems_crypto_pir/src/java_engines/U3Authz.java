import java.io.File;
import java.io.StringReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Locale;

import jakarta.xml.bind.Unmarshaller;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.Request;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.Response;
import org.ow2.authzforce.core.pdp.api.io.PdpEngineInoutAdapter;
import org.ow2.authzforce.core.pdp.impl.PdpEngineConfiguration;
import org.ow2.authzforce.core.pdp.impl.io.PdpEngineAdapters;
import org.ow2.authzforce.xacml.Xacml3JaxbHelper;

/**
 * E5, second monolithic baseline: OW2 AuthzForce CE 21.0.1 (sealed jars, read only).
 *   load <pdp.xml> <requests.txt> <reloads>
 * prints the time to build a PDP from its configuration (policy file included) and the time of
 * one evaluation (warm), as one JSON line.
 */
public class U3Authz {
    static String stat(long[] v, int n) {
        long[] s = Arrays.copyOf(v, n);
        Arrays.sort(s);
        double sum = 0;
        for (long x : s) sum += x;
        return String.format(Locale.ROOT, "{\"n\":%d,\"p50\":%d,\"p95\":%d,\"p99\":%d,\"mean\":%.2f,\"min\":%d,\"max\":%d}", n, s[n / 2],
                s[Math.min(n - 1, (int) (0.95 * n))], s[Math.min(n - 1, (int) (0.99 * n))], sum / n, s[0], s[n - 1]);
    }

    public static void main(String[] a) throws Exception {
        List<String> lines = new ArrayList<String>();
        for (String s : Files.readAllLines(Paths.get(a[2]), StandardCharsets.UTF_8)) if (!s.trim().isEmpty()) lines.add(s);
        int reps = Integer.parseInt(a[3]);
        Unmarshaller um = Xacml3JaxbHelper.createXacml3Unmarshaller();
        List<Request> reqs = new ArrayList<Request>();
        for (String s : lines) reqs.add((Request) um.unmarshal(new StringReader(s)));
        long t00 = System.nanoTime();
        PdpEngineInoutAdapter<Request, Response> pdp = PdpEngineAdapters.newXacmlJaxbInoutAdapter(PdpEngineConfiguration.getInstance(new File(a[1]).getPath()));
        pdp.evaluate(reqs.get(0));
        long first = (System.nanoTime() - t00) / 1000;
        long[] loadUs = new long[reps];
        for (int i = 0; i < reps; i++) {
            pdp.close();
            long t0 = System.nanoTime();
            pdp = PdpEngineAdapters.newXacmlJaxbInoutAdapter(PdpEngineConfiguration.getInstance(new File(a[1]).getPath()));
            pdp.evaluate(reqs.get(0));
            loadUs[i] = (System.nanoTime() - t0) / 1000;
        }
        int n = reqs.size();
        long[] ev = new long[n * 3];
        long sink = 0;
        for (int pass = 0; pass < 8; pass++)
            for (int i = 0; i < n; i++) {
                long t0 = System.nanoTime();
                sink += pdp.evaluate(reqs.get(i)).getResults().size();
                if (pass >= 5) ev[(pass - 5) * n + i] = System.nanoTime() - t0;
            }
        pdp.close();
        System.out.println("{\"engine\":\"OW2 AuthzForce CE 21.0.1\",\"first_load_cold_jvm_us\":" + first + ",\"load_us\":" + stat(loadUs, reps)
                + ",\"eval_ns\":" + stat(ev, ev.length) + ",\"requests\":" + n + ",\"sink\":" + sink + "}");
        System.exit(0);
    }
}
