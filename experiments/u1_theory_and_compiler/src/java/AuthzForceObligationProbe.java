import java.io.File;
import java.io.Serializable;
import java.io.StringReader;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.List;

import jakarta.xml.bind.Unmarshaller;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.Advice;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.AttributeAssignment;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.Obligation;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.Request;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.Response;
import oasis.names.tc.xacml._3_0.core.schema.wd_17.Result;
import org.ow2.authzforce.core.pdp.api.io.PdpEngineInoutAdapter;
import org.ow2.authzforce.core.pdp.impl.PdpEngineConfiguration;
import org.ow2.authzforce.core.pdp.impl.io.PdpEngineAdapters;
import org.ow2.authzforce.xacml.Xacml3JaxbHelper;

/**
 * U1 probe, unchanged from U0 (read-only use of the sealed AuthzForce Core 21.0.1 jars): like the Milestone 1
 * AuthzForceBatchOracle, but every output line also lists the obligations and advice the
 * engine returns, in the order it returns them.
 *
 * Run with src/java as working directory and relative ASCII paths only:
 *   java -Dfile.encoding=UTF-8 -cp "<authzforce_jars>\lib\*;classes_authzforce" AuthzForceObligationProbe
 *        pdp.xml requests.txt out.txt
 *
 * Output line: Permit|Deny|NotApplicable|Indeterminate TAB status TAB obligations TAB advice,
 * items printed as id{attributeId=value;...} and separated by U+001E.
 */
public final class AuthzForceObligationProbe {
    private static String clean(String s) {
        return String.valueOf(s).replace('\t', ' ').replace('\n', ' ').replace('\r', ' ')
                .replace('\u001e', ' ').replace('\u001f', ' ').replace('\u001d', ' ').trim();
    }

    private static String assignments(List<AttributeAssignment> list) {
        StringBuilder sb = new StringBuilder("{");
        if (list != null) {
            for (AttributeAssignment a : list) {
                StringBuilder v = new StringBuilder();
                for (Serializable s : a.getContent()) {
                    v.append(String.valueOf(s));
                }
                sb.append(clean(a.getAttributeId())).append('\u001d').append(clean(v.toString())).append('\u001f');
            }
        }
        return sb.append('}').toString();
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 3) {
            System.err.println("usage: AuthzForceObligationProbe pdp.xml requests.txt out.txt");
            System.exit(2);
        }
        PdpEngineConfiguration conf = PdpEngineConfiguration.getInstance(new File(args[0]).getPath());
        List<String> lines = Files.readAllLines(Paths.get(args[1]), StandardCharsets.UTF_8);
        Unmarshaller um = Xacml3JaxbHelper.createXacml3Unmarshaller();
        int count = 0;
        try (PdpEngineInoutAdapter<Request, Response> pdp = PdpEngineAdapters.newXacmlJaxbInoutAdapter(conf);
             Writer out = Files.newBufferedWriter(Paths.get(args[2]), StandardCharsets.UTF_8)) {
            for (String line : lines) {
                if (line.trim().isEmpty()) {
                    continue;
                }
                String row;
                try {
                    Request req = (Request) um.unmarshal(new StringReader(line));
                    Response resp = pdp.evaluate(req);
                    Result r = resp.getResults().get(0);
                    String code = (r.getStatus() == null || r.getStatus().getStatusCode() == null)
                            ? "" : r.getStatus().getStatusCode().getValue();
                    StringBuilder obs = new StringBuilder();
                    if (r.getObligations() != null) {
                        for (Obligation o : r.getObligations().getObligations()) {
                            if (obs.length() > 0) {
                                obs.append('\u001e');
                            }
                            obs.append(clean(o.getObligationId())).append(assignments(o.getAttributeAssignments()));
                        }
                    }
                    StringBuilder adv = new StringBuilder();
                    if (r.getAssociatedAdvice() != null) {
                        for (Advice a : r.getAssociatedAdvice().getAdvices()) {
                            if (adv.length() > 0) {
                                adv.append('\u001e');
                            }
                            adv.append(clean(a.getAdviceId())).append(assignments(a.getAttributeAssignments()));
                        }
                    }
                    row = r.getDecision().value() + "\t" + code + "\t" + obs + "\t" + adv;
                } catch (Exception e) {
                    row = "ERROR\t" + e.getClass().getSimpleName() + ": " + clean(String.valueOf(e.getMessage())) + "\t\t";
                }
                out.write(row);
                out.write("\n");
                count++;
            }
        }
        System.err.println("evaluated " + count + " requests");
    }
}
