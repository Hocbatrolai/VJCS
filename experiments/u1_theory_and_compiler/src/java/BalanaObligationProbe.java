import java.io.BufferedReader;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.InputStreamReader;
import java.io.OutputStreamWriter;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.wso2.balana.Balana;
import org.wso2.balana.ObligationResult;
import org.wso2.balana.PDP;
import org.wso2.balana.PDPConfig;
import org.wso2.balana.ctx.AbstractRequestCtx;
import org.wso2.balana.ctx.AbstractResult;
import org.wso2.balana.ctx.AttributeAssignment;
import org.wso2.balana.ctx.RequestCtxFactory;
import org.wso2.balana.ctx.ResponseCtx;
import org.wso2.balana.finder.PolicyFinder;
import org.wso2.balana.finder.PolicyFinderModule;
import org.wso2.balana.finder.impl.FileBasedPolicyFinderModule;
import org.wso2.balana.xacml3.Advice;
import org.wso2.balana.xacml3.Obligation;

/**
 * U1 probe, unchanged from U0 (read-only use of the sealed Balana 1.2.29 jars): like the Milestone 1
 * BalanaBatchOracle, but every output line also lists the obligations and advice that
 * Balana returns, in the order it returns them.
 *
 * Run with src/java as working directory and relative ASCII paths only:
 *   java -Dfile.encoding=UTF-8 -cp "<balana_jars>\*;classes_balana" BalanaObligationProbe
 *        policy.xml requests.txt out.txt
 *
 * Output line: decision code (0 P, 1 D, 2 I, 3 NA, 4 I{D}, 5 I{P}, 6 I{DP}) TAB status
 * TAB obligations TAB advice.  Each obligation or advice is printed as
 * id{attributeId=value;...} and items are separated by the character U+001E.
 */
public class BalanaObligationProbe {
    private static String clean(String s) {
        return String.valueOf(s).replace('\t', ' ').replace('\n', ' ').replace('\r', ' ')
                .replace('\u001e', ' ').replace('\u001f', ' ').replace('\u001d', ' ').trim();
    }

    private static String assignments(List<AttributeAssignment> list) {
        StringBuilder sb = new StringBuilder("{");
        if (list != null) {
            for (AttributeAssignment a : list) {
                sb.append(clean(String.valueOf(a.getAttributeId()))).append('\u001d')
                  .append(clean(a.getContent())).append('\u001f');
            }
        }
        return sb.append('}').toString();
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 3) {
            System.err.println("usage: BalanaObligationProbe policy.xml requests.txt out.txt");
            System.exit(2);
        }
        Set<String> locations = new HashSet<String>();
        locations.add(new File(args[0]).getAbsolutePath());
        FileBasedPolicyFinderModule module = new FileBasedPolicyFinderModule(locations);
        PolicyFinder finder = new PolicyFinder();
        Set<PolicyFinderModule> modules = new HashSet<PolicyFinderModule>();
        modules.add(module);
        finder.setModules(modules);
        Balana balana = Balana.getInstance();
        PDPConfig base = balana.getPdpConfig();
        PDPConfig config = new PDPConfig(base.getAttributeFinder(), finder, base.getResourceFinder(), false);
        PDP pdp = new PDP(config);

        int count = 0;
        try (BufferedReader in = new BufferedReader(new InputStreamReader(
                new FileInputStream(args[1]), StandardCharsets.UTF_8));
             PrintWriter out = new PrintWriter(new OutputStreamWriter(
                new FileOutputStream(args[2]), StandardCharsets.UTF_8))) {
            String line;
            while ((line = in.readLine()) != null) {
                if (line.trim().isEmpty()) {
                    continue;
                }
                count++;
                try {
                    AbstractRequestCtx request = RequestCtxFactory.getFactory().getRequestCtx(line);
                    ResponseCtx response = pdp.evaluate(request);
                    AbstractResult result = response.getResults().iterator().next();
                    String code = "";
                    if (result.getStatus() != null) {
                        List<String> codes = result.getStatus().getCode();
                        if (codes != null && !codes.isEmpty()) {
                            code = codes.get(0);
                        }
                    }
                    StringBuilder obs = new StringBuilder();
                    List<ObligationResult> ol = result.getObligations();
                    if (ol != null) {
                        for (ObligationResult o : ol) {
                            if (obs.length() > 0) {
                                obs.append('\u001e');
                            }
                            if (o instanceof Obligation) {
                                Obligation x = (Obligation) o;
                                obs.append(clean(String.valueOf(x.getObligationId())))
                                   .append(assignments(x.getAssignments()));
                            } else {
                                obs.append(o.getClass().getSimpleName()).append("{}");
                            }
                        }
                    }
                    StringBuilder adv = new StringBuilder();
                    List<Advice> al = result.getAdvices();
                    if (al != null) {
                        for (Advice a : al) {
                            if (adv.length() > 0) {
                                adv.append('\u001e');
                            }
                            adv.append(clean(String.valueOf(a.getAdviceId()))).append(assignments(a.getAssignments()));
                        }
                    }
                    out.println(result.getDecision() + "\t" + code + "\t" + obs + "\t" + adv);
                } catch (Exception ex) {
                    out.println("-1\t" + ex.getClass().getSimpleName() + ": "
                            + clean(String.valueOf(ex.getMessage())) + "\t\t");
                }
            }
        }
        System.out.println("evaluated " + count + " requests");
    }
}
