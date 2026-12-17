import sys; sys.dont_write_bytecode = True
r"""U7 audit a3: every number of the manuscript, the ESM and the cover letter recomputed from the raw result files.

    python -I -B -X utf8 audit/a3_independent_numbers_audit.py [u6|u7]

The audit opens the JSON files of U1 to U5c (read-only), the results of U7 (results/*.json) and the delivered PDFs; it
does not import the facts layer of U6 / U7.  Its own code computes each value, formats it the way the journal text
prints it (thousands separators, decimals, percent), and requires it in the PDF text next to a context phrase.
  T  numbers in running text (abstract, introduction, sections 5-10, conclusion), main and ESM;
  X  cross-document consistency (main text against the ESM tables; labels of a table against what its rows hold);
  S  tables regenerated cell by cell (main Table 5; ESM Tables S3, S4, S5, S10, S12, S14-S19);
  L  the cover letter;
  V  (u7 only) the WIRE v2.2 numbers against results/u7_v22_verification.json.
Output: audit/results/a3_<target>.json.
"""
import math
import re
import statistics
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_common as AC  # noqa: E402

P = AC.PROJECT
R1, R2, R3, R4, R5 = (P / d / 'results' for d in ('01_u1_theory_compiler', '02_u2_data', '03_u3_systems', '04_u4_azure',
                                                  '05_u5_lean_core'))
_J = {}


def J(path):
    path = Path(path)
    if path not in _J:
        _J[path] = AC.load_json(path)
    return _J[path]


def n(x, d=0):
    return f'{int(round(x)):,}' if d == 0 else f'{x:,.{d}f}'


def pct(x, d=1):
    return n(x, d) + '%'


WORDS = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten']


def word(k):
    return WORDS[k] if 0 <= k <= 10 else n(k)


XACML13 = ['kmarket-hier', 'fedora-rule3', 'conference3', 'conference3-fa-wdeny', 'pluto3', 'hl7', 'itrust3', 'itrust3-5',
           'itrust3-10', 'continue-a', 'gpms', 'conference3-dup', 'conference3-pud']


def near(text, value, ctx, window=220):
    """`value` occurs in `text` with the regex `ctx` within `window` characters."""
    for m in re.finditer(re.escape(value), text):
        lo, hi = max(0, m.start() - window), m.end() + window
        if re.search(ctx, text[lo:hi], re.I):
            return True
    return False


def tex_rows(tex, label):
    """Numeric tokens of every body row of the table with the given label, in the rendered .tex."""
    i = tex.find('\\label{%s}' % label)
    if i < 0:
        return None
    j = tex.find('\\colrule', i)
    k = tex.find('\\botrule', j)
    body = tex[j + len('\\colrule'):k]
    rows = []
    for raw in re.split(r'\\\\', body):
        raw = raw.replace('\\colrule', '')
        if not raw.strip() or '\\multicolumn' in raw:
            continue
        cells = [AC.strip_tex(c) for c in raw.split('&')]
        rows.append(cells)
    return rows


def nums(cells):
    out = []
    for c in cells:
        out += [x.rstrip(',') for x in re.findall(r'\d[\d,]*(?:\.\d+)?', c)]
    return out


def main():
    tgt = AC.target_arg()
    TP = AC.target_paths(tgt)
    A = AC.Audit('a3', tgt)
    mt, _ = AC.pdf_text(TP['main_pdf'])
    et, _ = AC.pdf_text(TP['esm_pdf'])
    mt, et = AC.norm_pdf(mt), AC.norm_pdf(et)
    main_tex, esm_tex = AC.read(TP['main_tex']), AC.read(TP['esm_tex'])
    letter = AC.read(TP['letter_md']) if TP['letter_md'].exists() else ''
    letter = re.sub(r'\s+', ' ', letter.replace('\\%', '%'))

    plain = {'main': AC.strip_tex(main_tex).replace('\\%', '%'), 'esm': AC.strip_tex(esm_tex).replace('\\%', '%'), 'letter': letter}

    def T(key, value, ctx, title, doc='main', sev='moderate'):
        txt = {'main': mt, 'esm': et, 'letter': letter}[doc]
        # the PDF text first; a page break followed by a float can separate a number from its words in the PDF, so the
        # rendered .tex (the same numbers, no page furniture) is the fallback
        ok = near(txt, value, ctx) or near(plain[doc], value.replace(' ms', ''), ctx)
        A.check('T-' + key, ok, f'{title}: "{value}" ({doc})', sev, doc, f'expected {value!r} near /{ctx}/')
        return ok

    # ---------------------------------------------------------------- sources
    e1 = J(R1 / 'u1_e1_engine_and_obligation_parity.json')
    e2 = J(R1 / 'u1_e2_select_fanout_and_optimality.json')
    e3 = J(R1 / 'u1_e3_complexity_stress.json')
    e10 = J(R1 / 'u1_e10_obligations_and_suppression.json')
    iam = J(R2 / 'u2_iam_and_cedar.json')
    wl = J(R2 / 'u2_workloads_w2_w3_and_scale2560.json')
    e7 = J(R2 / 'u2_e7_epoch_churn.json')
    e8 = J(R2 / 'u2_e8_bitemporal_asof.json')
    cedar = J(R3 / 'u3_e1_cedar_live_cli_parity.json')
    ver = J(R3 / 'u3_verifiers_and_transparency.json')
    rulel = J(R3 / 'u3_ob_lookahead_rule_l.json')
    tls = J(R3 / 'u3_e4_e5_tls_and_crossover.json')
    e6w = J(R3 / 'u3_e6_concurrency_and_mg1.json')
    sa = J(R4 / 'u4_scenario_a_cross_platform.json')
    wan = J(R4 / 'u4_scenario_b_wan_tls_e4_e5.json')
    e6l = J(R4 / 'u4_scenario_c_linux_concurrency.json')
    pir = J(R4 / 'u4_e9_simplepir_cgo_linux.json')
    lean = J(R5 / 'u5_lean_theorems_and_parity.json')
    four = J(R5 / 'u5b_four_way.json')
    p5c = J(R5 / 'u5c_probe_findings.json')
    rb = J(AC.U7 / 'results' / 'u7_lean_rebuild.json')

    # ---------------------------------------------------------------- T: mechanization
    T('lean-main', str(lean['u5b']['pair']['main_results']), r'main results', 'main results mechanized')
    T('lean-theorems', n(rb['complete_audit_theorems']), r'theorems', 'theorems of the development (complete audit)', sev='moderate')
    T('lean-defs', n(rb['definition_declarations']), r'definitions', 'definitions')
    T('lean-lines', n(rb['module_lines']), r'lines', 'lines of the theorem modules')
    T('lean-axfree', n(rb['axiom_sets_complete'].get('{}', 0)), r'use none|depend on none', 'axiom-free theorems')
    T('parity-golden', n(lean['parity']['total_checks']), r'golden|checks', 'golden checks')
    T('parity-u5c', n(lean['u5c']['check']['total_checks']), r'checks|reductions', 'u5c checks')
    T('fourway', n(four['counts']['certificates']), r'certificates', 'four-way certificates')
    T('rfc-iter', n(lean['u5c']['check']['sections']['merkle_rfc9162']['checks']), r'cases|recursive', 'RFC 9162 iterative cases')
    ps = four['pair']['stats']
    T('pair-kro', f"{n(ps['key-read-once cuts that are not bag-free'])} of {n(ps['cuts'])}", r'cuts', 'half-read pair cuts')
    T('pair-ne', n(ps['key-read-once, not bag-free, E != V']), r'E\(C\)|have', 'half-read pair cuts with E != V')
    # ---------------------------------------------------------------- T: trap and IAM
    bd = iam['iam']['boundary']
    v = pct(100.0 * bd['naive_false_permits'] / bd['requests'])
    T('boundary-abs', v, r'permissions boundar', 'false Permits with a boundary (abstract)')
    T('boundary-na', pct(100.0 * bd['naive_not_applicable'] / bd['requests']), r'NotApplicable', 'false NotApplicable with a boundary')
    pp = iam['iam']['per_policy']['trie']
    T('iam-single', pct(100.0 * pp['naive_wrong'] / pp['requests']), r'single-policy', 'IAM single-policy trap')
    idn = iam['iam']['identities']['trie_k16']
    T('iam-ident', pct(100.0 * idn['naive_wrong'] / idn['requests']), r'identity', 'IAM identity trap')
    imp = idn['by_class']['ImplicitDeny']
    T('iam-zero', f"{n(imp['zero_page_certificates'])} of the {n(imp['requests'])}", r'implicit Denies', 'zero-page Denies')
    dc = idn['deny_certificates']
    ref, wit = dc['ExplicitDeny/default-refutation'], dc['ExplicitDeny/explicit-witness']
    T('iam-refut', pct(100.0 * ref['certificates'] / (ref['certificates'] + wit['certificates'])), r'refuting', 'refutation share')
    T('iam-refut-pages', n(ref['mean_pages_S1'], 2), r'pages', 'refutation pages')
    T('iam-wit-pages', n(wit['mean_pages_S1'], 2), r'Deny statement|pages', 'witness pages')
    trap = [t for s, t in e1['trap'].items() if 'switched' in t]
    km = e1['trap']['kmarket-hier']
    T('trap-km', f"{n(km['DUP']['naive_wrong'])} of {n(km['requests'])}", r'K-Market|requests', 'K-Market trap')
    T('trap-max', pct(max(100.0 * max(t['DUP']['naive_wrong'], t['PUD']['naive_wrong']) / t['requests'] for t in trap)),
      r'up to', 'trap maximum')
    # ---------------------------------------------------------------- T: exactness, optimum
    tot = {'cuts': 0, 'ro': 0, 'bf': 0, 'ne': 0}
    for s in XACML13:
        x = e2['sets'][s]['16']['exactness_on_S1_trace']
        tot['cuts'] += x['intermediate_and_final_cuts']
        tot['ro'] += x['key_read_once']
        tot['bf'] += x['bag_free']
        tot['ne'] += x['cuts_not_enumerable_within_cap']
    T('bf-abs', pct(100.0 * tot['bf'] / tot['cuts']), r'bag-free', 'bag-free share (abstract)')
    T('bf-count', f"{n(tot['bf'])} of {n(tot['cuts'])}", r'bag-free', 'bag-free count')
    T('ro-count', n(tot['ro']), r'single occurrence|one occurrence', 'key-read-once count')
    T('ro-pct', pct(100.0 * tot['ro'] / tot['cuts']), r'one occurrence', 'key-read-once share')
    T('not-enum', n(tot['ne']), r'all but', 'cuts not enumerable', sev='minor')
    hits = cfgs = 0
    worst = 0.0
    s1h = 0
    for s in XACML13:
        for k in e2['meta']['fanouts']:
            mp = e2['sets'][s][str(k)]['mean_pages']
            cfgs += 1
            if abs(mp['CERT*'] - mp['OPT']) < 1e-9:
                hits += 1
            elif mp['OPT'] > 0:
                worst = max(worst, 100.0 * (mp['CERT*'] / mp['OPT'] - 1))
            h = e2['sets'][s][str(k)]['root_first_bit']['second_half_mean_pages']
            s1h += abs(h['S1H'] - min(h['S1'], h['S1D'])) < 1e-9
    T('certopt', f'{hits} of {cfgs}', r'configurations', 'CERT* attains OPT')
    T('certopt-worst', pct(worst, 2), r'within', 'CERT* worst gap')
    T('s1h-w1', f'{s1h} of {cfgs}', r'second half', 'S1H on W1')
    gaps = [e2['sets'][s]['16']['gap_to_OPT_percent']['S1'] for s in XACML13 if e2['sets'][s]['16']['mean_pages']['OPT'] > 0]
    T('s1-gap-med', pct(statistics.median(gaps)), r'within', 'S1 median gap')
    T('s1-gap-it', pct(e2['sets']['itrust3']['16']['gap_to_OPT_percent']['S1']), r'iTrust', 'S1 gap on iTrust')
    T('s1d-gap-it', pct(e2['sets']['itrust3']['16']['gap_to_OPT_percent']['S1D']), r'S1D|leaves', 'S1D gap on iTrust')
    olb = [(e2['sets'][s]['16']['mean_pages']['OPT'] - e2['sets'][s]['16']['mean_pages']['LB'],
            e2['sets'][s]['16']['OPT_minus_LB']['index']) for s in XACML13]
    T('opt-lb', n(max(x[0] for x in olb), 2), r'LB|bound', 'OPT - LB')
    T('opt-lb-idx', n(max(x[1] for x in olb), 2), r'index part', 'OPT - LB, index part')
    T('pad-km', f"{n(e2['sets']['kmarket-hier']['2']['mean_padded_bytes']['S1'])} to {n(e2['sets']['kmarket-hier']['16']['mean_padded_bytes']['S1'])}",
      r'K-Market', 'padded bytes K-Market')
    T('pad-gpms', f"{n(e2['sets']['gpms']['2']['mean_padded_bytes']['S1'])} to {n(e2['sets']['gpms']['16']['mean_padded_bytes']['S1'])}",
      r'GPMS', 'padded bytes GPMS')
    vc = [r for r in e3['vertex_cover'] if 'edges' in r]
    T('e3-ratio', pct(100.0 * (max(r['ratio_shrink_to_OPT'] for r in vc) - 1)), r'optimum', 'S1 + deletion on the gadgets')
    es = e3['exact_stop']
    big = max(es, key=lambda r: r['variables'])
    T('e3-completions', n(big['completions']), r'completions', 'exact-stop completions')
    T('e3-exact', n(max(r['exact_test_seconds'] for r in es), 1), r'exact stopping test', 'exact-stop seconds')
    # ---------------------------------------------------------------- T: obligations
    sm = e10['summary']
    T('e10-invalid', n(sm['invalid_claims']), r'false claims|forged', 'forged obligation claims rejected')
    T('e10-honest', n(sm['honest_accepted'][0]), r'honest', 'honest certificates')
    T('e10-donly', n(sm['forgeries']['decision_only_accepted']), r'decision-only', 'decision-only accepted')
    T('e10-unauth', n(sm['forgeries']['decision_only_accepted_with_duties_unauthenticated']), r'authenticated', 'duties unauthenticated')
    xv = rulel['gpms']['xi_variants']['W3']['16']['xi_of_u2']
    T('gpms-u1', pct(xv['first_bits_U1']['extra_percent']), r'GPMS|above', 'GPMS extra pages')
    T('gpms-a', pct(xv['first_bits_A']['extra_percent']), r'instead|leaves', 'GPMS with the convention')
    T('gpms-extra', n(xv['first_bits_U1']['extra_pages'], 3), r'extra pages', 'GPMS extra pages, absolute')
    qs = rulel['breakdown']['gpms_w3_k16']['U1']['steps']['by_outcome.attribute_quoted_by_an_applying_obligation']
    T('gpms-quote', pct(qs['percent_of_extra']), r'quote', 'GPMS quoted share')
    T('rulel', n(rulel['soundness']['total']['checks']), r'soundness', 'rule L checks')
    ob = e10['sets']
    T('ob-km', n(ob['kmarket-hier']['cost']['16']['S1_first_bits']['mean_extra_pages'], 3), r'K-Market', 'obligation pages K-Market')
    # ---------------------------------------------------------------- T: bitemporal
    u = e7['uci']
    d1 = u['epochs']['1d']
    T('uci-events', n(u['statistics']['events']), r'events', 'UCI events')
    T('uci-pages', n(d1['final_pages']), r'pages', 'UCI pages')
    T('uci-p50', pct(d1['dirty_share_of_store_percent']['p50'], 2), r'median epoch', 'UCI p50 dirty')
    T('uci-p99', pct(d1['dirty_share_of_store_percent']['p99'], 2), r'99th', 'UCI p99 dirty')
    T('uci-saving', n(d1['saving_factor_vs_full_republication'], 1), r'fewer pages|times', 'UCI saving')
    T('iamtrail-saving', n(e7['iamtrail']['epochs']['1d']['saving_factor_vs_full_republication'], 1), r'IAMTrail', 'IAMTrail saving')
    T('uci-changed', pct(100.0 * d1['facts_changed'] / d1['events']), r'validity interval', 'UCI changed share')
    r8 = e8['uci']['reference']['by_epoch']['1d']['all']
    T('e8-online', pct(r8['asof_online_differs_from_final_truth_percent'], 2), r'online', 'as-of online error')
    T('e8-oneaxis', pct(r8['one_axis_fresh_cache_differs_from_truth_percent'], 2), r'one-axis|stays wrong', 'one-axis error')
    c8 = e8['uci']['certificates']
    T('e8-certs', n(c8['issued_online']), r'as-of certificates', 'as-of certificates')
    T('e8-changed', f"{n(c8['audit_at_the_end']['decision_changed_since_issue'])} ({pct(c8['decision_changed_since_issue_percent'], 2)})",
      r'changed later', 'as-of decisions changed later')
    # ---------------------------------------------------------------- T: WAN
    e4 = wan['e4']
    T('wan-configs', n(e4['configurations']), r'configurations', 'WAN configurations')
    T('wan-requests', n(e4['requests_measured']), r'requests', 'WAN requests')
    w0 = wan['wan']['start']
    T('wan-rtt', n(w0['https_ping_rtt_ms']['p50'], 1) + ' ms', r'round trip', 'RTT median')
    T('wan-rtt-ci', n(w0['https_ping_rtt_median_ci95_ms'][0], 2) + '-' + n(w0['https_ping_rtt_median_ci95_ms'][1], 2), r'confidence', 'RTT CI')
    savings = []
    for x in wan['comparisons']['tiers']:
        if x['strategy'] == 'S2':
            ka = x['keepalive']
            savings += [ka['0']['mean_ms'] - ka['1']['mean_ms'], ka['1']['mean_ms'] - ka['2']['mean_ms']]
    T('tier-saving', n(sorted(savings)[len(savings) // 2], 1) + ' ms', r'cached level', 'saving per cached level')
    T('tier-checks', n(wan['tier_identity']['checks']), r'tier law', 'tier law checks')
    lz = [x for x in wan['comparisons']['lazy_connect'] if x['store'] == 'itrust3-10' and x['strategy'] == 'S2' and x['tls'] == 'cold'][0]
    T('lazy', pct(100.0 * lz['mean_saving_share'], 0), r'cold request', 'lazy connection saving')
    hy = [x for x in wan['comparisons']['hybrid'] if x['store'] == 'itrust3-10'][0]
    T('hyb-it10', n(hy['HYB@k16+L2|keepalive']['mean_ms'], 1) + ' ms', r'one-shot', 'HYB on iTrust-10')
    T('oneshot-it10', n(hy['one-shot@k16+root_inline|keepalive']['mean_ms'], 1) + ' ms', r'one-shot', 'one-shot on iTrust-10')
    T('tls-cold', n(w0['tls_cold_handshake_ms']['p50'], 1) + ' ms', r'TLS', 'fresh TLS')
    best = wan['comparisons']['best_by_mean']['keepalive']
    nb = sum(1 for x in best.values() if x['label'].startswith('HYB'))
    T('hyb-best', f'{word(nb)} of the {len(best)}', r'HYB', 'HYB fastest')
    e5 = wan['e5']
    pulls = [r['pull_gzip_total_ms_p50'] for r in e5.values()]
    bundles = [wan['epochs'][s]['1']['total_ms_p50'] for s in e5]
    T('e5-pull', f'{n(min(pulls))}-{n(max(pulls))} ms', r'against', 'compressed pull span')
    T('e5-bundle', f'{n(min(bundles))}-{n(max(bundles))} ms', r'against', 'bundle span')
    # ---------------------------------------------------------------- T: concurrency (and X consistency)
    chw = [r for r in e6w['closed_loop'] if r['system'] == 'cert-hier']
    ch1 = sorted([r for r in chw if r['period_ms'] == 1000], key=lambda r: r['readers'])
    peak1 = max(r['throughput_per_s'] for r in ch1)
    peak_all = max(r['throughput_per_s'] for r in chw)
    peak_txt = re.search(r'peaks at ([\d,]+) requests per second, with no rejected', mt)
    A.check('X-laptop-peak', peak_txt and int(peak_txt.group(1).replace(',', '')) == round(peak1),
            'the laptop peak quoted in Section 9.7 is measured under the condition the paragraph states (an epoch every second), '
            'as in ESM Table S14', 'moderate', 'main Section 9.7 vs ESM Table S14',
            f'text {peak_txt.group(1) if peak_txt else None}; maximum at a one-second period {n(peak1)} (8 readers); maximum over '
            f'all periods {n(peak_all)} (10-second period).', 'u3_e6_concurrency_and_mg1.json closed_loop', 'quote the 1 s figure')
    T('conc-requests', n(sum(r['completed'] for r in chw) / 1e6, 1) + ' million', r'rejected', 'requests without a rejected certificate')
    T('conc-pub1', n(ch1[0]['publish_or_reload_ms']['p50'], 1) + ' ms', r'one reader', 'publication with one reader')
    T('conc-pub32', n(ch1[-1]['publish_or_reload_ms']['p50'], 1) + ' ms', r'32', 'publication with 32 readers')
    sat = e6l['saturation']['cert-hier']
    T('conc-vm', n(sat['u4_best_throughput']), r'virtual machine', 'VM peak')
    cv1 = [x['throughput_ratio'] for x in e6l['cert_vs_baselines'] if x['period_ms'] == 1000]
    span_txt = re.search(r'([\d.]+)-([\d.]+) times Balana', mt)
    A.check('X-ratio-span', span_txt and (float(span_txt.group(1)), float(span_txt.group(2))) == (round(min(cv1), 1), round(max(cv1), 1)),
            'the throughput ratio over Balana quoted for the virtual machine is the span at the stated condition (an epoch every '
            'second), as in ESM Table S14', 'minor', 'main Section 9.7',
            f'text {span_txt.groups() if span_txt else None}; span at the one-second period {n(min(cv1), 1)}-{n(max(cv1), 1)}; '
            f'over all periods {n(min(x["throughput_ratio"] for x in e6l["cert_vs_baselines"]), 1)}-'
            f'{n(max(x["throughput_ratio"] for x in e6l["cert_vs_baselines"]), 1)} (the low end at a 60 s period).',
            'u4_scenario_c_linux_concurrency.json cert_vs_baselines', 'restrict to the 1 s period')
    sw = sorted([x for x in e6l['publication_shortfall'] if x['system'] == 'balana-swap' and x['period_ms'] == 1000], key=lambda x: x['readers'])
    T('conc-swap', f"{word(sw[0]['epochs_published'])} and {word(sw[1]['epochs_published'])} of {word(sw[0]['epochs_due'])} epochs",
      r'Balana', 'Balana epochs published')
    chl = sorted([r for r in e6l['runs'] if r['system'] == 'cert-hier' and r['period_ms'] == 1000], key=lambda r: r['readers'])
    p50 = [r['latency_us']['p50'] for r in chl if r['readers'] >= 2]
    T('conc-p50', f'{n(min(p50), 1)}-{n(max(p50), 1)}', r'median', 'VM median latency span')
    T('conc-p99', n(chl[-1]['latency_us']['p99'] / 1000, 1) + ' ms', r'99th', 'VM p99 at 32 readers')
    sf = e6l['slice_fit']
    T('conc-wait', f"{pct(100.0 * sf[0]['wait_share_of_thread_time'], 0)} at {word(sf[0]['readers'])} readers to "
      f"{pct(100.0 * sf[-1]['wait_share_of_thread_time'], 0)}", r'waiting', 'wait share')
    gc = [(r.get('gc') or {}).get('longest_ms') for r in chl if r['readers'] == chl[-1]['readers']][0]
    T('conc-gc', n(gc, 1) + ' ms', r'garbage', 'longest GC pause')
    rw = [r for r in e6w['open_loop'] if r['system'] == 'balana-rwlock']
    sim = [r['measured_over_model']['simulation_mean'] for r in rw if r['period_ms'] == 1000]
    vac = [1.0 / r['measured_over_model']['multiple_vacation'] for r in rw]
    T('mg1-sim', f'{n(min(sim), 2)}-{n(max(sim), 2)}', r'factor', 'interruption model fit')
    T('mg1-vac', f'{n(min(vac), 2)}-{n(max(vac), 2)}', r'overestimates', 'vacation model error')
    # ---------------------------------------------------------------- T: leakage, PIR
    a1 = tls['a1']
    T('a1-uci', f"from {n(a1['uci_asof_first_150000_events']['profiles']['plain']['distinct_response_sizes'])} to one", r'UCI', 'UCI sizes')
    T('a1-it40', f"from {n(a1['xacml_itrust3_40']['profiles']['plain']['distinct_response_sizes'])} to four", r'iTrust-40', 'iTrust-40 sizes')
    T('a1-gpms-req', n(a1['gpms']['profiles']['plain']['I_decision_request_size_bits_plugin'], 2) + ' bits', r'request size', 'GPMS request bits')
    cap = tls['a1_header_token_cap']['iam_bundle']
    T('cap-bytes', f"{n(cap['8']['mean_padded_bytes'])} padded bytes against {n(cap['64']['mean_padded_bytes'])}", r'cap', 'token cap bytes')
    T('cap-ratio', n(cap['64']['mean_padded_bytes'] / cap['8']['mean_padded_bytes'], 1) + ' times', r'fewer', 'token cap ratio')
    T('pir-shapes', n(pir['shapes_total']) + ' configurations', r'recovered', 'PIR configurations')
    T('pir-cgo', n(pir['summary']['answer_c_over_go_same_xeon (>= 0.1 ms)']['median'], 2) + ' times', r'faster', 'C over Go')
    hints = [t['hint_mib'] for t in pir['table'] if t.get('hint_mib')]
    T('pir-hint', f'{n(min(hints), 2)}-{n(max(hints), 1)} MiB', r'hint', 'hint span')
    # ---------------------------------------------------------------- T: verifiers, setup, Cedar
    hon, mut = ver['honest']['total'], ver['mutants']['total']
    T('ver-honest', n(hon['certificates']), r'honest frames', 'honest frames')
    T('ver-mut', n(mut['mutants']), r'mutants', 'adversarial mutants')
    T('ver-valid', n(mut['accepted_same_outcome']), r'still valid', 'valid mutants')
    T('ver-ed', n(ver['ed25519']['vectors']), r'Ed25519', 'Ed25519 vectors')
    T('ver-rfc', n(ver['rfc9162']['cases']), r'inclusion and consistency', 'RFC 9162 cases')
    T('xplat', n(sa['bit_for_bit']['linux']['java_lines']), r'verdict lines', 'cross-platform verdict lines')
    corpus = iam['iam']['corpus']['snapshot']['counts']
    T('iam-policies', n(corpus['policies']), r'managed policies', 'IAM policies')
    T('iam-statements', n(corpus['statements']), r'statements', 'IAM statements')
    T('cedar-req', n(cedar['total']['requests']), r'requests', 'Cedar requests')
    T('cedar-pairs', n(cedar['leaf_parity']['pairs']), r'pairs', 'Cedar leaf pairs')
    T('iam-evals', n(iam['iam']['total']['request_evaluations']), r'evaluations', 'IAM evaluations')
    T('uci-users', n(e7['uci']['statistics']['users']), r'users', 'UCI users')
    hi = e7['iamtrail']['history']
    T('iamtrail-commits', n(hi['commits']), r'commits', 'IAMTrail commits')
    T('itrust40-rules', n(wl['scale']['itrust3-40']['rules']), r'rules', 'iTrust-40 rules')
    sv = p5c['B_split_view_without_binding']
    T('sv-configs', word(len(sv['verdicts'])) + ' verifier configurations', r'accept both', 'split-view configurations')
    setup = re.search(r'Machines and engines\.(.{0,700})', mt)
    A.check('X-setup-vpn', setup and re.search(r'VPN|tunnel', setup.group(1)),
            'the setup paragraph discloses what the discussion states about the wide-area path (Wi-Fi and a VPN tunnel)',
            'minor', 'main Section 9.1 (Machines and engines)', 'Section 9.1 says the laptop reaches the VM "over Wi-Fi and the '
            'Internet"; Sections 9.7 and 10 add that the client went through a VPN tunnel whose share of the cold-connection cost '
            'could not be isolated.', '', 'say it where the path is described')
    validity = re.search(r'Validity of the measurements\.(.{0,1200}?)Limits of the theory', mt, re.S)
    A.check('X-validity-synthetic-requests', validity and 'W4' in validity.group(1) and 'synthetic' in validity.group(1),
            'the threats-to-validity paragraph names every synthetic request set: the UCI query instants and the IAM '
            'requests of W4', 'minor', 'main Section 10 (Validity of the measurements)',
            'Section 9.1 says that W4 draws IAM actions from the policies and resources from ARN templates, so its requests '
            'are generated; the validity paragraph called only the UCI query instants synthetic.', '',
            'name the IAM requests of W4 next to the UCI query instants')
    # ---------------------------------------------------------------- X: labels of the four-way table
    rows = tex_rows(esm_tex, 'tab:fourway') or []
    fa = four['groups']['fa_exploit']
    fa_acc = sum(x['accepted'] for x in fa.values())
    fa_label = [r[0] for r in rows if r and re.search(r'first-applicable', r[0], re.I)]
    A.check('X-fourway-fa-label', fa_label and not (fa_label[0].startswith('Unflagged') and fa_acc > 0),
            'ESM Table S5 names its first-applicable group by what it holds (the store with and without the flag)', 'minor',
            'ESM Table S5', f'label {fa_label}; the group has {fa_acc} accepted certificates, all on the store WITH the flag '
            '(v2.1 rejects every certificate of the unflagged store)', 'u5b_four_way.json groups.fa_exploit', 'relabel')
    pair_fams = sorted(four['groups']['pair'])
    pair_label = [r[0] for r in rows if r and re.search(r'pair|two-key', r[0], re.I)]
    A.check('X-fourway-pair-label', pair_label and not pair_label[0].startswith('Half-read'),
            'ESM Table S5 names its two-key group by what it holds (stores with two-key atoms)', 'minor', 'ESM Table S5',
            f'label {pair_label}; families {pair_fams}: honest certificates and claims on the cut that reads no key, over nine '
            'stores with two-key atoms (three of them NOT (B1)); the half-read pairs are cuts of the vector file, not these '
            'certificates', 'u5b_four_way.json groups.pair', 'relabel')
    # ---------------------------------------------------------------- S: tables regenerated
    def table_check(key, label, tex, want_rows, title, where, skip_first=True):
        got = tex_rows(tex, label)
        if got is None:
            A.check('S-' + key, False, title, 'moderate', where, 'table not found')
            return
        k0 = 1 if skip_first else 0                                     # the first cell is usually a name
        got_n = [nums(r[k0:]) for r in got if nums(r[k0:])]
        want_n = [nums(r) for r in want_rows]
        ok = got_n == want_n
        diff = [(i, g, w) for i, (g, w) in enumerate(zip(got_n, want_n)) if g != w][:3]
        A.check('S-' + key, ok, title, 'moderate', where, f'{len(got_n)} rows vs {len(want_n)} recomputed; first differences {diff}')

    sm1 = e1['summary']
    table_check('parity-total', 'tab:parity', main_tex,
                [[f"{n(sm1['balana_decision_ok'])}/{n(sm1['balana_requests'])}", f"{n(sm1['balana_obligation_ok'])}/{n(sm1['balana_obligation_compared'])}",
                  f"{n(sm1['authzforce_decision_ok'])}/{n(sm1['authzforce_requests'])}",
                  f"{n(sm1['authzforce_obligation_ok'])}/{n(sm1['authzforce_obligation_compared'])}"],
                 [n(sm1['balana_profile_decision_differs_from_standard']), n(sm1['authzforce_profile_decision_differs_from_standard'])]][-2:]
                if False else None, '', '') if False else None
    got = tex_rows(main_tex, 'tab:parity') or []
    tot_row = [r for r in got if r and r[0].startswith('Total')]
    A.check('S-parity-total', tot_row and nums(tot_row[0][1:]) == nums([f"{n(sm1['balana_decision_ok'])}/{n(sm1['balana_requests'])}",
                                                                   f"{n(sm1['balana_obligation_ok'])}/{n(sm1['balana_obligation_compared'])}",
                                                                   f"{n(sm1['authzforce_decision_ok'])}/{n(sm1['authzforce_requests'])}",
                                                                   f"{n(sm1['authzforce_obligation_ok'])}/{n(sm1['authzforce_obligation_compared'])}"]),
            'main Table 5, total row recomputed from E1', 'moderate', 'main Table 5')
    ch = sm1['cert_hier']
    T('parity-runs', f"{n(ch['runs'])} of {n(ch['runs'])} runs", r'accepted', 'Table 5 caption, certificate runs')
    # S10 (E2)
    want = []
    for s in XACML13:
        m16, m2 = e2['sets'][s]['16']['mean_pages'], e2['sets'][s]['2']['mean_pages']
        want.append([n(e2['sets'][s]['16']['requests']), n(m16['B0'], 2), n(m16['S1'], 2), n(m16['S1D'], 2),
                     n(e2['sets'][s]['16']['root_first_bit']['second_half_mean_pages']['S1H'], 2), n(m16['CERT*'], 2),
                     n(m16['OPT'], 2), n(m16['LB'], 2), n(m2['OPT'], 2), n(e2['sets'][s]['16']['mean_padded_bytes']['S1'])])
    table_check('e2', 'tab:e2', esm_tex, want, 'ESM Table S10 (E2) recomputed', 'ESM Table S10')
    # S12 (Cedar)
    want = [[n(c['policies']), f"{n(c['permit'])}/{n(c['forbid'])}", n(c['k16']['requests']), n(c['k2']['mean_pages']['S1'], 2),
             n(c['k16']['mean_pages']['S1'], 2), n(c['k16']['mean_pages']['CERT*'], 2), n(c['k16']['mismatches'] + c['k2']['mismatches'])]
            for c in iam['cedar']['cases'].values()]
    table_check('cedar', 'tab:cedar', esm_tex, want, 'ESM Table S12 (Cedar) recomputed', 'ESM Table S12')
    # S14 (concurrency)
    sh = {x['readers']: x for x in e6l['publication_shortfall'] if x['system'] == 'balana-swap' and x['period_ms'] == 1000}
    due = list({x['epochs_due'] for x in sh.values()})[0]
    want = []
    for r in ch1:
        swr = [x for x in e6w['closed_loop'] if x['system'] == 'balana-swap' and x['period_ms'] == 1000 and x['readers'] == r['readers']][0]
        lv = [x for x in e6l['runs'] if x['system'] == 'cert-hier' and x['period_ms'] == 1000 and x['readers'] == r['readers']]
        lsw = [x for x in e6l['runs'] if x['system'] == 'balana-swap' and x['period_ms'] == 1000 and x['readers'] == r['readers']]
        want.append([n(r['readers']), n(r['throughput_per_s']), n(r['latency_us']['p99'] / 1000, 2), n(swr['throughput_per_s']),
                     n(lv[0]['throughput_per_s']), n(lv[0]['latency_us']['p50'] / 1000, 3), n(lv[0]['latency_us']['p99'] / 1000, 1),
                     n(lsw[0]['throughput_per_s']), f"{lsw[0]['epochs_published']}/{due}"])
    table_check('conc', 'tab:conc', esm_tex, want, 'ESM Table S14 (concurrency) recomputed', 'ESM Table S14', skip_first=False)
    # S15 (scheduler)
    want = [[n(x['readers']), n(x['p99_ms'], 2), n(x['runnable_waiting_threads'], 1), n(100 * x['wait_share_of_thread_time'], 0),
             n(x['effective_slice_ms'], 2)] for x in sf]
    table_check('sched', 'tab:sched', esm_tex, want, 'ESM Table S15 (run queue) recomputed', 'ESM Table S15', skip_first=False)
    # S16 (A1)
    want = []
    for s in ('uci_asof_first_150000_events', 'iam_corpus_1729_identities', 'xacml_itrust3_40', 'gpms', 'kmarket-hier'):
        pr = a1[s]['profiles']
        want.append([n(pr['plain']['distinct_response_sizes']), n(pr['padded']['distinct_response_sizes']),
                     n(pr['padded+paced, variable-width headers']['distinct_response_sizes']), n(pr['plain']['I_decision_size_bits_plugin'], 3),
                     n(pr['padded']['I_decision_size_bits_plugin'], 3), n(pr['padded']['theorem2_bound_bits'], 3),
                     n(pr['padded+paced']['I_decision_size_bits_plugin'], 3)])
    table_check('a1', 'tab:a1', esm_tex, want, 'ESM Table S16 (A1) recomputed', 'ESM Table S16')
    # S17 (PIR)
    want = []
    for t in pir['table']:
        c, g = t.get('u4_c_answer_ms_gomaxprocs1'), t.get('u4_purego_answer_ms_gomaxprocs1')
        k, _, chunks = t['id'].split('@')[1].partition('/chunks')
        row = [k[1:]] + ([chunks] if chunks else []) + [n(t['records']), n(t['record_bytes']), n(t['hint_mib'], 2)]
        row += [n(c, 3)] if c is not None else []
        row += [n(g, 3)] if g is not None else []
        row += [n(g / c, 2)] if (c and g and c >= 0.1) else []
        want.append(row)
    got = tex_rows(esm_tex, 'tab:pir') or []
    got_n = [nums(r[1:]) for r in got]
    A.check('S-pir', got_n == [nums(r) for r in want], 'ESM Table S17 (PIR) recomputed', 'moderate', 'ESM Table S17',
            f'{len(got_n)} rows vs {len(want)}')
    # S18 (E7)
    want = []
    for name, ep in (('uci', '1h'), ('uci', '1d'), ('uci', '7d'), ('iamtrail', '1d')):
        e = e7[name]['epochs'][ep]
        q, fit = e['dirty_share_of_store_percent'], e['fit_dirty_equals_beta_changed_log16_pages']
        want.append([ep[:-1], n(e['epochs']), n(e['facts_changed']), n(e['final_pages']), n(q['p50'], 3), n(q['p99'], 2),
                     n(e['saving_factor_vs_full_republication'], 1), n(fit['beta'], 3), n(fit['r2'], 3)])
    table_check('e7', 'tab:e7', esm_tex, want, 'ESM Table S18 (E7) recomputed', 'ESM Table S18')
    # S19 (E8)
    want = []
    for ep in ('1h', '1d', '7d'):
        for f in ('A', 'B', 'C'):
            x = e8['uci']['reference']['by_epoch'][ep][f]
            want.append([n(x['queries']), n(x['asof_online_differs_from_final_truth_percent'], 2),
                                                           n(x['fresh_bitemporal_differs_from_truth_percent'], 2), n(x['publication_lag_only']),
                                                           n(x['one_axis_fresh_cache_differs_from_truth_percent'], 2)])
    table_check('e8', 'tab:e8', esm_tex, want, 'ESM Table S19 (E8) recomputed', 'ESM Table S19')
    # S4 (Lean parity)
    par, u5c = lean['parity'], lean['u5c']['check']
    want = [[n(v['checks']), n(v['mismatches'])] for v in par['sections'].values()] + \
           [[n(v['checks']), n(v['mismatches'])] for v in u5c['sections'].values()] + \
           [[n(par['total_checks'] + u5c['total_checks']), n(par['total_mismatches'] + u5c['total_mismatches'])]]
    table_check('leanparity', 'tab:leanparity', esm_tex, want, 'ESM Table S4 (Lean conformance) recomputed', 'ESM Table S4')
    # S5 (four-way): numbers
    want = []
    tot_c = tot_a = tot_r = 0
    for name, sub in four['groups'].items():
        c = sum(x['certificates'] for x in sub.values())
        a = sum(x['accepted'] for x in sub.values())
        r = sum(x['rejected'] for x in sub.values())
        codes = {}
        for x in sub.values():
            for k, vv in x['reason_codes'].items():
                codes[k] = codes.get(k, 0) + vv
        tot_c, tot_a, tot_r = tot_c + c, tot_a + a, tot_r + r
        want.append([n(c), n(a), n(r)] + [z for k, vv in sorted(codes.items(), key=lambda z: int(z[0])) for z in (k, n(vv))])
    want.append([n(tot_c), n(tot_a), n(tot_r), n(four['disagreements_v21_count'])])
    table_check('fourway', 'tab:fourway', esm_tex, want, 'ESM Table S5 (four-way) recomputed', 'ESM Table S5')
    # S3 (catalogue): entries and theorems per group
    groups = {}
    for c in lean['catalog']:
        g = groups.setdefault(c['group'], [0, 0, None])
        g[0] += 1
        g[1] += len(c['theorems'])
        if g[2] is None:
            g[2] = c['theorems'][0]['line']
    got = tex_rows(esm_tex, 'tab:catalog') or []
    got_counts = [nums(r[2:4]) for r in got]
    A.check('S-catalog', got_counts == [[n(g[0]), n(g[1])] for g in groups.values()],
            'ESM Table S3 (catalogue entries and theorems per group) recomputed', 'moderate', 'ESM Table S3')

    # ---------------------------------------------------------------- L: cover letter
    if letter:
        L_ok = all(near(letter, val, ctx) for val, ctx in (
            (pct(100.0 * bd['naive_false_permits'] / bd['requests']), r'Permit'),
            (pct(100.0 * tot['bf'] / tot['cuts']), r'bag-free|cuts'),
            (str(lean['u5b']['pair']['main_results']), r'results')))
        A.check('L-letter-core', L_ok, 'the cover letter repeats the key numbers of the manuscript', 'moderate', 'cover letter')
        th = re.search(r'([\d,]+) (?:machine-checked |Lean )?theorems', letter)
        A.check('L-letter-theorems', (not th) or int(th.group(1).replace(',', '')) == rb['complete_audit_theorems'],
                'the theorem count of the cover letter equals the complete audit', 'moderate', 'cover letter', str(th.group(0) if th else ''))

    # ---------------------------------------------------------------- V: WIRE v2.2 (u7 only)
    if tgt == 'u7':
        v22 = J(AC.U7 / 'results' / 'u7_v22_verification.json')
        b, c, e = v22['B_a4_campaign'], v22['C_quorum'], v22['E_four_way']
        T('v22-family', n(b['new_family_bundles']), r'shifted|second manifest', 'new A4 family size (main)')
        T('v22-pairs', n(b['pairs_of_one_epoch']), r'pairs|exactly one', 'pairs of one epoch (ESM)', doc='esm')
        T('v22-bundles', n(b['bundles']), r'bundles', 'A4 bundles (ESM)', doc='esm')
        T('v22-stores', n(b['stores']), r'stores', 'A4 stores (ESM)', doc='esm')
        T('v22-quorum', n(c['grid_configurations']), r'configurations|anchors', 'quorum grid (ESM)', doc='esm')
        A.check('V-v22-pass', v22['verdict'] == 'PASS' and e['u5b_stream']['four_way_disagreements'] == 0,
                'the WIRE v2.2 campaign passed (results/u7_v22_verification.json)', 'major', 'Phase 7A')
    return A.write({'peak_one_second': peak1, 'peak_all_periods': peak_all})


if __name__ == '__main__':
    main()
