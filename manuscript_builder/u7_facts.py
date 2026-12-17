import sys; sys.dont_write_bytecode = True
r"""u7_facts: the one place where the numbers of the U6 manuscript come from.

Every experimental number, percentage, theorem count, line count and check count that the manuscript,
the electronic supplementary material, the Word file and the cover letter print is read here from the
result files of milestones U1 to U5c (read-only folders 01_u1_theory_compiler ... 05_u5_lean_core).
Nothing is typed by hand.  A worded comparison of the text is checked with claim(); when the data no
longer support it, the build stops with ClaimFailed.

    import u7_facts as F
    F.values()          dict of LaTeX-ready strings, one per placeholder of source_main / source_esm
    F.CLAIMS            the worded comparisons checked while values() ran
    F.source_digests()  SHA-256 of every result file read

The module only reads.  Run it alone (python -I -B -X utf8 u7_facts.py) to print the values.
"""
import hashlib
import json
import math
import statistics
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]                 # U7: the copy sits in 07_u7_review_seal/manuscript_src
U1 = PROJECT / '01_u1_theory_compiler' / 'results'
U2 = PROJECT / '02_u2_data' / 'results'
U3 = PROJECT / '03_u3_systems' / 'results'
U4 = PROJECT / '04_u4_azure' / 'results'
U5 = PROJECT / '05_u5_lean_core' / 'results'
U7R = HERE.parent / 'results'                  # U7: complete Lean rebuild and audit, WIRE v2.2 campaign

SOURCES = {
    'e1': U1 / 'u1_e1_engine_and_obligation_parity.json',
    'e2': U1 / 'u1_e2_select_fanout_and_optimality.json',
    'e3': U1 / 'u1_e3_complexity_stress.json',
    'e10': U1 / 'u1_e10_obligations_and_suppression.json',
    'u1test': U1 / 'u1_test_report.json',
    'iam': U2 / 'u2_iam_and_cedar.json',
    'wl': U2 / 'u2_workloads_w2_w3_and_scale2560.json',
    'e7': U2 / 'u2_e7_epoch_churn.json',
    'e8': U2 / 'u2_e8_bitemporal_asof.json',
    'abl': U2 / 'u2_ablation_store_lift.json',
    'u2test': U2 / 'u2_test_report.json',
    'cedar': U3 / 'u3_e1_cedar_live_cli_parity.json',
    'ver': U3 / 'u3_verifiers_and_transparency.json',
    'rulel': U3 / 'u3_ob_lookahead_rule_l.json',
    'tls': U3 / 'u3_e4_e5_tls_and_crossover.json',
    'e6w': U3 / 'u3_e6_concurrency_and_mg1.json',
    'pir3': U3 / 'u3_e9_pir_and_leakage_profiles.json',
    'stores3': U3 / 'u3_stores_built.json',
    'u3test': U3 / 'u3_test_report.json',
    'a': U4 / 'u4_scenario_a_cross_platform.json',
    'wan': U4 / 'u4_scenario_b_wan_tls_e4_e5.json',
    'e6l': U4 / 'u4_scenario_c_linux_concurrency.json',
    'pir4': U4 / 'u4_e9_simplepir_cgo_linux.json',
    'u4test': U4 / 'u4_test_report.json',
    'lean': U5 / 'u5_lean_theorems_and_parity.json',
    'four': U5 / 'u5b_four_way.json',
    'probe5': U5 / 'u5_probe_findings.json',
    'probe5c': U5 / 'u5c_probe_findings.json',
    'u5test': U5 / 'u5_test_report.json',
    'rebuild': U7R / 'u7_lean_rebuild.json',
    'v22': U7R / 'u7_v22_verification.json',
    # the deviation list D1-D12 of the reference Balana profile (Milestone 1, sealed tree, read only)
    'm1': PROJECT.parent / 'Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027' / 'CLAUDE_PRO_KIT' / '22_VJCS_Q1_UPGRADE' / '04_milestone1_theory_and_python'
          / 'results' / 'm1_hierarchical_summary.json',
}

_CACHE = {}
CLAIMS = []


class ClaimFailed(AssertionError):
    pass


def J(name):
    """The parsed result file `name` of SOURCES."""
    if name not in _CACHE:
        _CACHE[name] = json.loads(SOURCES[name].read_text(encoding='utf-8'))
    return _CACHE[name]


def get(name, *path):
    o = J(name)
    for p in path:
        o = o[p]
    return o


def source_digests():
    out = {}
    for k, p in SOURCES.items():
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        try:
            rel = str(p.relative_to(PROJECT))
        except ValueError:
            rel = str(p.relative_to(PROJECT.parent))
        out[k] = {'file': rel.replace('\\', '/'), 'sha256': h}
    return out


def claim(cond, what):
    CLAIMS.append(what)
    if not cond:
        raise ClaimFailed(what)
    return True


# ------------------------------------------------------------------ formatting (American English, ws-vjcs)
WORDS = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten']


def n(x, d=0):
    """A number with thousands separators and d decimals."""
    if x is None:
        raise ClaimFailed('a missing number')
    if d == 0:
        return f'{int(round(x)):,}'
    return f'{x:,.{d}f}'


def word(k):
    """Integers from zero to ten in words (journal rule), larger ones as numerals."""
    k = int(k)
    return WORDS[k] if 0 <= k <= 10 else n(k)


def cap(s):
    return s[0].upper() + s[1:]


def pct(x, d=1):
    return n(x, d) + r'\%'


def share(a, b, d=1):
    return pct(100.0 * a / b, d)


def times(x, d=1):
    return n(x, d) + r'$\times$'


def span(xs, d=1, unit=''):
    xs = [x for x in xs if x is not None]
    lo, hi = n(min(xs), d), n(max(xs), d)
    return (lo if lo == hi else f'{lo}--{hi}') + unit


def frac(a, b):
    """'a/b' with both sides as numerals (ratios of counts in the evaluation)."""
    return f'{n(a)}/{n(b)}'


def mean(xs):
    return statistics.fmean(xs)


def median(xs):
    return statistics.median(xs)


# ------------------------------------------------------------------ names
XACML13 = ['kmarket-hier', 'fedora-rule3', 'conference3', 'conference3-fa-wdeny', 'pluto3', 'hl7', 'itrust3',
           'itrust3-5', 'itrust3-10', 'continue-a', 'gpms', 'conference3-dup', 'conference3-pud']
XACML11 = XACML13[:11]
NICE = {'kmarket-hier': 'K-Market', 'fedora-rule3': 'Fedora', 'conference3': 'Conference',
        'conference3-fa-wdeny': 'Conference-FA', 'pluto3': 'Pluto', 'hl7': 'HL7', 'itrust3': 'iTrust',
        'itrust3-5': 'iTrust-5', 'itrust3-10': 'iTrust-10', 'continue-a': 'Continue-A', 'gpms': 'GPMS',
        'conference3-dup': 'Conference-DUP', 'conference3-pud': 'Conference-PUD',
        'xacml_itrust3_40': 'iTrust-40', 'xacml_itrust3_20': 'iTrust-20', 'iam_bundle': 'IAM bundle',
        'iam_identity_3_policies': 'IAM identity', 'iam_corpus_1729_identities': 'IAM corpus',
        'cedar_photoapp': 'Cedar PhotoApp', 'cedar_tax_preparer': 'Cedar TaxPreparer',
        'cedar_streaming_service': 'Cedar Streaming', 'uci_asof_first_150000_events': 'UCI history',
        'photoapp': 'PhotoApp', 'tax_preparer': 'TaxPreparer', 'streaming_service': 'Streaming',
        'document_cloud': 'DocumentCloud', 'github_example': 'GitHub', 'hotel_chains_static': 'Hotels',
        'hotel_chains_templated': 'Hotels-T', 'sales_orgs_static': 'SalesOrgs', 'sales_orgs_templated': 'SalesOrgs-T',
        'tags_n_roles': 'TagsRoles', 'gitapp': 'GitApp'}


def nice(s):
    return NICE.get(s, s)


# ------------------------------------------------------------------ accessors used by figures and text
def e2(s, k, *path):
    return get('e2', 'sets', s, str(k), *path)


def e2_pages(s, k, strat):
    return e2(s, k, 'mean_pages', strat)


def s1h_pages(s, k):
    """S1H: the manifest bit chooses S1 or S1D per store; the paper reports the better of the two on the
    second half (calibrated on the first half)."""
    rf = e2(s, k, 'root_first_bit', 'second_half_mean_pages')
    return rf['S1H']


def exactness_totals():
    tot = {'cuts': 0, 'read_once': 0, 'bag_free': 0, 'earlier': 0, 'requests': 0, 'not_enumerable': 0}
    for s in XACML13:
        x = e2(s, 16, 'exactness_on_S1_trace')
        tot['cuts'] += x['intermediate_and_final_cuts']
        tot['read_once'] += x['key_read_once']
        tot['bag_free'] += x['bag_free']
        tot['earlier'] += x['requests_with_exact_stop_earlier']
        tot['requests'] += x['requests']
        tot['not_enumerable'] += x['cuts_not_enumerable_within_cap']
    return tot


def trap_rows():
    """U1 E1 'trap': one vertex switched to DUP or PUD; naive headers certify wrong decisions."""
    rows = []
    for s, t in get('e1', 'trap').items():
        if 'switched' not in t:
            continue
        rows.append({'set': s, 'switched': t['switched'], 'original': t['original'], 'requests': t['requests'],
                     'DUP': t['DUP']['naive_wrong'], 'PUD': t['PUD']['naive_wrong'],
                     'fixed': t['DUP']['i_wrong'] + t['DUP']['ii_wrong'] + t['PUD']['i_wrong'] + t['PUD']['ii_wrong']})
    return rows


def iam_boundary():
    return get('iam', 'iam', 'boundary')


def wan_cell(store, label, tls='keepalive', connect=None):
    for c in get('wan', 'e4', 'cells'):
        if c['store'] == store and c['label'] == label and c['tls'] == tls and (connect is None or c['connect'] == connect):
            return c
    raise KeyError((store, label, tls, connect))


def wan_requests(cell):
    return [x / 1000.0 for r in cell['per_request_latency_us_by_round'] for x in r]


def e6w_runs(system=None, period=None):
    return [r for r in get('e6w', 'closed_loop') if (system is None or r['system'] == system)
            and (period is None or r['period_ms'] == period)]


def e6l_runs(system=None, period=None):
    return [r for r in get('e6l', 'runs') if (system is None or r['system'] == system)
            and (period is None or r['period_ms'] == period)]


def a1(store, profile):
    return get('tls', 'a1', store, 'profiles', profile)


A1_STORES = ['uci_asof_first_150000_events', 'iam_corpus_1729_identities', 'xacml_itrust3_40', 'gpms', 'kmarket-hier']


def lean_modules():
    """(module name, lines, theorems) of the 18 theorem modules, from the complete inventory of the U7 rebuild (every
    theorem declaration, attributes included; the inventory of U5 skipped the three declared `@[simp] theorem`)."""
    rb = J('rebuild')
    out = [(m['module'].split('.')[-1], m['lines'], m['theorems']) for m in rb['modules']]
    claim(sum(m[2] for m in out) == rb['complete_audit_theorems'] == rb['theorem_declarations'], 'every theorem audited')
    lines = get('lean', 'sources', 'lean_lines')
    claim(all(lines[m[0] + '.lean'] == m[1] for m in out), 'module lines equal those of U5')
    return out


def catalogue_groups():
    groups = {}
    for c in get('lean', 'catalog'):
        g = groups.setdefault(c['group'], {'entries': 0, 'theorems': 0, 'complete': True})
        g['entries'] += 1
        g['theorems'] += len(c['theorems'])
        g['complete'] = g['complete'] and c['scope'].startswith('complete')
    return groups


# ------------------------------------------------------------------ the counterexamples that the kernel built
KERNEL_COUNTEREXAMPLES = ['theorem4_needs_satisfiable_tests', 'theorem4_pair_needs_both_keys_unread',
                          'theorem7_v20_needs_ordered_FA', 'theorem3a_tree_needs_nonempty_clauses',
                          'split_view_without_binding']


def lean_names():
    return {t['name'].split('.')[-1] for t in get('lean', 'theorems')}


def s1h_hits():
    """Configurations of E2 (set x fan-out) in which the S1H bit, calibrated on the first half of W1, picks the
    better of S1 and S1D on the second half."""
    hits = cfgs = 0
    for s in XACML13:
        for k in get('e2', 'meta', 'fanouts'):
            h = e2(s, k, 'root_first_bit', 'second_half_mean_pages')
            cfgs += 1
            hits += abs(h['S1H'] - min(h['S1'], h['S1D'])) < 1e-9
    return hits, cfgs


def certopt():
    """(hits, configurations, worst relative gap in percent) of CERT* against OPT over E2."""
    hits = cfgs = 0
    worst = 0.0
    for s in XACML13:
        for k in get('e2', 'meta', 'fanouts'):
            mp = e2(s, k, 'mean_pages')
            cfgs += 1
            if abs(mp['CERT*'] - mp['OPT']) < 1e-9:
                hits += 1
            elif mp['OPT'] > 0:
                worst = max(worst, 100.0 * (mp['CERT*'] / mp['OPT'] - 1))
    return hits, cfgs, worst


def of(a, b):
    """'all 11' or 'seven of the 11'."""
    return f'all {word(b)}' if a == b else f'{word(a)} of the {word(b)}'


# behaviours of the two engines isolated by fuzzing in E1 (Table S7 of the ESM lists them with D1-D12)
ENGINE_BEHAVIORS = ['AZ-TYPE', 'AZ-FC', 'D4-O', 'D13', 'D8 one-sided']


def values():
    """Every number of the main text, as LaTeX-ready strings."""
    import re
    CLAIMS.clear()
    v = {}
    lean = J('lean')
    # ---------------------------------------------------------------- mechanization
    u5b = lean['u5b']
    v['lean_main'] = n(u5b['pair']['main_results'])
    claim(u5b['pair']['main_complete'] == u5b['pair']['main_results'], 'every main result is mechanized with scope complete')
    groups = catalogue_groups()
    claim(len(groups) == u5b['pair']['groups'] and all(g['complete'] for g in groups.values()), 'every catalogue group complete')
    v['abs_main'] = v['lean_main']
    rb = J('rebuild')
    claim(rb['pass'] and not rb['theorems_outside_standard_axioms_complete'] and rb['sorry_ax_mentions'] == 0,
          'clean rebuild of a copy, complete kernel audit within the three standard axioms')
    claim(rb['axiom_audit_u5_file_theorems'] == lean['audit']['theorems'], 'the U5 audit file covers the U5 inventory')
    v['lean_theorems'] = n(rb['complete_audit_theorems'])
    claim(rb['definition_declarations'] == lean['audit']['definitions'], 'definitions unchanged')
    v['lean_defs'] = n(rb['definition_declarations'])
    mods = lean_modules()
    claim(sum(m[2] for m in mods) == rb['complete_audit_theorems'], 'theorems per module add up')
    v['lean_modules'] = n(len(mods))
    claim(sum(m[1] for m in mods) == lean['sources']['theorem_module_lines'], 'module lines add up')
    v['lean_lines'] = n(lean['sources']['theorem_module_lines'])
    claim(all(x == 0 for x in lean['sources']['forbidden_words_in_theorem_modules'].values()), 'no sorry, axiom or native_decide')
    claim(set().union(*[set(t['axioms']) for t in lean['theorems']]) <= set(lean['audit']['allowed']), 'axioms within the three')
    v['lean_axfree'] = n(rb['axiom_sets_complete']['{}'])
    v['lean_version'] = lean['toolchain']['lean']
    names = lean_names()
    claim(all(c in names for c in KERNEL_COUNTEREXAMPLES), 'the five counterexample theorems exist')
    v['lean_cex_w'] = word(len(KERNEL_COUNTEREXAMPLES))
    par = lean['parity']
    claim(par['total_mismatches'] == 0 and lean['u5c']['check']['total_mismatches'] == 0, 'conformance without mismatch')
    v['parity_golden'] = n(par['total_checks'])
    v['parity_u5c'] = n(lean['u5c']['check']['total_checks'])
    fw = u5b['four_way']
    claim(fw['disagreements_v21'] == 0 and fw['disagreements_v20'] == 0, 'four-way agreement')
    v['fourway_certs'] = n(fw['certificates'])
    v['rfc_iter_checks'] = n(lean['u5c']['check']['sections']['merkle_rfc9162']['checks'])
    ps = fw['pair_stats']
    claim(ps['key-read-once, not bag-free: a two-key atom has one key read'] == ps['key-read-once cuts that are not bag-free']
          and ps['bag-free cuts, E != V'] == 0, 'every key-read-once non-bag-free cut has a half-read pair; bag-free cuts exact')
    v['pair_kro_nbf'] = n(ps['key-read-once cuts that are not bag-free'])
    v['pair_cuts'] = n(ps['cuts'])
    v['pair_kro_ne'] = n(ps['key-read-once, not bag-free, E != V'])
    files = u5b['wire_v21']['files']
    v['v21_java_add'] = word(files['StandaloneVerifier.java']['lines_added'])
    v['v21_java_del'] = word(files['StandaloneVerifier.java']['lines_removed'])
    v['v21_rust_add'] = word(files['verifier.rs']['lines_added'])
    v['v21_rust_del'] = word(files['verifier.rs']['lines_removed'])
    pa = get('probe5', 'A_theorem7_all_needs_ordered_FA', 'modes')
    claim(pa['ordered flag removed']['checker_accepts_the_certificate']
          and pa['ordered flag removed']['procedure_returns'] == ['ob-R1', 'ob-R3']
          and pa['ordered (as compiled)']['W_all_reference'] == ['ob-R1'],
          'the v2.0 walk accepts ob-R1, ob-R3; the policy prescribes ob-R1')
    pb = get('probe5', 'B_theorem4_needs_satisfiable_tests')
    cex = [x for k, x in pb.items() if '""' in k][0]
    claim(cex['V'] == ['D', 'IP', 'P'] and cex['E'] == ['D', 'IP'] and cex['bag_free'] and cex['key_read_once'],
          'string-less-than counterexample')
    # ---------------------------------------------------------------- split view
    sv = get('probe5c', 'B_split_view_without_binding')
    claim(sv['both_accepted_everywhere'] and all(x == [0, 0] for x in sv['verdicts'].values())
          and sv['binding_rule_accepts_exactly_one'], 'every configuration accepts both manifests; the position rule accepts one')
    claim(sv['epoch_A'] == sv['epoch_B'] == sv['epoch'], 'two manifests of one epoch')
    v['sv_epoch'], v['sv_leaf_a'], v['sv_leaf_b'] = word(sv['epoch']), word(sv['leaf_index_A']), word(sv['leaf_index_B'])
    v['sv_witnesses_w'], v['sv_threshold_w'] = word(sv['witnesses']), word(sv['threshold'])
    claim(sv['witnesses'] + 1 >= 2 * sv['threshold'], 'with these parameters no corrupt witness is tolerated')
    v['sv_configs_w'] = word(len(sv['verdicts']))
    # ---------------------------------------------------------------- verifiers
    ver = J('ver')
    src = ver['meta']['sources']
    v22f = J('v22')['v22_manifest']['files']           # U7: the delivered verifiers are those of WIRE v2.2
    jl, rl = v22f['StandaloneVerifier.java']['lines'], v22f['verifier.rs']['lines']
    v['java_lines'], v['rust_lines'] = n(jl), n(rl)
    v['tcb_max_lines'] = n(math.ceil(max(jl, rl) / 1000) * 1000)
    claim('--release 21' in ver['meta']['javac_flags'], 'Java verifier compiled for Java 21')
    hon, mut = ver['honest']['total'], ver['mutants']['total']
    claim(hon.get('java_differs', 0) == 0 and hon.get('rust_differs', 0) == 0, 'honest frames agree')
    claim(mut.get('java_differs', 0) == 0 and mut.get('rust_differs', 0) == 0
          and mut.get('accepted_with_another_outcome', 0) == 0, 'mutants agree, none accepted with another outcome')
    v['honest_frames'] = n(hon['certificates'])
    v['mutants'] = n(mut['mutants'])
    v['mut_valid'] = n(mut['accepted_same_outcome'])
    ed = ver['ed25519']
    claim(ed['java_differs'] == 0 and ed['rust_differs'] == 0, 'Ed25519 agreement')
    v['ed_vectors'] = n(ed['vectors'])
    r9 = ver['rfc9162']
    claim(r9['java_differs'] == 0 and r9['rust_differs'] == 0 and r9['unexpected'] == 0, 'RFC 9162 agreement')
    v['rfc_cases'] = n(r9['cases'])
    bb = get('a', 'bit_for_bit')
    claim(bb['linux']['java_lines'] == bb['linux']['rust_lines'] == bb['windows_today']['java_lines'], 'same number of verdict lines')
    v['xplat_lines'] = n(bb['linux']['java_lines'])
    # ---------------------------------------------------------------- data sets and setup
    v['n_xacml'] = n(len(XACML13))
    meta = get('e1', 'meta', 'profiles')
    claim(all(c in meta['balana'] for c in ('D13', 'D4-O')) and all(c in meta['authzforce'] for c in ('AZ-TYPE', 'AZ-FC')),
          'the engine profiles of E1 carry D13, D4-O, AZ-TYPE and AZ-FC')
    oos = get('e1', 'fuzz', 'indeterminate-rich-b')
    claim(oos['balana']['m1_profile_type_corrected_D8_PO'] > 0, 'the one-sided D8 correction is exercised')
    v['n_engine_behaviors'] = word(len(ENGINE_BEHAVIORS))
    claim(all(oos[e]['decision_ok'] == oos[e]['requests'] and oos[e]['obligation_ok'] == oos[e]['obligation_compared']
              for e in ('balana', 'authzforce')), 'the out-of-sample campaign shows no difference from the profiles')
    v['n_facpl'] = word(len(get('e1', 'facpl')))
    idn = get('iam', 'iam', 'identities')
    v['iam_ident_groups'] = n(idn['groups'])
    v['iam_ident_mean'] = n(idn['stats']['policies'] / idn['groups'], 1)
    v['n_xacml_public'] = n(len(XACML11))
    sc = get('wl', 'scale')
    v['itrust40_rules'] = n(sc['itrust3-40']['rules'])
    corpus = get('iam', 'iam', 'corpus', 'snapshot', 'counts')
    v['iam_policies'], v['iam_statements'] = n(corpus['policies']), n(corpus['statements'])
    cases = get('iam', 'cedar', 'cases')
    v['cedar_sets_w'] = n(len(cases))
    v['cedar_policies'] = n(get('iam', 'cedar', 'total', 'policies'))
    st = get('e7', 'uci', 'statistics')
    v['uci_events'], v['uci_users'], v['uci_targets'] = n(st['events']), n(st['users']), n(st['targets'])
    hi = get('e7', 'iamtrail', 'history')
    v['iamtrail_commits'], v['iamtrail_versions'] = n(hi['commits']), n(hi['recorded_versions'])
    v['iamtrail_policies'] = n(hi['policies'])
    mach = get('a', 'machines')
    v['laptop_cpu'] = 'Intel Core ' + re.search(r'(i\d-\w+)', mach['windows']['cpu']).group(1)
    lcpu = int(re.search(r'(\d+) logical CPUs', mach['windows']['cpu']).group(1))
    claim(lcpu == get('e6w', 'meta', 'cpu_count'), 'logical CPUs')
    v['laptop_lcpus'] = n(lcpu)
    v['laptop_java'] = re.search(r'"([\d.]+)"', mach['windows']['java']).group(1)
    topo = get('e6l', 'topology')
    claim(topo['threads_per_core'] == 2 and topo['cores_per_socket'] == 1, 'two hardware threads of one core')
    v['vm_size'] = r'B2ls\_v2'
    wan = J('wan')
    w0 = wan['wan']['start']
    v['wan_rtt'] = n(w0['https_ping_rtt_ms']['p50'], 1)
    v['wan_rtt_ci'] = n(w0['https_ping_rtt_median_ci95_ms'][0], 2) + '--' + n(w0['https_ping_rtt_median_ci95_ms'][1], 2)
    v['cedar_cli_version'] = get('cedar', 'meta', 'cedar', 'cli').split()[-1]
    # ---------------------------------------------------------------- parity
    ct = get('cedar', 'total')
    v['cedar_requests'] = n(ct['requests'])
    lp = get('cedar', 'leaf_parity')
    claim(lp['mismatches'] == 0, 'leaf parity')
    v['cedar_leaf_pairs'] = n(lp['pairs'])
    claim(ct['cli_plain_requests_with_a_forbid_skipped_by_error'] == ct['oracle_requests_with_a_forbid_skipped_by_error']
          and ct['cli_plain_allow_while_a_forbid_was_skipped'] == ct['oracle_allow_while_a_forbid_was_skipped'],
          'engine and oracle agree on skipped forbids')
    v['cedar_forbid_skipped'] = n(ct['cli_plain_requests_with_a_forbid_skipped_by_error'])
    v['cedar_allow_skipped'] = n(ct['cli_plain_allow_while_a_forbid_was_skipped'])
    refused = (ct['allow_while_a_forbid_was_skipped__schema__refused:entities_do_not_conform_to_schema']
               + ct['allow_while_a_forbid_was_skipped__schema__refused:context_lacks_required_attribute'])
    claim(refused == ct['cli_plain_allow_while_a_forbid_was_skipped'] and ct['cli_schema_allow_while_a_forbid_was_skipped'] == 0,
          'with the schema all such requests are refused')
    tot = get('iam', 'iam', 'total')
    claim(tot['mismatches'] == 0 and tot['certificates_rejected'] == 0, 'IAM certificates agree and verify')
    v['iam_evals'] = n(tot['request_evaluations'])
    cdt = get('iam', 'cedar', 'total')
    claim(cdt['mismatches'] == 0 and cdt['mismatches_k2'] == 0 and cdt['certificates_rejected'] == 0
          and cdt['certificates_rejected_k2'] == 0, 'Cedar certificates')
    v['cedar_evals'] = n(cdt['requests'] + cdt['requests_k2'])
    # ---------------------------------------------------------------- trap
    tr = trap_rows()
    km = [r for r in tr if r['set'] == 'kmarket-hier'][0]
    v['trap_km'], v['trap_km_n'] = n(km['DUP']), n(km['requests'])
    v['trap_max_pct'] = pct(max(100.0 * max(r['DUP'], r['PUD']) / r['requests'] for r in tr))
    v['trap_sets_w'] = word(len(tr))
    bd = iam_boundary()
    v['boundary_pct'] = pct(100.0 * bd['naive_false_permits'] / bd['requests'])
    v['abs_boundary'] = v['boundary_pct']
    v['boundary_na_pct'] = pct(100.0 * bd['naive_not_applicable'] / bd['requests'])
    pp = get('iam', 'iam', 'per_policy', 'trie')
    v['iam_single_pct'] = pct(100.0 * pp['naive_wrong'] / pp['requests'])
    idn = get('iam', 'iam', 'identities', 'trie_k16')
    v['iam_ident_pct'] = pct(100.0 * idn['naive_wrong'] / idn['requests'])
    imp = idn['by_class']['ImplicitDeny']
    v['iam_zero_pages'], v['iam_implicit'] = n(imp['zero_page_certificates']), n(imp['requests'])
    dc = idn['deny_certificates']
    ref, wit = dc['ExplicitDeny/default-refutation'], dc['ExplicitDeny/explicit-witness']
    claim(ref['certificates'] + wit['certificates'] == idn['by_class']['ExplicitDeny']['requests'], 'explicit denies split in two kinds')
    claim(ref['mean_pages_S1'] < wit['mean_pages_S1'], 'refutation is cheaper than the witness')
    v['iam_refut_pct'] = pct(100.0 * ref['certificates'] / (ref['certificates'] + wit['certificates']))
    v['iam_refut_pages'], v['iam_witness_pages'] = n(ref['mean_pages_S1'], 2), n(wit['mean_pages_S1'], 2)
    # ---------------------------------------------------------------- exactness
    ex = exactness_totals()
    claim(ex['earlier'] == 0, 'no request where the exact checker stops earlier')
    v['exact_cuts'], v['exact_bf'], v['exact_ro'] = n(ex['cuts']), n(ex['bag_free']), n(ex['read_once'])
    v['exact_bf_pct'] = pct(100.0 * ex['bag_free'] / ex['cuts'])
    v['exact_ro_pct'] = pct(100.0 * ex['read_once'] / ex['cuts'])
    v['abs_bagfree'] = v['exact_bf_pct']
    v['exact_noenum'] = n(ex['not_enumerable'])
    # ---------------------------------------------------------------- pages and optimum
    hits, cfgs, worst = certopt()
    v['certopt_hits'], v['certopt_cfgs'] = n(hits), n(cfgs)
    v['certopt_worst'] = pct(worst, 2)
    sh, scfg = s1h_hits()
    v['s1h_w1'] = f'{n(sh)} of {n(scfg)}'
    gen = get('wl', 's1h_generalisation')
    for key, name in (('W1->W2', 's1h_w2'), ('W1->W3', 's1h_w3')):
        g = gen[key]
        v[name] = f"{n(g['bit_picks_the_better'])} of {n(g['configurations'])}"
    gaps = [e2(s, 16, 'gap_to_OPT_percent')['S1'] for s in XACML13 if e2_pages(s, 16, 'OPT') > 0]
    v['s1_gap_med'] = pct(median(gaps))
    v['s1_gap_it'] = pct(e2('itrust3', 16, 'gap_to_OPT_percent')['S1'])
    v['s1d_gap_it'] = pct(e2('itrust3', 16, 'gap_to_OPT_percent')['S1D'])
    olb = [(e2_pages(s, 16, 'OPT') - e2_pages(s, 16, 'LB'), e2(s, 16, 'OPT_minus_LB')['index']) for s in XACML13]
    v['opt_lb_max'] = n(max(x[0] for x in olb), 2)
    v['opt_lb_idx'] = n(max(x[1] for x in olb), 2)
    v['pad_km_2'], v['pad_km_16'] = n(e2('kmarket-hier', 2, 'mean_padded_bytes')['S1']), n(e2('kmarket-hier', 16, 'mean_padded_bytes')['S1'])
    v['pad_gpms_2'], v['pad_gpms_16'] = n(e2('gpms', 2, 'mean_padded_bytes')['S1']), n(e2('gpms', 16, 'mean_padded_bytes')['S1'])
    claim(e2('kmarket-hier', 16, 'mean_padded_bytes')['S1'] > e2('kmarket-hier', 2, 'mean_padded_bytes')['S1']
          and e2('gpms', 16, 'mean_padded_bytes')['S1'] < e2('gpms', 2, 'mean_padded_bytes')['S1'],
          'padded bytes rise on K-Market, fall on GPMS')
    # ---------------------------------------------------------------- E3
    e3 = J('e3')
    vc = [r for r in e3['vertex_cover'] if 'edges' in r]
    claim(all(r['OPT_abs'] == r['index_pages_needed'] + r['tau'] for r in vc), 'OPT = index pages + tau on every graph')
    v['e3_budget'] = n(e3['meta']['generic_solver_budget_seconds'])
    edges = sorted({r['edges'] for r in vc})
    all_timeout = [e for e in edges if all(not r['generic_solver']['finished'] for r in vc if r['edges'] == e)]
    claim(bool(all_timeout) and all(e in all_timeout for e in edges if e >= min(all_timeout)), 'timeouts from one edge count on')
    v['e3_timeout_edges'] = n(min(all_timeout))
    v['e3_s1_ratio'] = pct(100.0 * (max(r['ratio_shrink_to_OPT'] for r in vc) - 1))
    v['e3_s1_time'] = n(max(r['S1_seconds'] + r['shrink_seconds'] for r in vc), 2)
    es = e3['exact_stop']
    big = max(es, key=lambda r: r['variables'])
    v['e3_vars'], v['e3_completions'] = n(big['variables']), n(big['completions'])
    v['e3_exact_max'] = n(max(r['exact_test_seconds'] for r in es), 1)
    claim(max(r['abstract_test_seconds'] for r in es) < 1e-3 and all(r['V_all_pages_open_no_key_read'] == ['D', 'P'] for r in es),
          'abstract test below a millisecond, answering {D, P}')
    # ---------------------------------------------------------------- obligations
    e10 = get('e10', 'summary')
    fg = e10['forgeries']
    v['a5_decision_only'] = n(fg['decision_only_accepted'])
    v['a5_unauth'] = n(fg['decision_only_accepted_with_duties_unauthenticated'])
    claim(fg['pinned_decision_only_rejected'] == fg['pinned_decision_only_n'], 'pinning rejects decision-only certificates')
    claim(e10['invalid_rejected'] == e10['invalid_claims'], 'every invalid claim rejected')
    v['a5_invalid'] = n(e10['invalid_claims'])
    v['e10_rejected'] = v['a5_invalid']
    claim(e10['honest_accepted'][0] == e10['honest_accepted'][1], 'every honest certificate accepted')
    v['a5_honest'] = n(e10['honest_accepted'][0])
    ob = get('e10', 'sets')
    v['ob_km_bits'] = n(ob['kmarket-hier']['cost']['16']['S1_first_bits']['mean_extra_pages'], 3)
    v['ob_km_nobits'] = n(ob['kmarket-hier']['cost']['16']['S1_first_nobits']['mean_extra_pages'], 3)
    facpl = ['epsos', 'alice-consent', 'alice-eprescription', 'alice-edispensation', 'patient-consent']
    v['ob_facpl_bits'] = span([ob[s]['cost']['16']['S1_first_bits']['mean_extra_pages'] for s in facpl], 3)
    v['ob_facpl_nobits'] = span([ob[s]['cost']['16']['S1_first_nobits']['mean_extra_pages'] for s in facpl], 3)
    xv = get('rulel', 'gpms', 'xi_variants', 'W3', '16', 'xi_of_u2')
    v['gpms_extra'] = n(xv['first_bits_U1']['extra_pages'], 3)
    v['gpms_u1_pct'] = pct(xv['first_bits_U1']['extra_percent'])
    v['gpms_rulea_pct'] = pct(xv['first_bits_A']['extra_percent'])
    claim(xv['first_bits_A']['extra_percent'] < xv['first_bits_U1']['extra_percent'], 'rule A is cheaper')
    qs = get('rulel', 'breakdown', 'gpms_w3_k16', 'U1', 'steps')['by_outcome.attribute_quoted_by_an_applying_obligation']
    v['gpms_quote_share'] = pct(qs['percent_of_extra'])
    rlv = get('rulel', 'verdict')
    claim(rlv['all_soundness_checks_passed'] and not rlv['integrate_rule_l'], 'rule L sound and off')
    v['rulel_checks'] = n(get('rulel', 'soundness', 'total', 'checks'))
    # ---------------------------------------------------------------- bitemporal
    u = get('e7', 'uci')
    claim(u['history_independence']['all_equal'] and u['incremental_equals_full_rebuild'], 'same root hash, equal to the full rebuild')
    d1 = u['epochs']['1d']
    v['uci_pages'] = n(d1['final_pages'])
    v['uci_dirty_p50'] = pct(d1['dirty_share_of_store_percent']['p50'], 2)
    v['uci_dirty_p99'] = pct(d1['dirty_share_of_store_percent']['p99'], 2)
    v['uci_saving'] = n(d1['saving_factor_vs_full_republication'], 1)
    v['iam_saving'] = n(get('e7', 'iamtrail', 'epochs', '1d', 'saving_factor_vs_full_republication'), 1)
    v['uci_changed_pct'] = pct(100.0 * d1['facts_changed'] / d1['events'])
    v['trie_k'] = n(get('e7', 'meta', 'k'))
    r8 = get('e8', 'uci', 'reference', 'by_epoch', '1d', 'all')
    claim(r8['asof_online_differs_from_final_truth'] == r8['one_axis_cache_differs_from_truth'], 'online errors identical')
    v['e8_queries'] = n(r8['queries'])
    v['e8_online'] = pct(r8['asof_online_differs_from_final_truth_percent'], 2)
    v['e8_one_axis'] = pct(r8['one_axis_fresh_cache_differs_from_truth_percent'], 2)
    c8 = get('e8', 'uci', 'certificates')
    au = c8['audit_at_the_end']
    claim(au['reverified_against_own_manifest'] == c8['issued_online'] and au['final_certificate_rejected'] == 0
          and au['final_store_differs_from_truth'] == 0, 'all as-of certificates re-verify; final store equals the truth')
    v['e8_certs'] = n(c8['issued_online'])
    v['e8_changed'] = n(au['decision_changed_since_issue'])
    v['e8_changed_pct'] = pct(c8['decision_changed_since_issue_percent'], 2)
    # ---------------------------------------------------------------- WAN
    e4 = wan['e4']
    claim(e4['wrong_decisions'] == 0 and e4['failed'] == 0 and e4['certificates_rejected'] == 0 and e4['cell_errors'] == 0,
          'no wrong decision')
    stores = sorted({c['store'] for c in e4['cells']})
    v['wan_stores_w'] = n(len(stores))
    v['wan_configs'] = n(e4['configurations'])
    v['wan_rounds_w'] = word(wan['meta']['rounds'])
    v['wan_requests'] = n(e4['requests_measured'])
    v['wan_wrong'], v['wan_failed'] = word(e4['wrong_decisions']), word(e4['failed'])
    ka = [c for c in e4['cells'] if c['tls'] == 'keepalive' and c['connect'] == 'eager']
    v['wan_ka_cells'] = n(len(ka))
    xs, ys = [c['round_trips_mean'] for c in ka], [c['latency']['mean_ms'] for c in ka]
    mx, my = mean(xs), mean(ys)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    r2 = 1 - sum((y - (my + slope * (x - mx))) ** 2 for x, y in zip(xs, ys)) / sum((y - my) ** 2 for y in ys)
    claim(abs(slope - w0['https_ping_rtt_ms']['p50']) / w0['https_ping_rtt_ms']['p50'] < 0.1 and r2 > 0.95,
          'mean latency is linear in mean round trips, slope close to the round-trip time')
    v['wan_fit_slope'], v['wan_fit_r2'] = n(slope, 1), n(r2, 3)
    vb = wan['comparisons']['vs_B0_batch']['keepalive']
    v['wan_s2_notslower'] = of(vb['S2@k16']['not_slower_by_median'], vb['S2@k16']['stores'])
    v['wan_ri_notslower'] = of(vb['S2@k16+root_inline']['not_slower_by_median'], vb['S2@k16+root_inline']['stores'])
    claim(vb['S2@k16']['not_slower_by_median'] < vb['S2@k16']['stores'], 'the lazy walk is slower on some store')
    savings = []
    for x in wan['comparisons']['tiers']:
        if x['strategy'] == 'S2':
            ka = x['keepalive']
            savings += [ka['0']['mean_ms'] - ka['1']['mean_ms'], ka['1']['mean_ms'] - ka['2']['mean_ms']]
    v['tier_saving'] = n(sorted(savings)[len(savings) // 2], 1)
    ti = wan['tier_identity']
    claim(ti['mismatches'] == 0, 'tier identity exact')
    v['tier_checks'] = n(ti['checks'])
    lz = [x for x in wan['comparisons']['lazy_connect']
          if x['store'] == 'itrust3-10' and x['strategy'] == 'S2' and x['tls'] == 'cold'][0]
    claim(lz['mean_saving_ci95_ms'][0] > 0, 'lazy connect saving significant on iTrust-10')
    v['lazy_it10_pct'] = pct(100.0 * lz['mean_saving_share'], 0)
    best = wan['comparisons']['best_by_mean']['keepalive']
    nb = sum(1 for x in best.values() if x['label'].startswith('HYB'))
    v['hyb_best_ka'] = of(nb, len(best))
    hy = [x for x in wan['comparisons']['hybrid'] if x['store'] == 'itrust3-10'][0]
    v['hyb_it10'] = n(hy['HYB@k16+L2|keepalive']['mean_ms'], 1)
    v['oneshot_it10'] = n(hy['one-shot@k16+root_inline|keepalive']['mean_ms'], 1)
    v['hyb_it10_local'] = pct(100.0 * hy['HYB@k16+L2|keepalive']['local_share'], 0)
    v['tls_cold'] = n(w0['tls_cold_handshake_ms']['p50'], 1)
    v['tls_cold_rtt'] = n(w0['tls_cold_handshake_ms']['p50'] / w0['https_ping_rtt_ms']['p50'], 1)
    e5 = wan['e5']
    v['e5_pull_gz_span'] = span([r['pull_gzip_total_ms_p50'] for r in e5.values()], 0)
    v['e5_bundle_span'] = span([wan['epochs'][s]['1']['total_ms_p50'] for s in e5], 0)
    lt1 = [s for s, r in e5.items() if r['N_star']['one-shot@k16+root_inline'].get('N_star_gzip') is None
           or r['N_star']['one-shot@k16+root_inline']['N_star_gzip'] < 1]
    v['e5_lt1'] = of(len(lt1), len(e5))
    e50 = get('tls', 'e5')
    xacml5 = [s for s in e50 if not s.startswith('iam')]
    wins = [s for s in xacml5 if e50[s]['by_rtt']['0']['N_star_raw_one_shot'] == 'unbounded'
            and e50[s]['by_rtt']['0']['certificate_one_shot_p50_ms'] < e50[s]['by_rtt']['0']['balana_eval_ms']]
    claim(len(wins) == len(xacml5), 'at RTT 0 the one-shot certificate beats Balana on every XACML set for every N')
    v['e5_rtt0_wins'] = word(len(wins))
    # ---------------------------------------------------------------- concurrency
    ep = get('e6w', 'epochs')
    claim(ep['dirty_pages_per_epoch']['min'] == ep['dirty_pages_per_epoch']['max'], 'constant dirty pages per epoch')
    v['conc_rules'] = v['itrust40_rules']
    v['conc_dirty_w'] = word(ep['dirty_pages_per_epoch']['min'])
    v['conc_pages'] = n(ep['index_pages'])
    v['conc_policy_mb'] = n(ep['policy_bytes'] / 1e6, 1)
    chw = e6w_runs('cert-hier')
    claim(all(r['rejected'] == 0 for r in J('e6w')['closed_loop']), 'no rejected certificate on the laptop')
    v['conc_peak_win'] = n(max(r['throughput_per_s'] for r in chw if r['period_ms'] == 1000))   # U7: an epoch every second, as Fig. 6 and Table S14
    v['conc_requests_win'] = n(sum(r['completed'] for r in chw) / 1e6, 1)
    chw1 = sorted(e6w_runs('cert-hier', 1000), key=lambda r: r['readers'])
    v['conc_pub_win1'] = n(chw1[0]['publish_or_reload_ms']['p50'], 1)
    v['conc_pub_win32'] = n(chw1[-1]['publish_or_reload_ms']['p50'], 1)
    claim(chw1[0]['readers'] == 1 and chw1[-1]['readers'] == max(r['readers'] for r in chw1), 'one and the most readers')
    sat = get('e6l', 'saturation', 'cert-hier')
    v['conc_peak_vm'] = n(sat['u4_best_throughput'])
    v['conc_sat_vm_w'] = word(sat['u4_saturates_at_readers'])
    cv = get('e6l', 'cert_vs_baselines')
    v['conc_ratio_span'] = span([x['throughput_ratio'] for x in cv if x['period_ms'] == 1000], 1)   # U7: the one-second period
    claim(get('e6l', 'cert_hier_on_schedule') and get('e6l', 'rejected_total') == 0, 'Cert-Hier on schedule, nothing rejected')
    sw = [x for x in get('e6l', 'publication_shortfall') if x['system'] == 'balana-swap' and x['period_ms'] == 1000]
    sw.sort(key=lambda x: x['readers'])
    claim(len(sw) == 2 and sw[0]['epochs_due'] == sw[1]['epochs_due'], 'two shortfalls at the one-second period')
    v['conc_swap16'], v['conc_swap32'] = word(sw[0]['epochs_published']), word(sw[1]['epochs_published'])
    v['conc_due'] = word(sw[0]['epochs_due'])
    v['conc_swap_r1'], v['conc_swap_r2'] = n(sw[0]['readers']), n(sw[1]['readers'])
    chl = sorted(e6l_runs('cert-hier', 1000), key=lambda r: r['readers'])
    rmax = max(r['readers'] for r in chl)
    v['conc_rmax'] = n(rmax)
    v['conc_p50_span'] = span([r['latency_us']['p50'] for r in chl if r['readers'] >= 2], 1)
    v['conc_p99_32'] = n([r for r in chl if r['readers'] == rmax][0]['latency_us']['p99'] / 1000, 1)
    sf = get('e6l', 'slice_fit')
    v['conc_wait_4'] = pct(100.0 * sf[0]['wait_share_of_thread_time'], 0)
    v['conc_wait_r1_w'] = word(sf[0]['readers'])
    claim(sf[-1]['readers'] == rmax, 'the last slice fit is at the largest reader count')
    v['conc_wait_32'] = pct(100.0 * sf[-1]['wait_share_of_thread_time'], 0)
    gc_top = [(r.get('gc') or {}).get('longest_ms') for r in chl if r['readers'] == rmax][0]
    claim(gc_top is not None and gc_top * 1000 < [r for r in chl if r['readers'] == rmax][0]['latency_us']['p99'],
          'the longest GC pause is far below the p99 at the most readers')
    v['conc_gc_max'] = n(gc_top, 1)
    v['conc_steal'] = pct(get('e6l', 'steal_check', 'max_steal_pct'), 3)
    rw = [r for r in get('e6w', 'open_loop') if r['system'] == 'balana-rwlock']
    v['mg1_interrupt_span'] = span([r['measured_over_model']['simulation_mean'] for r in rw if r['period_ms'] == 1000], 2)
    v['mg1_vacation_span'] = span([1.0 / r['measured_over_model']['multiple_vacation'] for r in rw], 2)
    # ---------------------------------------------------------------- leakage and PIR
    reqs = {s: get('tls', 'a1', s, 'requests') for s in A1_STORES}
    claim(len(set(reqs.values())) == 1, 'same number of requests per store')
    v['a1_requests'] = n(reqs['gpms'])
    up, upd = a1('uci_asof_first_150000_events', 'plain'), a1('uci_asof_first_150000_events', 'padded')
    ip, ipd = a1('xacml_itrust3_40', 'plain'), a1('xacml_itrust3_40', 'padded')
    v['a1_uci_plain'], v['a1_uci_padded_w'] = n(up['distinct_response_sizes']), word(upd['distinct_response_sizes'])
    v['a1_it40_plain'], v['a1_it40_padded_w'] = n(ip['distinct_response_sizes']), word(ipd['distinct_response_sizes'])
    v['a1_uci_bits'] = n(upd['I_decision_size_bits_plugin'], 3)
    v['a1_it40_bits'] = n(ipd['I_decision_size_bits_plugin'], 2)
    v['a1_gpms_req_bits'] = n(a1('gpms', 'plain')['I_decision_request_size_bits_plugin'], 2)
    claim(a1('gpms', 'padded')['I_decision_request_size_bits_plugin'] == 0, 'padded requests carry nothing')
    var = [a1(s, 'padded+paced, variable-width headers')['distinct_response_sizes'] for s in A1_STORES]
    fix = [a1(s, 'padded+paced')['distinct_response_sizes'] for s in A1_STORES]
    claim(all(a >= b for a, b in zip(var, fix)) and sum(var) > sum(fix), 'decimal headers multiply the padded sizes')
    cap = get('tls', 'a1_header_token_cap', 'iam_bundle')
    v['cap_lo'], v['cap_hi'] = word(8), n(64)
    v['cap_lo_bytes'], v['cap_hi_bytes'] = n(cap['8']['mean_padded_bytes']), n(cap['64']['mean_padded_bytes'])
    v['cap_ratio'] = n(cap['64']['mean_padded_bytes'] / cap['8']['mean_padded_bytes'], 1)
    v['cap_lo_pages'], v['cap_hi_pages'] = n(cap['8']['mean_pages'], 3), n(cap['64']['mean_pages'], 3)
    pir = J('pir4')
    claim(pir['all_recovered_byte_for_byte'] and pir['shapes_measured'] == pir['shapes_total'], 'SimplePIR recovers every page')
    v['pir_shapes'] = n(pir['shapes_total'])
    v['pir_c_go'] = n(pir['summary']['answer_c_over_go_same_xeon (>= 0.1 ms)']['median'], 2)
    hints = [t['hint_mib'] for t in pir['table'] if t.get('hint_mib')]
    v['pir_hint_span'] = n(min(hints), 2) + '--' + n(max(hints), 1)
    # ---------------------------------------------------------------- WIRE v2.2 (U7, phase 7A)
    v22 = J('v22')
    claim(v22['verdict'] == 'PASS' and all(v22['checks'].values()), 'the WIRE v2.2 campaign passed')
    a22, b22 = v22['A_split_view_replay'], v22['B_a4_campaign']
    claim(a22['leaf_index_A'] == sv['leaf_index_A'] and a22['leaf_index_B'] == sv['leaf_index_B'] and a22['epoch'] == sv['epoch']
          and a22['v22_accept_A_reject_B_everywhere'] and a22['old_accept_both_everywhere'], 'the replay of finding K under v2.2')
    claim(b22['new_family_v22_rejected'] == b22['new_family_bundles'] == b22['new_family_v21_accepted'] > 0,
          'every bundle of the new family refused by v2.2 and accepted by v2.1')
    claim(b22['pairs_where_v22_accepts_exactly_one'] == b22['pairs_of_one_epoch'] and b22['regression_count'] == 0,
          'exactly one manifest per epoch, no regression')
    v['v22_family'], v['v22_pairs'], v['v22_bundles'] = n(b22['new_family_bundles']), n(b22['pairs_of_one_epoch']), n(b22['bundles'])
    for k, x in v.items():
        if not isinstance(x, str):
            raise TypeError(f'{k} is not a string')
    return v


def esm_values():
    """The values of the ESM: those of the manuscript and a few more."""
    v = values()
    lean = J('lean')
    v22 = J('v22')
    b22, c22, f22 = v22['B_a4_campaign'], v22['C_quorum'], v22['F_transparency']
    claim(set(b22['v21_to_v22_code_changes']) == {'26->30', '0->30'}, 'v2.2 changes only R_INCLUSION to R_POSITION and the split views')
    v['v22_stores'] = n(b22['stores'])
    v['v22_code_changes'] = n(b22['v21_to_v22_code_changes']['26->30'])
    claim(c22['v22_as_expected_all'] and c22['v21_as_expected_all'] and c22['v22_three_languages_agree'], 'quorum grid as expected')
    v['v22_quorum_cfgs'], v['v22_quorum_refused'], v['v22_quorum_v21'] = (n(c22['grid_configurations']), n(c22['refused_by_rule_2_2a']),
                                                                       n(c22['accepted_by_v21_refused_by_v22']))
    claim(f22['honest_accepted_by_v22'] and f22['v22_equal_v21_outside_the_new_family'], 'transparency suite unchanged under v2.2')
    v['v22_transparency'] = n(f22['cases'] - f22['families']['manifest_of_another_epoch_at_this_leaf']['cases'])
    v['lean_groups'] = n(lean['u5b']['pair']['groups'])
    v['lean_entries'] = n(lean['u5b']['pair']['entries'])
    lc = get('four', 'lines_changed_by_v21')
    claim(lc['all_on_the_unflagged_first_applicable_store'], 'v2.1 changes verdicts on the unflagged store only')
    v['v21_lines_changed'] = word(lc['count'])
    sv = get('probe5c', 'B_split_view_without_binding')
    v['sv_log_size'] = word(sv['log_size'])
    v['oos_policies'] = n(get('e1', 'fuzz', 'indeterminate-rich-b', 'balana', 'policies'))
    keys = list(sv['verdicts'])
    plain = [k for k in keys if k.endswith(', no pin') and 'as_shipped' not in k]
    shipped = [k for k in keys if 'as_shipped' in k]
    pinned = [k for k in keys if 'pinned' in k]
    claim(len(plain) == 6 and {k.split('_')[0] for k in plain} == {'python', 'java', 'rust'}
          and sorted(k.split('_')[0] for k in shipped) == ['java', 'rust']
          and sorted(k.split(',')[0] for k in pinned) == ['python_v20', 'python_v21']
          and len(plain) + len(shipped) + len(pinned) == len(keys),
          'split view: v2.0 and v2.1 in three languages, two binaries as shipped, two pinned Python runs')
    claim(all(x == [0, 0] for x in sv['verdicts'].values()), 'split view: every configuration accepts both manifests')
    claim(sv['u3_split_view_mutation_logs_the_second_manifest'] is False and sv['binding_rule_accepts_exactly_one'],
          'split view: the earlier mutation never logged the second manifest; the position rule accepts one')
    empty = [x for x in get('probe5c', 'A_tree_form_needs_nonempty_clauses') if any(len(c) == 0 for c in x['clauses'])]
    claim(all(not x['satisfiable'] and x['condition']['E'] == ['D'] and x['tree']['E'] != ['D'] for x in empty),
          'every formula with an empty clause is unsatisfiable; the condition form gives D, the tree form does not')
    v['sv_cex_tree'] = word(len(empty))
    vset = {'NA': r'\NA', 'P': r'\Pm', 'D': r'\Dn', 'IP': r'\IP', 'ID': r'\ID', 'IDP': r'\IDP'}

    def latex_set(E):
        return '$\\{' + ','.join(vset[e] for e in E) + '\\}$'

    sets = [latex_set(x['tree']['E']) for x in empty]
    v['sv_cex_tree_sets'] = ', '.join(sets[:-1]) + ' and ' + sets[-1]
    kinds = list(dict.fromkeys(sets))
    v['sv_cex_tree_kinds'] = ', '.join(kinds[:-1]) + ' or ' + kinds[-1]
    ctrl = [x for x in get('probe5c', 'A_tree_form_needs_nonempty_clauses') if x['clauses'] == [[1], [-1]]]
    claim(len(ctrl) == 1 and ctrl[0]['condition']['E'] == ['D'] and ctrl[0]['tree']['E'] == ['D'],
          'the control x1 and not x1 gets D in both forms')
    vc = [r for r in J('e3')['vertex_cover'] if 'edges' in r]
    v['e3_edges_span'] = span([r['edges'] for r in vc], 0)
    sm = get('e1', 'summary')
    v['bal_profile_diff'] = n(sm['balana_profile_decision_differs_from_standard'])
    v['af_profile_diff'] = n(sm['authzforce_profile_decision_differs_from_standard'])
    ct = get('cedar', 'total')
    v['cedar_policy_error'] = n(ct['cli_plain_requests_with_a_policy_error'])
    v['cedar_refused_entities'] = n(ct['allow_while_a_forbid_was_skipped__schema__refused:entities_do_not_conform_to_schema'])
    v['cedar_refused_context'] = n(ct['allow_while_a_forbid_was_skipped__schema__refused:context_lacks_required_attribute'])
    v['cedar_schema_refused'] = n(ct['cli_schema_refused'])
    v['cedar_noschema_flip'] = n(ct['cli_noschema_asis_decision_mismatch_vs_oracle'])
    pr = get('cedar', 'extended', 'probes')
    v['cedar_probes'], v['cedar_probe_div'] = n(pr['probes']), n(pr['divergences'])
    tc = get('iam', 'iam', 'traps', 'counts')
    v['forall_clauses'] = n(tc['Allow_forallvalues_positive_clauses'])
    v['forall_unguarded'] = n(tc['Allow_forallvalues_positive_unguarded'])
    v['forall_policies'] = n(tc['policies_with_Allow_forallvalues_positive_unguarded'])
    cf = get('iam', 'iam', 'per_policy', 'counterfactual')
    v['cf_vacuous'], v['cf_allow'], v['cf_ifexists'] = n(cf['allow_needs_vacuous_forall']), n(cf['allow']), n(cf['allow_needs_ifexists_absent'])
    for k, x in v.items():
        if not isinstance(x, str):
            raise TypeError(f'{k} is not a string')
    return v


if __name__ == '__main__':
    vals = values()
    for k in sorted(vals):
        print(f'{k:22s} {vals[k]}')
    print(len(vals), 'values,', len(CLAIMS), 'claims checked')
