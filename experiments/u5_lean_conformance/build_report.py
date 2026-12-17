import sys; sys.dont_write_bytecode = True
r"""U5 report builder: results/*.json + templates -> U5_LEAN_CATALOG_EN.md, U5_SUMMARY_REPORT_VI.md.

    python -I -B -X utf8 build_report.py

Every number comes from the result files (placeholders {{NAME}}, generated tables {{TABLE_*}}),
including results/u5b_four_way.json of the U5b four-way check and, for U5c, the `u5c` block of
results/u5_lean_theorems_and_parity.json and results/u5c_probe_findings.json.
The builder refuses to write unless results/u5_test_report.json says that the last full test run
passed (T12, which looks at the two generated files themselves, is not required).  Build time,
number of tests and of checks are quoted from the last run from scratch
(results/u5_test_report_clean.json, written by `test_u5_all.py clean`) when that run passed too.
Vietnamese text uses the decimal comma and the dot for thousands.
"""
import json
import re
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE / 'results'
TMPL_VI = HERE / 'templates' / 'U5_SUMMARY_REPORT_VI.tmpl.md'
TMPL_EN = HERE / 'templates' / 'U5_LEAN_CATALOG_EN.tmpl.md'
OUT_VI = HERE / 'U5_SUMMARY_REPORT_VI.md'
OUT_EN = HERE / 'U5_LEAN_CATALOG_EN.md'
GOLDEN7 = ['values', 'folds', 'lemma5', 'proposition6', 'theorem1', 'theorem7', 'certificates']
AUX5 = ['theorem4_bag_free', 'header_compiler', 'rule_L', 'closure_bag', 'tier_law']
SECTION_VI = {
    'values': 'V6, ψ, swap, Kleene, Bảng 4, Bảng 6–7', 'folds': '10 họ: bảng ⊕, γ, φ, hấp thụ, dãy gộp; giả mã Phụ lục C',
    'lemma5': 'φ(1), NA-strict, 1.540 mặt nạ nâng, bẫy ba chế độ', 'proposition6': 'κ_P, κ_D, phản ví dụ mục 2, IAM / Cedar',
    'theorem1': 'V(C), E(C), giá trị chuẩn, bag_free, key_read_once', 'theorem7': 'quyết định, W_μ (Định nghĩa 5), thủ tục Ob (U1 và Luật L)',
    'certificates': 'verify: chứng chỉ thật và giả mạo, từng lý do', 'theorem4_bag_free': 'như theorem1, trên 24 kho mới (k = 2 và 4)',
    'header_compiler': 'header do Lean tính so với header của Python', 'rule_L': 'kiểm U1 và Luật L trên lát cắt; đối chiếu W_μ',
    'closure_bag': 'túi PX, tổ tiên; khớp ⇔ giao khác rỗng; làm thô', 'tier_law': 'lượt khứ hồi theo L, hồ sơ; số trung bình của U4'}
SECTION_SRC = {n: 'u1_golden_vectors.json' for n in GOLDEN7}
SECTION_SRC.update({n: 'u5_aux_vectors.json' for n in AUX5})
SECTION_SRC['header_compiler'] = 'hai tệp trên'
SECTION_SRC['tier_law'] = 'u5_aux_vectors.json + tiers_offline.json (U4)'
MODULE_VI = {
    'Basic': 'liệt kê hữu hạn, danh sách như tập hợp', 'Algebra': 'V6, 14 trạng thái, 10 họ, Bổ đề 1, Phụ lục C',
    'Model': 'túi, 6 dạng nguyên tử, công thức Kleene, định giá trừu tượng, F5', 'Index': 'trang, khe, header, lát cắt, V(C), E(C)',
    'Soundness': 'Định lý 1, Mệnh đề 8', 'Header': 'Con_own, Merge, header chính tắc, Bổ đề 2, 3, 5',
    'Refine': 'bộ biên dịch header, Mệnh đề 5.2, hai phản ví dụ naive', 'Collapse': 'Mệnh đề 6, Hệ quả 6.1',
    'Closure': 'Bổ đề U2.1', 'Tiers': 'định luật tầng, HYB', 'Obligations': 'W_μ, thủ tục Ob, Luật L (định nghĩa)',
    'ObligationsProof': 'Định lý 7, 7′', 'WireV21': 'bản vá FA của WIRE v2.1: hai lớp, không hồi quy, phản ví dụ v2.0',
    'Exactness': 'Định lý 4 với (B1), (B2), (B3); Rich1 / Rich2 dạng cú pháp',
    'Layout': 'độc lập bố cục; ví dụ (B1), (B3); phản ví dụ nửa-cặp',
    'Padding': 'Định lý 2, Hệ quả 3 (đều nhịp), Hệ quả 4 (chi phí đệm); phản ví dụ header thập phân',
    'Complexity': 'Bổ đề 4, Định lý 3 (a), (b), (b*), (c), Mệnh đề 9',
    'EpochCrypto': 'trie chính tắc, bảo trì epoch; RFC 9162; quorum witness; ràng buộc đầu-cuối'}
GROUP_VI = {
    'Values and tables': 'Giá trị và các bảng (V6, 14 trạng thái, F5, Bảng 4, 6–7)', 'Lemma 1': 'Bổ đề 1', 'Lemma 2': 'Bổ đề 2',
    'Lemma 3': 'Bổ đề 3', 'Lemma 5': 'Bổ đề 5', 'Corollary 5.1': 'Hệ quả 5.1 (bẫy naive)',
    'IAM permissions-boundary counterexample': 'Phản ví dụ IAM Permissions Boundary', 'Proposition 5.2': 'Mệnh đề 5.2',
    'Proposition 6': 'Mệnh đề 6 (Collapse)', 'Corollary 6.1': 'Hệ quả 6.1', 'Lemma U2.1': 'Bổ đề U2.1', 'Theorem 1': 'Định lý 1',
    'Proposition 8': 'Mệnh đề 8', 'Theorem 4': 'Định lý 4', 'Theorem 7': 'Định lý 7 (gồm WIRE v2.1)', "Theorem 7'": 'Định lý 7′ (Luật L)',
    'Tier-identity law': 'Định luật tầng', 'HYB': 'HYB',
    'Theorem 3': 'Định lý 3 (a, b, b*, c)', 'Lemma 4': 'Bổ đề 4 (thế giới túi nhỏ)', 'Proposition 9': 'Mệnh đề 9 (cận dưới LB)',
    'Theorem 2': 'Định lý 2 (đệm lũy thừa b)', 'Corollary 3 (paced queries)': 'Hệ quả 3 (truy vấn đều nhịp)',
    'Corollary 4 (padding overhead)': 'Hệ quả 4 (chi phí đệm)', 'Proposition on epochs': 'Mệnh đề Bảo trì Epoch',
    'End-to-end cryptographic binding': 'Mệnh đề Ràng buộc Mật mã Đầu-Cuối'}
U5C_VI = {'theorem3a_cnf': ('u5c_vectors.json: cnf', 'E(C), V(C) của hai dạng gadget CNF; Định lý 3(a); mệnh đề rỗng'),
          'theorem3b_vc': ('u5c_vectors.json: vc', 'tối ưu MIN-CERT (optPages trên mọi tập khoá) = m + 1 + τ = optimal_cut'),
          'theorem3bstar_qsat': ('u5c_vectors.json: qsat', 'chân trị ∃∀; semantic_min_cert của U1; E(C) = {P} trên chứng chỉ n + 2'),
          'theorem3c_dp': ('u5c_vectors.json: dp', 'optPages = u1_search.min_index_pages (số trang, quyết định); lb_idx'),
          'merkle_rfc9162': ('u5c_vectors.json: merkle', 'MTH, PATH, PROOF đúng từng byte với u3_crypto; phán quyết lặp = đệ quy'),
          'theorem2_padding': ('u5c_vectors.json: padding', 'padCount = pow2 của U3; độ dài khung; Hệ quả 3, 4'),
          'epoch_trie': ('u5c_vectors.json: trie', 'gia tăng = dựng lại; gốc = tham chiếu Python; vùng bẩn ≤ Δ·D + 1')}
U5C_EN = {'theorem3a_cnf': 'E(C), V(C) of both CNF gadgets; Theorem 3(a); empty clauses',
          'theorem3b_vc': 'MIN-CERT optimum (optPages over every key set) = m + 1 + tau = optimal_cut',
          'theorem3bstar_qsat': 'exists-forall truth; semantic_min_cert of U1; E(C) = {P} on the certificate of n + 2',
          'theorem3c_dp': 'optPages = u1_search.min_index_pages (pages, decision); lb_idx',
          'merkle_rfc9162': 'MTH, PATH, PROOF byte for byte with u3_crypto; iterative verdicts = recursive',
          'theorem2_padding': 'padCount = pow2 of U3; frame length; Corollaries 3 and 4',
          'epoch_trie': 'incremental = rebuild; roots = Python reference; dirty region <= Delta D + 1'}
NOT_MAIN = ['Values and tables', 'IAM permissions-boundary counterexample']
CONF_VI = {'python_v20, no pin': 'Python v2.0 (U3), không ghim', 'python_v20, pinned at the older checkpoint': 'Python v2.0 (U3), ghim checkpoint cũ',
           'python_v21, no pin': 'Python v2.1, không ghim', 'python_v21, pinned at the older checkpoint': 'Python v2.1, ghim checkpoint cũ',
           'java_v20, no pin': 'Java v2.0, dựng lại từ nguồn U3', 'rust_v20, no pin': 'Rust v2.0, dựng lại từ nguồn U3',
           'java_v21, no pin': 'Java v2.1', 'rust_v21, no pin': 'Rust v2.1',
           'java_v20_as_shipped_by_U3, no pin': 'Java v2.0, tệp lớp U3 đã dựng sẵn', 'rust_v20_as_shipped_by_U3, no pin': 'Rust v2.0, `verifier.exe` U3 đã dựng sẵn'}
IMPL_VI = {'lean_v20': 'Lean (dự đoán, `Index.obligations20`)', 'python_v20': 'Python `u3_ref` (U3)',
           'java_v20': 'Java, dựng lại từ nguồn U3 không sửa', 'rust_v20': 'Rust, dựng lại từ nguồn U3 không sửa',
           'java_v20_as_shipped_by_U3': 'Java, tệp lớp U3 đã dựng sẵn', 'rust_v20_as_shipped_by_U3': 'Rust, `verifier.exe` U3 đã dựng sẵn',
           'lean_v21': 'Lean (`Index.obligations`, `Page.faCheck`)', 'python_v21': 'Python `u3_ref_v21`',
           'java_v21': 'Java v2.1', 'rust_v21': 'Rust v2.1'}
IMPL_EN = {'lean_v20': 'Lean (prediction, `Index.obligations20`)', 'python_v20': 'Python `u3_ref` (U3)',
           'java_v20': 'Java, rebuilt from the unchanged U3 source', 'rust_v20': 'Rust, rebuilt from the unchanged U3 source',
           'java_v20_as_shipped_by_U3': 'Java, class files as shipped by U3', 'rust_v20_as_shipped_by_U3': 'Rust, `verifier.exe` as shipped by U3',
           'lean_v21': 'Lean (`Index.obligations`, `Page.faCheck`)', 'python_v21': 'Python `u3_ref_v21`',
           'java_v21': 'Java v2.1', 'rust_v21': 'Rust v2.1'}
GROUPS_VI = {'golden': 'golden: 18 chứng chỉ và các bản giả mạo đã ghi', 'fixed': 'ca cố định của U1, ba ngữ nghĩa, kèm đột biến',
             'rule_L': 'chứng chỉ Luật L, manifest có và không có cờ', 'sets': 'K-Market và GPMS, k = 16, kèm đột biến',
             'fa_exploit': 'kho first-applicable năm luật, có và không có cờ', 'pair': 'kho có nguyên tử hai khoá'}
GROUPS_EN = {'golden': 'golden: 18 certificates and their recorded forgeries', 'fixed': 'fixed cases of U1, three semantics, with mutants',
             'rule_L': 'rule L certificates, manifest with and without the flag', 'sets': 'K-Market and GPMS, fan-out 16, with mutants',
             'fa_exploit': 'five-rule first-applicable store, with and without the flag', 'pair': 'stores with two-key atoms'}


def load(p):
    return json.loads(Path(p).read_text(encoding='utf-8'))


def vn(x, d=0):
    if isinstance(x, bool):
        return 'có' if x else 'không'
    if isinstance(x, int) or d == 0:
        return f'{int(round(x)):,}'.replace(',', '.')
    s = f'{x:,.{d}f}'
    return s.replace(',', '§').replace('.', ',').replace('§', '.')


def en(x):
    return f'{x:,}'


def axs(a):
    return '∅' if not a else '{' + ', '.join(sorted(a)) + '}'


def fill(text, vals):
    def rep(m):
        k = m.group(1)
        if k not in vals:
            raise KeyError('no value for {{%s}}' % k)
        return str(vals[k])
    return re.sub(r'\{\{([A-Za-z0-9_]+)\}\}', rep, text)


def main():
    rep = load(RES / 'u5_test_report.json')
    need = [t for t in rep['tests'] if t['code'] != 'T12']
    if not rep.get('full_run') or not all(t['pass'] for t in need):
        raise SystemExit('the last full test run did not pass: no report is written')
    j = load(RES / 'u5_lean_theorems_and_parity.json')
    clean = RES / 'u5_test_report_clean.json'
    if clean.exists():
        rc = load(clean)
        t04 = [t for t in rc['tests'] if t['code'] == 'T04']
        if (rc.get('full_run') and all(t['pass'] for t in rc['tests'] if t['code'] != 'T12') and len(rc['tests']) == len(rep['tests'])
                and t04 and t04[0]['info']['theorems'] == j['audit']['theorems']):
            rep = rc                         # same sources, built from scratch: quote that run
            j['build'] = [t for t in rc['tests'] if t['code'] == 'T03'][0]['info']
    pr = load(RES / 'u5_probe_findings.json')
    fw = load(RES / 'u5b_four_way.json')
    if fw['verdict'] != 'PASS':
        raise SystemExit('the four-way check did not pass: no report is written')
    par, aud, src, bld = j['parity'], j['audit'], j['sources'], j['build']
    secs = par['sections']
    lines = src['lean_lines']
    thm_by_mod = {}
    for t in j['theorems']:
        thm_by_mod[t['module']] = thm_by_mod.get(t['module'], 0) + 1
    order = ['Basic', 'Algebra', 'Model', 'Index', 'Soundness', 'Header', 'Refine', 'Collapse', 'Closure', 'Tiers',
             'Obligations', 'ObligationsProof', 'WireV21', 'Exactness', 'Layout', 'Padding', 'Complexity', 'EpochCrypto']
    fc, ps, man = fw['counts'], fw['pair']['stats'], fw['provenance']['v21_manifest']['files']
    ex_all = fw['fa_exploit']['stores']['ordered flag removed']['modes']['all']
    ex_rows = [r for r in fw['fa_exploit']['certificates'] if not r['flagged'] and r['mode'] == 'all' and not r['rule_l']]
    ex_v20 = [r for r in ex_rows if r['claim'] == 'the list of the v2.0 walk'][0]
    ex_v21 = [r for r in ex_rows if r['claim'] == 'the list of the v2.1 walk'][0]
    groups = {}
    for e in j['catalog']:
        g = groups.setdefault(e['group'], {'entries': 0, 'theorems': 0, 'complete': True, 'first': e['theorems'][0]['theorem']})
        g['entries'] += 1
        g['theorems'] += len(e['theorems'])
        g['complete'] &= e['scope'].startswith('complete')
    n_groups_complete = sum(1 for g in groups.values() if g['complete'])
    tests = {t['code']: t for t in rep['tests']}
    a_bad = pr['A_theorem7_all_needs_ordered_FA']['modes']['ordered flag removed']
    a_good = pr['A_theorem7_all_needs_ordered_FA']['modes']['ordered (as compiled)']
    b = pr['B_theorem4_needs_satisfiable_tests']
    b_deg = [v for k, v in b.items() if 'no passing value' in k][0]
    occ_eq = sum(int(re.search(r'(\d+)', n).group(1)) for n in par['occurrence_notes'])
    n_cuts = par['golden']['theorem1_cuts'] + par['aux']['theorem4_cuts']
    slots = (secs['header_compiler']['checks'] - 6 - par['aux']['theorem4_stores']) // 5
    v = {
        'BUILT': time.strftime('%d/%m/%Y %H:%M'),
        'TESTS': f"{sum(1 for t in rep['tests'] if t['pass'])}/{len(rep['tests'])}",
        'CHECKS': vn(rep['checks']), 'TEST_SECONDS': vn(rep['seconds'], 1),
        'N_THEOREMS': vn(aud['theorems']), 'N_DEFS': vn(aud['definitions']),
        'N_AXFREE': vn(aud['axiom_free']), 'LINES_THM': vn(src['theorem_module_lines']), 'LINES_EXE': vn(src['checker_lines']),
        'N_MODULES': len(order), 'BUILD_SECONDS': vn(bld['seconds'], 1), 'BUILD_JOBS': bld['jobs'],
        'BUILD_KIND': 'từ đầu (sau `lake clean`)' if bld['clean'] else 'tăng dần',
        'EXE_BYTES': vn(bld['exe_bytes']), 'EXE_MB': vn(bld['exe_bytes'] / 2 ** 20, 1),
        'PARITY_CHECKS': vn(par['total_checks']), 'PARITY_MISMATCH': par['total_mismatches'], 'PARITY_SECONDS': vn(par['seconds'], 2),
        'GOLDEN_CHECKS': vn(sum(secs[n]['checks'] for n in GOLDEN7)), 'AUX_CHECKS': vn(sum(secs[n]['checks'] for n in AUX5)),
        'G_COMB': vn(par['golden']['combined_sequences']), 'G_MASKS': vn(par['golden']['lifted_masks']),
        'G_CUTS': par['golden']['theorem1_cuts'], 'G_CASES': par['golden']['theorem7_cases'], 'G_ROWS': par['golden']['theorem7_rows'],
        'G_CERTS': par['golden']['certificates'], 'G_FORGED': par['golden']['forged'],
        'A_T4_STORES': par['aux']['theorem4_stores'], 'A_T4_CUTS': par['aux']['theorem4_cuts'], 'A_T4_BF': par['aux']['theorem4_bag_free'],
        'A_T4_NE': par['aux']['theorem4_E_ne_V'], 'A_RL': vn(par['aux']['rule_l_records']), 'A_RL_ONLY': par['aux']['rule_l_only'],
        'A_PX': par['aux']['closure_px'], 'A_ANC': par['aux']['closure_ancestors'], 'A_TIER': par['aux']['tier_traces'],
        'N_CUTS_ALL': n_cuts, 'OCC_EQ': occ_eq, 'HDR_SLOTS': slots,
        'SEALED': vn(j['seal']['sealed_files']), 'READONLY': vn(j['seal']['readonly_files']),
        'PA_PROC': ', '.join(a_bad['procedure_returns']), 'PA_REF': ', '.join(a_bad['W_all_reference']),
        'PA_MISSING': ', '.join(a_bad['certificate_is_missing']), 'PA_GOOD': ', '.join(a_good['procedure_returns']),
        'PB_V': '{' + ', '.join(b_deg['V']) + '}', 'PB_E': '{' + ', '.join(b_deg['E']) + '}',
        'GOLDEN_SHA': par['golden_sha256'][:16], 'LEAN_VERSION': par['lean'],
        'N_CATALOG': len(j['catalog']), 'N_CATALOG_THM': sum(len(e['theorems']) for e in j['catalog']),
        'DECIDE_USES': tests['T10']['info']['kernel_decide_uses'],
        'N_TESTS': len(rep['tests']), 'N_GROUPS': len(groups), 'N_GROUPS_COMPLETE': n_groups_complete,
        'FW_CERTS': vn(fc['certificates']), 'FW_LINES': vn(fc['verdict_lines']), 'FW_BUNDLES': vn(fc['bundles']),
        'FW_HONEST': vn(fc['honest_certificates']), 'FW_MUTANTS': vn(fc['mutants_of_golden_fixed_sets']),
        'FW_REJECTED': vn(fc['mutants_rejected']), 'FW_VALID': fc['mutants_still_valid'],
        'FW_EXPLOIT': sum(f['certificates'] for f in fw['groups']['fa_exploit'].values()),
        'FW_PAIR': sum(f['certificates'] for f in fw['groups']['pair'].values()),
        'FW_DIS21': fw['disagreements_v21_count'], 'FW_DIS20': fw['disagreements_v20_count'],
        'FW_CHANGED': fw['lines_changed_by_v21']['count'], 'FW_SECONDS': vn(fw['seconds']['total']),
        'EX_V20_LIST': ', '.join(ex_all['walk_v20_returns']), 'EX_V21_LIST': ', '.join(ex_all['walk_v21_returns']),
        'EX_PAGE_LIST': ', '.join(ex_all['W_as_v20_reads_the_page']), 'EX_N_V20': len(fc['implementations_v20']),
        'V21_JAVA_ADD': man['StandaloneVerifier.java']['lines_added'], 'V21_JAVA_DEL': man['StandaloneVerifier.java']['lines_removed'],
        'V21_RUST_ADD': man['verifier.rs']['lines_added'], 'V21_RUST_DEL': man['verifier.rs']['lines_removed'],
        'V21_PY_ADD': man['u3_ref_v21.py']['lines_added'], 'V21_PY_DEL': man['u3_ref_v21.py']['lines_removed'],
        'PAIR_STORES': fw['pair']['stores'], 'PAIR_CUTS': ps['cuts'], 'PAIR_WITH': ps['cuts with an unread two-key atom'],
        'PAIR_BF': ps['bag-free cuts with an unread two-key atom'],
        'PAIR_BF_EQ': ps['bag-free cuts with an unread two-key atom and E = V'], 'KRO': ps['key-read-once cuts'],
        'KRO_NOT_BF': ps['key-read-once cuts that are not bag-free'], 'KRO_INEXACT': ps['key-read-once, not bag-free, E != V'],
        'PAIR_LEAN_CHECKS': vn(fw['pair']['lean']['checks']),
        'JAVA_VERSION': 'JVM ' + re.search(r'"([^"]+)"', fw['provenance']['java']).group(1), 'RUSTC_VERSION': fw['provenance']['rustc'].split(' (')[0],
    }
    assert v['N_GROUPS'] == 26 and n_groups_complete == 26, 'the catalogue must have 26 complete groups'
    # ---------------------------------------------------------------- U5c
    u5c = j['u5c']
    uc, ur = u5c['check'], u5c['repro']
    cv = uc['vectors']
    pc = load(RES / 'u5c_probe_findings.json')
    sv = pc['B_split_view_without_binding']
    n_main = sum(1 for g in groups if g not in NOT_MAIN)
    n_main_ok = sum(1 for g, x in groups.items() if g not in NOT_MAIN and x['complete'])
    assert n_main == 24 and n_main_ok == 24, 'the paper has 24 main results, all complete'
    u5c_mods = ('Padding', 'Complexity', 'EpochCrypto')
    v.update({'N_MAIN': n_main, 'N_MAIN_COMPLETE': n_main_ok,
              'U5C_THM': sum(thm_by_mod.get('CertHier.' + m, 0) for m in u5c_mods),
              'U5C_LINES': vn(sum(lines[m + '.lean'] for m in u5c_mods)),
              'CX_THM': thm_by_mod.get('CertHier.Complexity', 0), 'PD_THM': thm_by_mod.get('CertHier.Padding', 0),
              'EC_THM': thm_by_mod.get('CertHier.EpochCrypto', 0), 'CX_LINES': vn(lines['Complexity.lean']),
              'PD_LINES': vn(lines['Padding.lean']), 'EC_LINES': vn(lines['EpochCrypto.lean']),
              'OLD_THM': aud['theorems'] - sum(thm_by_mod.get('CertHier.' + m, 0) for m in u5c_mods),
              'U5C_CHECKS': vn(uc['total_checks']), 'U5C_MISMATCH': uc['total_mismatches'], 'U5C_SECONDS': vn(uc['seconds'], 2),
              'V_CNF': cv['cnf'], 'V_CNF_EMPTY': cv['cnf_empty_clause'], 'V_VC': cv['vc'], 'V_QSAT': cv['qsat'],
              'V_QSAT_TRUE': cv['qsat_true'], 'V_DP_STORES': cv['dp_stores'], 'V_DP_CASES': cv['dp_cases'],
              'V_MERKLE': cv['merkle_trees'], 'V_MERKLE_INC': vn(cv['merkle_inclusion']), 'V_MERKLE_CONS': vn(cv['merkle_consistency']),
              'V_MERKLE_MUT': vn(cv['merkle_mutants']), 'V_MERKLE_MUT_REJ': vn(cv['merkle_mutants_rejected']),
              'V_PAD': cv['padding_rows'], 'V_TRIE': cv['trie_streams'], 'V_TRIE_EPOCHS': cv['trie_epochs'],
              'MERKLE_CHECKS': vn(uc['sections']['merkle_rfc9162']['checks']),
              'DP_CHECKS': vn(uc['sections']['theorem3c_dp']['checks']),
              'SV_EPOCH': sv['epoch'], 'SV_LEAF_A': sv['leaf_index_A'], 'SV_LEAF_B': sv['leaf_index_B'], 'SV_LOG': sv['log_size'],
              'SV_WIT': sv['witnesses'], 'SV_THR': sv['threshold'], 'SV_NCONF': len(sv['verdicts']),
              'SV_ROOT_A': sv['root_A'][:16], 'SV_ROOT_B': sv['root_B'][:16]})
    rows = ['| Mục | Nguồn | Nội dung được kiểm | Phép kiểm | Sai khác |', '|---|---|---|---:|---:|']
    for n, x in uc['sections'].items():
        rows.append(f"| `{n}` | {U5C_VI[n][0]} | {U5C_VI[n][1]} | {vn(x['checks'])} | {x['mismatches']} |")
    rows.append(f"| **Tổng** | | | **{vn(uc['total_checks'])}** | **{uc['total_mismatches']}** |")
    v['TABLE_U5C_VI'] = '\n'.join(rows)
    rows = ['| Cấu hình bộ kiểm | Bundle manifest A (leaf ' + str(sv['leaf_index_A']) + ') | Bundle manifest B (leaf '
            + str(sv['leaf_index_B']) + ') |', '|---|---|---|']
    for k, vv in sv['verdicts'].items():
        rows.append(f"| {CONF_VI.get(k, k)} | {'**chấp nhận** (0)' if vv[0] == 0 else 'bác, mã ' + str(vv[0])} | "
                    f"{'**chấp nhận** (0)' if vv[1] == 0 else 'bác, mã ' + str(vv[1])} |")
    ba = sv['binding_rule_accepts']
    rows.append(f"| Quy tắc gắn vị trí (chỉ số lá = epoch − epoch₀) | {'chấp nhận' if ba['A'] else 'bác'} | {'chấp nhận' if ba['B'] else 'bác'} |")
    v['TABLE_SPLIT_VI'] = '\n'.join(rows)
    rows = ['| Công thức | Thoả được | E(C), dạng điều kiện | E(C), dạng cây | Dạng cây đúng? |', '|---|---|---|---|---|']
    sub = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')

    def cnf_vi(cls):                 # [[1, 2], [-1], []] -> (x₁ ∨ x₂) ∧ ¬x₁ ∧ □
        def lit(x):
            return ('¬' if x < 0 else '') + 'x' + str(abs(x)).translate(sub)
        return ' ∧ '.join('□' if not c else ('(' + ' ∨ '.join(map(lit, c)) + ')' if len(c) > 1 else lit(c[0]))
                          for c in cls)

    for r in pc['A_tree_form_needs_nonempty_clauses']:
        rows.append(f"| {cnf_vi(r['clauses'])}{'' if any(not c for c in r['clauses']) else ' (đối chứng)'} | {vn(r['satisfiable'])} | {{{', '.join(r['condition']['E'])}}} | {{{', '.join(r['tree']['E'])}}} | "
                    f"{'có' if r['tree']['reduction_correct'] else '**không**'} |")
    v['TABLE_EMPTY_VI'] = '\n'.join(rows)
    rows = ['| Kết quả của bài | Mục danh mục | Định lý liệt kê | Định lý chính | Phạm vi |', '|---|---:|---:|---|---|']
    for g, x in groups.items():
        rows.append(f"| {GROUP_VI[g]} | {x['entries']} | {x['theorems']} | `{x['first']}` | {'đầy đủ' if x['complete'] else 'MỘT PHẦN'} |")
    rows.append(f"| **{len(groups)} nhóm** | **{len(j['catalog'])}** | **{sum(x['theorems'] for x in groups.values())}** | | "
                f"**{n_groups_complete}/{len(groups)} đầy đủ** |")
    v['TABLE_GROUPS_VI'] = '\n'.join(rows)

    def exploit_table(names, head, verdicts):
        rows = [head, '|---|---|---|---|']
        for ver, key in (('v2.0', 'implementations_v20'), ('v2.1', 'implementations_v21')):
            for n in fc[key]:
                rows.append(f"| {ver} | {names[n]} | {verdicts(ex_v20[n])} | {verdicts(ex_v21[n])} |")
        return '\n'.join(rows)

    def verdict_vi(line):
        return f'**chấp nhận** (`{line}`)' if line.startswith('0 ') else f'bác, mã {line}'

    def verdict_en(line):
        return f'**accepted** (`{line}`)' if line.startswith('0 ') else f'rejected, code {line}'

    v['TABLE_EXPLOIT'] = exploit_table(
        IMPL_VI, f"| Phiên bản | Bộ kiểm | Chứng chỉ mang `{v['EX_V20_LIST']}` | Chứng chỉ mang `{v['EX_V21_LIST']}` |", verdict_vi)
    rows = ['| Nhóm | Chứng chỉ | Chấp nhận | Bác | Mã lý do gặp (bốn bên in như nhau) |', '|---|---:|---:|---:|---|']
    for g, fams in fw['groups'].items():
        codes = {}
        for f in fams.values():
            for c, n in f['reason_codes'].items():
                codes[c] = codes.get(c, 0) + n
        rows.append(f"| {GROUPS_VI[g]} | {vn(sum(f['certificates'] for f in fams.values()))} | {vn(sum(f['accepted'] for f in fams.values()))} | "
                    f"{vn(sum(f['rejected'] for f in fams.values()))} | "
                    + (', '.join(f'{c} ×{n}' for c, n in sorted(codes.items(), key=lambda kv: int(kv[0]))) or '—') + ' |')
    rows.append(f"| **Tổng** | **{vn(fc['certificates'])}** | | | **{fw['disagreements_v21_count']} bất đồng giữa bốn ngôn ngữ** |")
    v['TABLE_FOURWAY'] = '\n'.join(rows)
    # tables (Vietnamese)
    rows = ['| Module | Nội dung | Dòng | Định lý |', '|---|---|---:|---:|']
    for m in order:
        rows.append(f"| `CertHier.{m}` | {MODULE_VI[m]} | {vn(lines[m + '.lean'])} | {thm_by_mod.get('CertHier.' + m, 0)} |")
    rows.append(f"| **Tổng** | | **{vn(src['theorem_module_lines'])}** | **{aud['theorems']}** |")
    v['TABLE_MODULES'] = '\n'.join(rows)
    rows = ['| Mục | Nguồn | Nội dung được kiểm | Phép kiểm | Sai khác |', '|---|---|---|---:|---:|']
    for n in GOLDEN7 + AUX5:
        rows.append(f"| `{n}` | {SECTION_SRC[n]} | {SECTION_VI[n]} | {vn(secs[n]['checks'])} | {secs[n]['mismatches']} |")
    rows.append(f"| **Tổng** | | | **{vn(par['total_checks'])}** | **{par['total_mismatches']}** |")
    v['TABLE_PARITY'] = '\n'.join(rows)
    rows = ['| Tập tiên đề (theo `#print axioms`) | Số định lý |', '|---|---:|']
    for k, n in sorted(aud['axiom_sets'].items(), key=lambda kv: -kv[1]):
        rows.append(f"| `{k if k != '{}' else '∅ (không tiên đề nào)'}` | {n} |")
    v['TABLE_AXIOMS'] = '\n'.join(rows)
    rows = ['| Mã | Nội dung | Kết quả | Phép kiểm | Giây |', '|---|---|---|---:|---:|']
    for t in rep['tests']:
        rows.append(f"| {t['code']} | {t['name']} | {'PASS' if t['pass'] else 'FAIL'} | {vn(t['checks'])} | {vn(t['seconds'], 1)} |")
    v['TABLE_TESTS'] = '\n'.join(rows)
    rows = ['| Kết quả của bài | Định lý Lean chính | Tệp : dòng | Tiên đề | Phạm vi |', '|---|---|---|---|---|']
    for e in j['catalog']:
        t0 = e['theorems'][0]
        scope = 'đầy đủ' if e['scope'].startswith('complete') else 'MỘT PHẦN' if e['scope'].startswith('PARTIAL') else e['scope']
        rows.append(f"| {e['paper']} | `{t0['theorem']}` (+{len(e['theorems']) - 1}) | `{t0['file'].split('/')[-1]}:{t0['line']}` | "
                    f"{axs(t0['axioms'])} | {scope} |")
    v['TABLE_CATALOG_VI'] = '\n'.join(rows)
    OUT_VI.write_text(fill(TMPL_VI.read_text(encoding='utf-8'), v), encoding='utf-8', newline='\n')
    # the English catalogue
    ve = {'BUILT': time.strftime('%Y-%m-%d %H:%M'), 'N_THEOREMS': aud['theorems'], 'N_DEFS': aud['definitions'],
          'LINES_THM': en(src['theorem_module_lines']), 'PARITY_CHECKS': en(par['total_checks']),
          'PARITY_MISMATCH': par['total_mismatches'], 'LEAN_VERSION': par['lean'], 'N_AXFREE': aud['axiom_free'],
          'GOLDEN_SHA': par['golden_sha256'], 'BUILD_SECONDS': bld['seconds'], 'TESTS': v['TESTS'], 'CHECKS': en(rep['checks']),
          'N_MODULES': len(order), 'A_RL_ONLY': par['aux']['rule_l_only'], 'A_RL': en(par['aux']['rule_l_records']),
          'N_CUTS_ALL': n_cuts, 'OCC_EQ': occ_eq, 'HDR_SLOTS': slots,
          'PA_MISSING': v['PA_MISSING'], 'PB_V': v['PB_V'], 'PB_E': v['PB_E'], 'N_CATALOG_THM': v['N_CATALOG_THM'],
          'N_GROUPS': v['N_GROUPS'], 'N_GROUPS_COMPLETE': n_groups_complete, 'N_CATALOG': v['N_CATALOG'],
          'FW_CERTS': en(fc['certificates']), 'FW_DIS21': v['FW_DIS21'], 'FW_DIS20': v['FW_DIS20'], 'FW_CHANGED': v['FW_CHANGED'],
          'EX_V20_LIST': v['EX_V20_LIST'], 'EX_V21_LIST': v['EX_V21_LIST'], 'KRO_NOT_BF': v['KRO_NOT_BF'],
          'KRO_INEXACT': v['KRO_INEXACT'], 'PAIR_CUTS': v['PAIR_CUTS'], 'JAVA_VERSION': v['JAVA_VERSION'],
          'RUSTC_VERSION': v['RUSTC_VERSION'], 'V21_JAVA_ADD': v['V21_JAVA_ADD'], 'V21_JAVA_DEL': v['V21_JAVA_DEL'],
          'V21_RUST_ADD': v['V21_RUST_ADD'], 'V21_RUST_DEL': v['V21_RUST_DEL'],
          'N_MAIN': n_main, 'N_MAIN_COMPLETE': n_main_ok, 'U5C_THM': v['U5C_THM'], 'OLD_THM': v['OLD_THM'],
          'U5C_CHECKS': en(uc['total_checks']), 'U5C_MISMATCH': uc['total_mismatches'], 'SV_NCONF': v['SV_NCONF'],
          'SV_EPOCH': v['SV_EPOCH'], 'SV_LEAF_A': v['SV_LEAF_A'], 'SV_LEAF_B': v['SV_LEAF_B'], 'SV_WIT': v['SV_WIT'],
          'SV_THR': v['SV_THR'], 'V_CNF_EMPTY': v['V_CNF_EMPTY'], 'MERKLE_CHECKS': en(uc['sections']['merkle_rfc9162']['checks']),
          'V_DP_CASES': v['V_DP_CASES']}
    rows = ['| Section | Content | Checks | Mismatches |', '|---|---|---:|---:|']
    for n, x in uc['sections'].items():
        rows.append(f"| `{n}` | {U5C_EN[n]} | {en(x['checks'])} | {x['mismatches']} |")
    rows.append(f"| **Total** | | **{en(uc['total_checks'])}** | **{uc['total_mismatches']}** |")
    ve['TABLE_U5C'] = '\n'.join(rows)
    rows = ['| Result of the paper | Entries | Theorems listed | Scope |', '|---|---:|---:|---|']
    for g, x in groups.items():
        rows.append(f"| {g} | {x['entries']} | {x['theorems']} | {'complete' if x['complete'] else 'PARTIAL'} |")
    rows.append(f"| **{len(groups)} results** | **{len(j['catalog'])}** | **{sum(x['theorems'] for x in groups.values())}** | "
                f"**{n_groups_complete}/{len(groups)} complete** |")
    ve['TABLE_GROUPS'] = '\n'.join(rows)
    ve['TABLE_EXPLOIT'] = exploit_table(
        IMPL_EN, f"| Version | Verifier | Certificate with `{v['EX_V20_LIST']}` | Certificate with `{v['EX_V21_LIST']}` |", verdict_en)
    rows = ['| Group | Certificates | Accepted | Rejected | Reason codes met (the same in the four implementations) |', '|---|---:|---:|---:|---|']
    for g, fams in fw['groups'].items():
        codes = {}
        for f in fams.values():
            for c, n in f['reason_codes'].items():
                codes[c] = codes.get(c, 0) + n
        rows.append(f"| {GROUPS_EN[g]} | {en(sum(f['certificates'] for f in fams.values()))} | {en(sum(f['accepted'] for f in fams.values()))} | "
                    f"{en(sum(f['rejected'] for f in fams.values()))} | "
                    + (', '.join(f'{c} ×{n}' for c, n in sorted(codes.items(), key=lambda kv: int(kv[0]))) or '—') + ' |')
    rows.append(f"| **Total** | **{en(fc['certificates'])}** | | | |")
    ve['TABLE_FOURWAY'] = '\n'.join(rows)
    blocks = []
    for e in j['catalog']:
        blk = [f"### {e['id']} — {e['paper']}", '', f"*Result of the paper.* {e['group']}.", '', e['statement'], '',
               f"*Scope.* {e['scope']}.", '',
               '| Lean theorem | File : line | Axioms (`#print axioms`) |', '|---|---|---|']
        for t in e['theorems']:
            blk.append(f"| `CertHier.{t['theorem']}` | `{t['file']}:{t['line']}` | {axs(t['axioms'])} |")
        blocks.append('\n'.join(blk))
    ve['CATALOG'] = '\n\n'.join(blocks)
    ve['NOT_MECHANISED'] = '\n'.join(f'{i}. {x}' for i, x in enumerate(j['not_mechanised'], 1))
    rows = ['| Section | Checks | Mismatches |', '|---|---:|---:|']
    for n in GOLDEN7 + AUX5:
        rows.append(f"| `{n}` | {en(secs[n]['checks'])} | {secs[n]['mismatches']} |")
    rows.append(f"| **Total** | **{en(par['total_checks'])}** | **{par['total_mismatches']}** |")
    ve['TABLE_PARITY'] = '\n'.join(rows)
    rows = ['| Axiom set | Theorems |', '|---|---:|']
    for k, n in sorted(aud['axiom_sets'].items(), key=lambda kv: -kv[1]):
        rows.append(f"| `{k if k != '{}' else '∅'}` | {n} |")
    ve['TABLE_AXIOMS'] = '\n'.join(rows)
    rows = ['| Module | Lines | Theorems |', '|---|---:|---:|']
    for m in order:
        rows.append(f"| `CertHier.{m}` | {en(lines[m + '.lean'])} | {thm_by_mod.get('CertHier.' + m, 0)} |")
    ve['TABLE_MODULES'] = '\n'.join(rows)
    OUT_EN.write_text(fill(TMPL_EN.read_text(encoding='utf-8'), ve), encoding='utf-8', newline='\n')
    print('written:', OUT_VI.name, OUT_VI.stat().st_size, 'bytes;', OUT_EN.name, OUT_EN.stat().st_size, 'bytes')


if __name__ == '__main__':
    main()
