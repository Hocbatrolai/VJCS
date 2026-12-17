import sys; sys.dont_write_bytecode = True
r"""U3 report builder: templates/U3_SUMMARY_REPORT_VI.tmpl.md -> U3_SUMMARY_REPORT_VI.md

Every number of the report comes from a JSON file in results/ (or from the output of the test
run): a field {{expression}} or {{expression|format}} is evaluated on those files; tables are
produced by the functions below from the same files.  The builder refuses to write unless the
last full run of test_u3_all.py passed (pass `draft` to render anyway, marked as a draft).

Run:  python -I -B -X utf8 build_report.py [draft]
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE / 'results'
TMPL = HERE / 'templates' / 'U3_SUMMARY_REPORT_VI.tmpl.md'
OUT = HERE / 'U3_SUMMARY_REPORT_VI.md'
DRAFT = 'draft' in sys.argv[1:]


def load(name, default=None):
    p = RES / name
    if not p.exists():
        if DRAFT:
            return default if default is not None else {}
        raise SystemExit('missing result file ' + name)
    return json.loads(p.read_text(encoding='utf-8'))


V = load('u3_verifiers_and_transparency.json')
CE = load('u3_e1_cedar_live_cli_parity.json')
NET = load('u3_e4_e5_tls_and_crossover.json')
E6 = load('u3_e6_concurrency_and_mg1.json')
PIR = load('u3_e9_pir_and_leakage_profiles.json')
OBL = load('u3_ob_lookahead_rule_l.json')
SB = load('u3_stores_built.json')
SM = load('u3_azure_bundle_smoke.json')
T = load('u3_test_report.json')
SEAL = (HERE / 'work' / 'seal_check_output.txt').read_text(encoding='utf-8').strip() if (HERE / 'work' / 'seal_check_output.txt').exists() else ''


def vn(x, d=None):
    """Vietnamese number format: 1.234,5"""
    if x is None:
        return '—'
    if isinstance(x, str):
        return x
    if isinstance(x, bool):
        return 'có' if x else 'không'
    if d is None:
        d = 0 if isinstance(x, int) or float(x).is_integer() and abs(x) >= 1000 else (3 if abs(x) < 10 else 2 if abs(x) < 100 else 1)
    s = f'{x:,.{d}f}'
    return s.replace(',', ' ').replace('.', ',').replace(' ', '.')


def pct(a, b, d=1):
    return vn(100.0 * a / b, d) + '%' if b else '—'


def row(*cells):
    return '| ' + ' | '.join(str(c) for c in cells) + ' |'


def table(head, rows):
    return '\n'.join([row(*head), row(*['---'] * len(head))] + [row(*r) for r in rows])


NAMES = {'iam_identity_3_policies': 'iam_identity_3', 'iam_corpus_1729_identities': 'iam_corpus_1729', 'uci_asof_first_150000_events': 'uci_asof_150k',
         'xacml_itrust3_40': 'itrust3-40', 'cedar_photoapp': 'cedar_photoapp'}
LABELS = ['B0-batch@k16', 'S0@k2', 'S1H@k16', 'S2@k16', 'S1H@k16+root_inline', 'S2@k16+root_inline', 'one-shot@k16', 'one-shot@k16+root_inline']


def nm(s):
    return NAMES.get(s, s)


# ------------------------------------------------------------------ tables
def t_cedar_sets():
    rows = []
    for name, s in CE['sets'].items():
        p, sc = s['cli']['plain'], s['cli']['schema']
        rows.append([f'`{name}`', s['shipped_requests'], s['grid_requests'], p['decision_mismatch_vs_oracle'],
                     f"{s['cert_k2']['mismatch_vs_cli_plain']} / {s['cert_k16']['mismatch_vs_cli_plain']}",
                     f"{s['leaf']['pairs']} ({s['leaf']['mismatches']})", sc['refused'], s['refused_only_by_request_validation'],
                     s['shipped_matching_expected_upstream_invocation']])
    t = CE['total']
    rows.append(['**Tổng**', f"**{t['shipped_requests']}**", f"**{t['grid_requests']}**", f"**{t['cli_plain_decision_mismatch_vs_oracle']}**",
                 f"**{t['cert_k2_mismatch_vs_cli_plain']} / {t['cert_k16_mismatch_vs_cli_plain']}**",
                 f"**{vn(CE['leaf_parity']['pairs'])} ({CE['leaf_parity']['mismatches']})**", f"**{vn(t['cli_schema_refused'])}**",
                 f"**{t['refused_only_by_request_validation']}**", f"**{t['shipped_matching_expected_upstream_invocation']}**"])
    return table(['Bộ chính sách', 'Yêu cầu kèm đáp án', 'Yêu cầu lưới', '`cedar.exe` ≠ oracle U2', 'Chứng chỉ ≠ `cedar.exe` (k = 2 / 16)',
                  'Cặp (lá, yêu cầu) so với `cedar evaluate` (sai khác)', 'Bị từ chối khi có `--schema`', 'trong đó chỉ do kiểm tra yêu cầu',
                  'Đáp án gốc khớp (lệnh của thượng nguồn)'], rows)


def t_cedar_probes(n=16):
    rows, seen = [], set()
    for item in CE['extended']['probes']['list']:
        if item.get('kind') != 'divergence' or item['topic'] in seen and len(rows) >= 8:
            continue
        seen.add(item['topic'])
        rows.append([item['topic'], '`' + item['expression'][:74].replace('|', '\\|') + '`', item['engine'][1][:38], item['u2'][1][:38]])
        if len(rows) >= n:
            break
    return table(['Chủ đề', 'Biểu thức', '`cedar` 4.15.0', 'Bộ định giá U2'], rows)


def t_cedar_ext():
    rows = []
    for name, x in CE['extended']['sets'].items():
        rows.append([f'`{name}`', x['requests'], x['compared'], x['decision_mismatch'], x['one_side_refuses_the_request'], x.get('u2_crash', 0),
                     f"{x['cert_k2_mismatch_vs_engine']} / {x['cert_k16_mismatch_vs_engine']}",
                     f"{x['cert_engine_leaves_k2_mismatch_vs_engine']} / {x['cert_engine_leaves_k16_mismatch_vs_engine']}",
                     f"{x['engine_requests_with_a_forbid_skipped_by_error']} ({x['engine_allow_while_a_forbid_was_skipped']})"])
    t = CE['extended']['total']
    rows.append(['**Tổng**', f"**{t['requests']}**", f"**{t['compared']}**", f"**{t['decision_mismatch']}**", f"**{t['one_side_refuses_the_request']}**",
                 f"**{t['u2_crash']}**", f"**{t['cert_k2_mismatch_vs_engine']} / {t['cert_k16_mismatch_vs_engine']}**",
                 f"**{t['cert_engine_leaves_k2_mismatch_vs_engine']} / {t['cert_engine_leaves_k16_mismatch_vs_engine']}**",
                 f"**{t['engine_requests_with_a_forbid_skipped_by_error']} ({t['engine_allow_while_a_forbid_was_skipped']})**"])
    return table(['Bộ mở rộng (tự viết)', 'Yêu cầu', 'So được', 'Quyết định U2 ≠ `cedar`', 'Một bên từ chối yêu cầu', 'U2 văng lỗi',
                  'Chứng chỉ (lá U2) ≠ `cedar`, k = 2 / 16', 'Chứng chỉ (lá do `cedar evaluate`) ≠ `cedar`, k = 2 / 16',
                  'Yêu cầu có `forbid` bị bỏ qua (vẫn Allow)'], rows)


def t_cedar_schema():
    t = CE['total']
    keys = [('entities_do_not_conform_to_schema', 'tệp thực thể đi kèm không hợp lược đồ đi kèm'), ('resource_type_not_valid_for_action', 'kiểu resource không hợp với action'),
            ('action_not_in_schema', 'action không có trong lược đồ'), ('context_has_undeclared_attribute', 'context có thuộc tính không khai báo'),
            ('context_lacks_required_attribute', 'context thiếu thuộc tính bắt buộc'), ('principal_type_not_valid_for_action', 'kiểu principal không hợp với action')]
    rows = [[title, t.get('cli_schema_refused:' + k, 0), t.get('cli_schema_noval_refused:' + k, 0)] for k, title in keys]
    rows.append(['**Tổng bị từ chối (mã thoát 1)**', f"**{vn(t['cli_schema_refused'])}**", f"**{vn(t['cli_schema_noval_refused'])}**"])
    rows.append(['Được quyết định', t['cli_schema_decided'], t['cli_schema_noval_decided']])
    rows.append(['trong đó khác oracle U2', t['cli_schema_decision_mismatch_vs_oracle'], t['cli_schema_noval_decision_mismatch_vs_oracle']])
    return table(['Lý do `cedar authorize --schema` không ra quyết định', 'Kiểm tra yêu cầu bật (mặc định)', '`--request-validation false`'], rows)


def t_ed():
    rows = []
    for fam, r in V['ed25519']['families'].items():
        rows.append([f'`{fam}`', r['vectors'], r['accepted'], r['java_differs'], r['rust_differs'], r['jdk_alone_differs']])
    e = V['ed25519']
    rows.append(['**Tổng**', f"**{vn(e['vectors'])}**", '', f"**{e['java_differs']}**", f"**{e['rust_differs']}**", f"**{e['jdk_alone_differs']}**"])
    return table(['Họ vector', 'Số vector', 'Được nhận theo quy tắc', 'Java khác Python', 'Rust khác Python', '`java.security` trần khác quy tắc'], rows)


def t_rfc9162():
    rows = []
    for fam, r in V['rfc9162']['families'].items():
        rows.append([f'`{fam}`', vn(r['cases']), r['expected_code'], vn(r['python_as_expected']), vn(r['java_equals_python']), vn(r['rust_equals_python'])])
    return table(['Họ ca', 'Số ca', 'Mã mong đợi', 'Python đúng mong đợi', 'Java = Python', 'Rust = Python'], rows)


def t_honest():
    g = V['honest']['groups']
    want = [('golden_certificates', '18 chứng chỉ của `u1_golden_vectors.json`'), ('fixed_cases', '118 ca cố định × ba ngữ nghĩa nhân chứng'),
            ('u1_sets', '19 tập XACML / FACPL của U1, k = 2 và 16'), ('u1_sets:ri', 'như trên, manifest `root_inline`'),
            ('u1_sets:km', 'như trên, bảng khoá Merkle'), ('u1_rule_l', 'chứng chỉ dựng với luật L, manifest bật cờ'),
            ('u1_rule_l_unflagged', 'cùng chứng chỉ, manifest không bật cờ'), ('u2_packaged', '8 kho đóng gói của U2 (2.033 chứng chỉ)'),
            ('u2_packaged:ri', 'như trên, `root_inline`'), ('u2_packaged:km', 'như trên, bảng khoá Merkle')]
    rows = []
    for key, title in want:
        if key in g:
            r = g[key]
            rows.append([title, vn(r['certificates']), vn(r['python_as_expected']), vn(r['java_equals_python']), vn(r['rust_equals_python'])])
    return table(['Nhóm', 'Chứng chỉ', 'Python cho đúng kết quả mong đợi', 'Java = Python', 'Rust = Python'], rows)


FAMILY_VI = {'byte: bitflip': 'lật một bit bất kỳ của chứng chỉ', 'byte: byteset': 'đổi một byte', 'byte: truncate': 'cắt cụt',
             'byte: insert': 'chèn 1–4 byte', 'byte: overwrite_ff': 'ghi đè 0xFF (tràn độ dài)', 'cert: drop_page': 'rút một trang đã mở',
             'cert: dup_page': 'lặp một trang', 'cert: reorder_pages': 'đảo thứ tự trang', 'cert: foreign_page': 'thêm trang không nối với gốc',
             'cert: page_header': 'sửa `m` / `lm` / `hasOb` / ràng buộc / thuật toán trong một trang', 'cert: decision': 'đổi quyết định',
             'cert: ob_mode': 'đổi ngữ nghĩa nhân chứng', 'cert: ob_strip': 'xoá hết nghĩa vụ (A5)', 'cert: ob_drop': 'bỏ một nghĩa vụ (A5)',
             'cert: ob_add': 'thêm nghĩa vụ giả (A5)', 'cert: ob_alter': 'sửa nội dung một nghĩa vụ (A5)', 'cert: support_drop': 'bỏ một khoá đã đọc',
             'cert: support_add': 'thêm một khoá', 'cert: bag_forged': 'gửi túi khoá dẫn xuất giả', 'cert: bag_honest': 'gửi túi đúng (phải được nhận)',
             'cert: km_entry': 'bảng khoá Merkle: tráo mục khoá', 'cert: km_proof': 'bảng khoá Merkle: sửa bằng chứng',
             'cert: km_missing': 'bảng khoá Merkle: thiếu mục khoá'}


def t_mutants():
    fam = V['mutants']['families']
    groups = [('Byte của chứng chỉ', [k for k in fam if k.startswith('byte: ')]), ('Cấu trúc chứng chỉ', [k for k in fam if k.startswith('cert: ')]),
              ('Gói epoch: byte', [k for k in fam if k.startswith('bundle: bundle_')]),
              ('Gói epoch: manifest ký bằng khoá khác / giữ chữ ký cũ', [k for k in fam if k.startswith(('bundle: resign_', 'bundle: swap_manifest_'))]),
              ('Gói epoch: minh bạch (A4)', [k for k in fam if k.startswith('bundle: ') and not k.startswith(('bundle: bundle_', 'bundle: resign_', 'bundle: swap_manifest_'))]),
              ('Bản giả ghi trong golden vectors', [k for k in fam if k.startswith('golden: ')]),
              ('Yêu cầu thô bị xáo (chỉ so ba bộ kiểm)', [k for k in fam if k.startswith('request: ')])]
    rows = []
    for title, keys in groups:
        if not keys:
            continue
        n = sum(fam[k]['mutants'] for k in keys)
        rej = sum(fam[k].get('rejected', 0) for k in keys)
        same = sum(fam[k].get('accepted_same_outcome', 0) for k in keys)
        other = sum(fam[k].get('accepted_other_outcome', 0) for k in keys)
        dj = sum(fam[k].get('java_differs', 0) for k in keys)
        dr = sum(fam[k].get('rust_differs', 0) for k in keys)
        rows.append([f'**{title}**', f'**{vn(n)}**', f'**{vn(rej)}**', f'**{vn(same)}**', f'**{other}**', f'**{dj} / {dr}**'])
        if title in ('Cấu trúc chứng chỉ', 'Gói epoch: minh bạch (A4)'):
            for k in keys:
                r = fam[k]
                rows.append(['&nbsp;&nbsp;' + FAMILY_VI.get(k, '`' + k.split(': ', 1)[1] + '`'), vn(r['mutants']), vn(r.get('rejected', 0)),
                             vn(r.get('accepted_same_outcome', 0)), r.get('accepted_other_outcome', 0), f"{r.get('java_differs', 0)} / {r.get('rust_differs', 0)}"])
    t = V['mutants']['total']
    rows.append(['**Tổng**', f"**{vn(t['mutants'])}**", f"**{vn(t['rejected'])}**", f"**{vn(t['accepted_same_outcome'])}**",
                 f"**{t['accepted_other_outcome']}**", f"**{t['java_differs']} / {t['rust_differs']}**"])
    return table(['Họ đột biến', 'Số ca', 'Bị bác', 'Được nhận, kết quả y như bản trung thực', 'Được nhận, kết quả khác', 'Java / Rust khác Python'], rows)


def t_timing():
    rows = []
    for name, r in V['timing'].items():
        j, s = r['java'], r['rust']
        rows.append([f'`{name}`', vn(r['mean_certificate_bytes'], 0),
                     f"{vn(j['cached_epoch_us']['p50'], 1)} · {vn(j['cached_epoch_us']['p95'], 1)} · {vn(j['cached_epoch_us']['p99'], 1)}",
                     f"{vn(s['cached_epoch_us']['p50'], 1)} · {vn(s['cached_epoch_us']['p95'], 1)} · {vn(s['cached_epoch_us']['p99'], 1)}",
                     f"{vn(j['full_signature_only_us']['p50'], 0)} / {vn(s['full_signature_only_us']['p50'], 0)}",
                     f"{vn(j['full_with_transparency_us']['p50'], 0)} / {vn(s['full_with_transparency_us']['p50'], 0)}"])
    return table(['Kho', 'Byte chứng chỉ (TB)', 'Java, epoch đã cache: p50 · p95 · p99 (µs)', 'Rust, epoch đã cache: p50 · p95 · p99 (µs)',
                  'Kiểm cả chữ ký manifest mỗi yêu cầu, p50: Java / Rust (µs)', 'Kiểm cả chữ ký + checkpoint + 3 witness + inclusion, p50: Java / Rust (µs)'], rows)


def t_sizes():
    ws = V['wire_sizes']
    rows = []
    for name in ('kmarket-hier@k16/first', 'gpms@k16/first', 'continue-a@k16', 'itrust3-10@k16', 'iam_identity_3_policies', 'iam_bundle',
                 'iam_corpus_1729_identities', 'cedar_photoapp', 'uci_asof_first_150000_events', 'xacml_itrust3_40'):
        if name not in ws:
            continue
        a, ri, km = ws[name], ws.get(name + ' [ri]', {}), ws.get(name + ' [km]', {})
        st = a.get('store', {})
        rows.append([f'`{name}`', vn(st.get('n_pages')), f"{vn(st.get('json_bytes'))} → {vn(st.get('bytes'))}", f"{vn(st.get('json_b_max'))} → {vn(st.get('b_max'))}",
                     f"{vn(a.get('mean_certificate_bytes_u1_json_accounting'), 0)} → {vn(a['mean_certificate_bytes_v2'], 0)}",
                     f"{vn(a['mean_pages'], 3)} → {vn(ri.get('mean_pages'), 3)}", f"{vn(a['mean_certificate_bytes_v2'], 0)} → {vn(ri.get('mean_certificate_bytes_v2'), 0)}",
                     f"{vn(a['manifest_bytes'])} → {vn(ri.get('manifest_bytes'))}", f"{vn(a['manifest_bytes'])} → {vn(km.get('manifest_bytes'))}"])
    return table(['Kho', 'Trang', 'Byte chỉ mục: JSON U1/U2 → v2', 'Trang lớn nhất: JSON → v2', 'Byte chứng chỉ: cách tính U1/U2 → v2',
                  'Trang / chứng chỉ: thường → `root_inline`', 'Byte chứng chỉ: thường → `root_inline`', 'Byte manifest: thường → `root_inline`',
                  'Byte manifest: bảng khoá trong manifest → gốc Merkle'], rows)


def t_e4(rtt, tls='keepalive', what='p50_ms'):
    tab = NET['e4']['table']
    rows = []
    for st in tab:
        r = tab[st][str(rtt)][tls]
        if what == 'p50_ms':
            rows.append([f'`{nm(st)}`'] + [f"{vn(r[l]['p50_ms'], 2 if rtt == 0 else 1)} ({vn(float(r[l]['round_trips']), 2)})" for l in LABELS])
        elif what == 'bytes':
            rows.append([f'`{nm(st)}`'] + [f"{vn(r[l]['app_bytes'], 0)} / {vn(r[l]['tls_record_bytes'], 0)}" for l in LABELS])
        else:
            rows.append([f'`{nm(st)}`'] + [f"{vn(r[l]['p50_ms'], 1)} · {vn(r[l]['p99_ms'], 1)}" for l in LABELS])
    return table(['Kho'] + LABELS, rows)


def t_e4_wins():
    cmp_ = NET['e4']['comparison']
    rows = []
    for rtt in NET['meta']['plan_requests_warmup_threads_by_rtt']:
        for tls in ('cold', 'resumed', 'keepalive'):
            c = cmp_[f'rtt{rtt}_{tls}']
            rows.append([rtt, tls] + [f"{c.get(l + ' <= B0-batch', 0)}/{c['sets']}" for l in LABELS[1:]])
    return table(['RTT (ms)', 'TLS'] + [l + ' ≤ B0-batch' for l in LABELS[1:]], rows)


def t_tls():
    hs = NET['e4']['tls_handshake']
    rows = []
    for rtt, d in hs.items():
        rows.append([rtt, vn(NET['rtt_calibration'][rtt]['measured_round_trip_us']['p50'] / 1000, 3)] +
                    [f"{vn(d[m]['one_shot_p50_ms_mean_over_sets'], 2)}" for m in ('cold', 'resumed', 'keepalive')] +
                    [f"{vn(d['cold']['handshake_bytes_received_mean'], 0)} / {vn(d['resumed']['handshake_bytes_received_mean'], 0)}",
                     f"{vn(d['keepalive']['app_bytes_mean'], 0)} / {vn(d['keepalive']['tls_record_bytes_mean'], 0)} / {vn(d['cold']['tls_record_bytes_mean'], 0)}"])
    return table(['RTT danh nghĩa (ms)', 'Một lượt khứ hồi HTTPS đo được (ms)', 'one-shot, TLS lạnh (ms)', 'one-shot, resumed (ms)', 'one-shot, keep-alive (ms)',
                  'Byte bắt tay nhận về: lạnh / resumed', 'Byte mỗi yêu cầu one-shot: HTTP / bản ghi TLS keep-alive / bản ghi TLS lạnh'], rows)


A1_PROFILES = (('plain', 'không đệm'), ('padded', 'đệm'), ('padded+paced', 'đệm + nhịp'),
               ('padded+paced, variable-width headers', 'đệm + nhịp, header thập phân (đối chứng)'))


def t_a1():
    rows = []
    for st, r in NET['a1'].items():
        for prof, title in A1_PROFILES:
            x = r['profiles'][prof]
            rows.append([f'`{nm(st)}`' if prof == 'plain' else '', title, vn(x['mean_tls_bytes_down'], 0), x['distinct_response_sizes'], vn(x['theorem2_bound_bits'], 2),
                         f"{vn(x['I_decision_size_bits_plugin'], 3)} / {vn(r['decision_entropy_bits'], 3)}", vn(x['I_pages_size_bits_plugin'], 3),
                         f"{vn(100 * x['guess_decision_from_size']['accuracy'], 1)}% / {vn(100 * x['guess_decision_from_size']['majority_baseline'], 1)}%",
                         f"{x['distinct_request_sizes']} · {vn(x['I_decision_request_size_bits_plugin'], 3)}",
                         vn(max(0.0, x['I_decision_time_given_size_bits_plugin']), 3),
                         f"{vn(100 * x['guess_decision_from_time']['accuracy'], 1)}%", f"{vn(x['latency_ms']['p50'], 2)} · {vn(x['latency_ms']['max'], 2)}"])
    return table(['Kho', 'Hồ sơ', 'Byte TLS trả về (TB)', 'Số kích thước phản hồi khác nhau m', 'Cận log₂ m (bit)', 'Î(quyết định; kích thước) / H(quyết định) (bit)',
                  'Î(số trang; kích thước) (bit)', 'Đoán quyết định từ kích thước: đúng / mốc đa số', 'Yêu cầu: số kích thước · Î(quyết định; kích thước yêu cầu)',
                  'Î(quyết định; thời gian ∣ kích thước) (bit)', 'Đoán quyết định từ thời gian', 'Độ trễ p50 · lớn nhất (ms)'], rows)


def a1(st, prof, key, sub=None):
    names = {'uci': 'uci_asof_first_150000_events', 'iam': 'iam_corpus_1729_identities', 'itrust': 'xacml_itrust3_40', 'gpms': 'gpms', 'kmarket': 'kmarket-hier'}
    profs = {'plain': 'plain', 'pad': 'padded', 'paced': 'padded+paced', 'vw': 'padded+paced, variable-width headers'}
    x = NET['a1'][names[st]]
    if prof is None:
        return x[key]
    x = x['profiles'][profs[prof]][key]
    return x[sub] if sub else x


def a1_m(prof):
    """Distinct response sizes of one profile over the five stores, in the order of the table."""
    return ', '.join(str(r['profiles'][dict(A1_PROFILES and {'pad': 'padded', 'paced': 'padded+paced', 'vw': 'padded+paced, variable-width headers', 'plain': 'plain'})[prof]]['distinct_response_sizes'])
                     for r in NET['a1'].values())


def a1_max(key, profs=('plain', 'padded', 'padded+paced')):
    return max(r['profiles'][p][key] for r in NET['a1'].values() for p in profs)


def t_caps():
    rows = []
    for st, caps in SB['header_token_cap_ablation'].items():
        for cap in ('8', '16', '64', 'none'):
            x = caps[cap]
            rows.append([f'`{nm(st)}`' if cap == '8' else '', 'không trần' if cap == 'none' else cap, vn(x['index_bytes']), vn(x['b_max']), vn(x['mean_pages'], 3),
                         vn(x['mean_certificate_bytes'], 0), vn(x['mean_padded_bytes'], 0), x['distinct_padded_sizes']])
    return table(['Kho (v2, k = 16)', 'Trần token/header', 'Byte chỉ mục', 'Trang lớn nhất B_max', 'Trang S1 (TB)', 'Byte chứng chỉ (TB)',
                  'Byte sau đệm Định lý 2 (TB)', 'Số kích thước đệm khác nhau'], rows)


def t_engines():
    rows = []
    for name, r in NET['e5_engines'].items():
        b, a = r['balana'], r['authzforce']
        rows.append([f'`{nm(name)}`', vn(r['policy_bytes']), vn(b['first_load_cold_jvm_us'] / 1000, 1), vn(b['load_us']['p50'] / 1000, 1), vn(b['eval_ns']['p50'] / 1000, 1),
                     (f"{vn(a['load_us']['p50'] / 1000, 1)} · {vn(a['eval_ns']['p50'] / 1000, 0)}" if 'load_us' in a else 'từ chối nạp')])
    return table(['Chính sách', 'Byte XML', 'Balana: nạp lần đầu, JVM lạnh (ms)', 'Balana: nạp lại, JVM ấm, p50 (ms)', 'Balana: một lần đánh giá, p50 (µs)',
                  'AuthzForce: nạp lại p50 (ms) · đánh giá p50 (µs)'], rows)


def t_e5():
    rows = []
    for st, r in NET['e5'].items():
        for rtt, x in r['by_rtt'].items():
            rows.append([f'`{nm(st)}`' if rtt == '0' else '', rtt, f"{vn(r['policy_bytes'])} / {vn(r['policy_gzip_bytes'])}" if rtt == '0' else '',
                         f"{vn(x['transfer_raw_ms'], 1)} / {vn(x['transfer_gzip_ms'], 1)}", vn(x.get('balana_load_ms'), 1), vn(x.get('balana_eval_mean_ms'), 3),
                         vn(x['bundle_fetch_and_verify_ms'], 1), f"{vn(x['certificate_one_shot_mean_ms'], 2)} / {vn(x['certificate_s2_root_inline_mean_ms'], 2)}",
                         f"{nstar(x['N_star_gzip_one_shot'])} / {nstar(x['N_star_gzip_s2_root_inline'])}" + (' (cận dưới)' if x['N_star_is_a_lower_bound'] else ''),
                         f"{nstar(x['MODEL_N_star_gzip_one_shot_at_10Mbps'])} / {nstar(x['MODEL_N_star_gzip_one_shot_at_100Mbps'])}"])
    return table(['Kho', 'RTT (ms)', 'Byte chính sách: nguyên bản / gzip', 'Kéo chính sách qua TLS lạnh: nguyên bản / gzip (ms)', 'Balana nạp (ms)',
                  'Balana đánh giá, trung bình (ms)', 'Lấy + kiểm gói epoch (ms)', 'Một chứng chỉ, keep-alive, trung bình: one-shot / S2 + `root_inline` (ms)',
                  'N\\*: one-shot / S2 + `root_inline`', 'MÔ HÌNH: N\\* one-shot ở 10 / 100 Mbit/s'], rows)


def nstar(x):
    return 'mọi N' if x == 'unbounded' else '—' if x is None else vn(x, 1)


def t_e6_closed(period):
    rows = []
    sysn = {'cert-hier': 'Cert-Hier (không khoá)', 'balana-rwlock': 'Balana + khoá đọc-ghi', 'balana-swap': 'Balana + hoán đổi nguyên tử'}
    for system in ('cert-hier', 'balana-rwlock', 'balana-swap'):
        for x in E6['closed_loop']:
            if x['system'] == system and x['period_ms'] == period:
                lu = x['latency_us']
                rows.append([sysn[system], x['readers'], vn(x['throughput_per_s'], 0), vn(lu['p50'], 1), vn(lu['p99'], 1), vn(lu['p999'], 1), vn(lu['max'] / 1000, 2),
                             x['epochs_published'], vn(x['publish_or_reload_ms']['p50'], 2), vn(x['publish_or_reload_cpu_ms_mean'], 2)])
    return table(['Hệ', 'Luồng đọc', 'Thông lượng (yêu cầu/giây)', 'p50 (µs)', 'p99 (µs)', 'p99,9 (µs)', 'Lớn nhất (ms)', 'Epoch đã xuất bản',
                  'Xuất bản / nạp lại, p50 (ms)', 'CPU mỗi lần xuất bản / nạp lại (ms)'], rows)


def t_e6_open():
    rows = []
    for x in E6['open_loop']:
        m = x['measured_over_model']
        rows.append(['Cert-Hier' if x['system'] == 'cert-hier' else 'Balana + khoá đọc-ghi', x['period_ms'] // 1000, vn(x['utilisation'], 3), vn(x['service_us']['mean'], 1),
                     vn((x.get('reload_ms') or {}).get('mean'), 1), f"{vn(x['measured_wait_us']['mean'], 1)} · {vn(x['measured_wait_us']['p99'], 1)}",
                     vn(x['pollaczek_khinchine_mean_wait_us'], 1), vn(x.get('interruption_model_mean_wait_us'), 1), vn(x.get('multiple_vacation_model_mean_wait_us'), 1),
                     f"{vn(x['simulation_wait_us']['mean'], 1)} · {vn(x['simulation_wait_us']['p99'], 1)}",
                     f"{vn(m['pollaczek_khinchine'], 2)} · {vn(m['interruption'], 2)} · {vn(m['simulation_mean'], 2)} · {vn(m['simulation_p99'], 2)}"])
    return table(['Hệ', 'Chu kỳ T (giây)', 'ρ', 'E[S] (µs)', 'E[V] (ms)', 'Chờ đo được: TB · p99 (µs)', 'P-K: chờ TB (µs)', 'Mô hình ngắt quãng: chờ TB (µs)',
                  'Mô hình nghỉ-khi-rảnh: chờ TB (µs)', 'Mô phỏng: TB · p99 (µs)', 'Đo / mô hình: P-K · ngắt quãng · mô phỏng TB · mô phỏng p99'], rows)


def t_pir():
    rows = []
    for r in PIR['profiles_table']:
        p, v, a, o = r['P_simplepir'], r['V_plain'], r['A1_padded'], r['ORAM_model']
        rows.append([f"`{r['store']}`", r['k'], vn(r['n_pages']), vn(r['b_max']), r['c_fixed_queries'], vn(v['cert_bytes_mean'], 0),
                     vn(a['fixed_c_bytes'], 0), vn(p['hint_bytes_per_epoch'] / 1048576, 2), vn(p['online_bytes_per_request'], 0),
                     vn(p['server_cpu_ms_per_request'], 2), vn(p['client_cpu_ms_per_request'], 2), vn(o['bytes_per_request_fixed_c'], 0),
                     vn(r['padding_inflation_over_index_bytes'], 1)])
    return table(['Kho', 'k', 'N trang', 'B_max', 'c truy vấn / yêu cầu', 'V: byte chứng chỉ (TB)', 'A1: c × B_max', 'P: hint mỗi epoch (MiB)',
                  'P: byte trực tuyến / yêu cầu', 'P: CPU máy chủ / yêu cầu (ms)', 'P: CPU máy khách / yêu cầu (ms)',
                  'Path ORAM (MÔ HÌNH, không chạy): byte / yêu cầu', 'Kho sau đệm / byte chỉ mục'], rows)


def t_pir_k():
    rows = []
    for x in PIR['findings']['k16_versus_k2']['rows']:
        rows.append([f"`{x.get('store')}`"] + [vn(x.get(k), 3) if isinstance(x.get(k), float) else vn(x.get(k)) for k in sorted(x) if k != 'store'])
    head = ['Kho'] + [k for k in sorted(PIR['findings']['k16_versus_k2']['rows'][0]) if k != 'store']
    return table(head, rows)


def t_tests():
    rows = [[r['id'], r['title'], r['status'], vn(r['checks']), vn(r['seconds'], 1)] for r in T['tests']]
    rows.append(['**Tổng**', '', f"**{T['passed']}/{T['total']}**", f"**{vn(T['checks'])}**", f"**{vn(T['seconds'], 1)}**"])
    return table(['Mã', 'Nội dung', 'Kết quả', 'Số phép kiểm', 'Giây'], rows)


# ------------------------------------------------------------------ lookups used by the template
def e4(st, rtt, tls, label):
    return NET['e4']['table'][st][str(rtt)][tls][label]


def e4win(rtt, tls, label):
    c = NET['e4']['comparison'][f'rtt{rtt}_{tls}']
    return f"{c.get(label + ' <= B0-batch', 0)}/{c['sets']}"


def ri_below_one(rtt=0):
    """Stores on which S1H + root_inline needs fewer than one round trip per request on average."""
    tab = NET['e4']['table']
    return sorted(nm(st) for st in tab if float(tab[st][str(rtt)]['keepalive']['S1H@k16+root_inline']['round_trips']) < 1.0)


def ri_beats_one_shot(rtt=50):
    tab = NET['e4']['table']
    return sorted(nm(st) for st in tab if tab[st][str(rtt)]['keepalive']['S1H@k16+root_inline']['p50_ms'] <
                  tab[st][str(rtt)]['keepalive']['one-shot@k16']['p50_ms'] - 1.0)


def e6c(system, period, readers):
    return next(x for x in E6['closed_loop'] if x['system'] == system and x['period_ms'] == period and x['readers'] == readers)


def e6max(system, key='max', period=None):
    return max(x['latency_us'][key] for x in E6['closed_loop'] if x['system'] == system and (period is None or x['period_ms'] == period))


def e6ratio(key, system='cert-hier', period=None, lo=0.0, hi=9.9, inverse=False):
    """Range of measured / model over the open-loop runs of one system (optionally one period, a utilisation band)."""
    v = [x['measured_over_model'][key] for x in E6['open_loop'] if x['system'] == system and x['measured_over_model'].get(key) is not None
         and (period is None or x['period_ms'] == period) and lo <= x['utilisation'] <= hi]
    if inverse:
        v = [1.0 / y for y in v]
    return f"{vn(min(v), 2)}–{vn(max(v), 2)}"


def e6range(system, key, readers_max=8, sub='p999', scale=1.0):
    v = [x[key][sub] * scale if isinstance(x[key], dict) else x[key] * scale for x in E6['closed_loop']
         if x['system'] == system and x['readers'] <= readers_max and x[key] is not None]
    return f"{vn(min(v), 1)}–{vn(max(v), 1)}"


def e6reloads(period=10000):
    return max(x.get('reload_ms', {}).get('count', 0) for x in E6['open_loop'] if x['period_ms'] == period and x['system'] == 'balana-rwlock')


def tm(name, impl, key, q='p50'):
    return V['timing'][name][impl][key][q]


def tm_range(impl, key, q='p50'):
    v = [r[impl][key][q] for r in V['timing'].values()]
    return f"{vn(min(v), 1)}–{vn(max(v), 1)}"


def cert_ratio():
    ws = V['wire_sizes']
    a = sum(v['mean_certificate_bytes_v2'] * v['certificates'] for k, v in ws.items() if 'mean_certificate_bytes_u1_json_accounting' in v and '[' not in k)
    b = sum(v['mean_certificate_bytes_u1_json_accounting'] * v['certificates'] for k, v in ws.items() if 'mean_certificate_bytes_u1_json_accounting' in v and '[' not in k)
    return 100.0 * (1 - a / b)


def index_ratio():
    st = SB['stores']
    return sum(r['json_index_bytes'] for r in st.values()) / sum(r['index_bytes'] for r in st.values())


def nstar_range(rtts, key='N_star_gzip_one_shot'):
    v = [x[key] for r in NET['e5'].values() for rtt, x in r['by_rtt'].items() if rtt in rtts and isinstance(x[key], (int, float))]
    return f"{vn(min(v), 1)}–{vn(max(v), 1)}" if v else '—'


def nstar_lazy_lower(rtts=('20', '50')):
    """Stores on which the lazy strategy has a lower N* than one-shot at every listed RTT / all stores."""
    n = 0
    for r in NET['e5'].values():
        ok = [isinstance(r['by_rtt'][t]['N_star_gzip_s2_root_inline'], (int, float)) and isinstance(r['by_rtt'][t]['N_star_gzip_one_shot'], (int, float))
              and r['by_rtt'][t]['N_star_gzip_s2_root_inline'] < r['by_rtt'][t]['N_star_gzip_one_shot'] for t in rtts]
        n += all(ok)
    return f"{n}/{len(NET['e5'])}"


def obl(k, rule, key='mean_extra_pages'):
    return OBL['breakdown'][f'gpms_w3_k{k}'][rule][key]


def sound_checks():
    t = OBL['soundness']['total']
    return [t['checks'], t['failures']]


def bullets(items, n=None):
    return '\n'.join('- ' + x for x in (items[:n] if n else items))


FIELD = re.compile(r'\{\{(.+?)\}\}', re.S)
MISSING = []


def render(text):
    def sub(m):
        expr, _, fmt = m.group(1).partition('|')
        try:
            val = eval(expr.strip(), globals())        # the template is part of this repository
        except Exception as ex:
            if not DRAFT:
                raise RuntimeError(f'field {{{{{m.group(1)}}}}}: {type(ex).__name__}: {ex}')
            MISSING.append(f'{expr.strip()[:90]} -> {type(ex).__name__}: {str(ex)[:60]}')
            return '⟨?⟩'
        if fmt:
            f = fmt.strip()
            return vn(val, int(f)) if f.isdigit() else (pct(val[0], val[1]) if f == 'pct' else format(val, f))
        return val if isinstance(val, str) else vn(val)
    return FIELD.sub(sub, text)


def main():
    if not DRAFT:
        if not T or not T.get('all_passed') or T.get('quick'):
            raise SystemExit('refusing to write the report: the last full run of test_u3_all.py did not pass')
        if 'SEAL_CHECK PASS' not in SEAL:
            raise SystemExit('refusing to write the report: no SEAL_CHECK PASS in work/seal_check_output.txt')
    out = render(TMPL.read_text(encoding='utf-8'))
    if DRAFT:
        out = '> **BẢN NHÁP** — bộ kiểm thử chưa chạy đủ; không dùng số liệu của bản này.\n\n' + out
    OUT.write_text(out, encoding='utf-8', newline='\n')
    print('written', OUT.name, len(out.split('\n')), 'lines', '(draft)' if DRAFT else '')
    for x in MISSING:
        print('  unresolved:', x)


if __name__ == '__main__':
    main()
