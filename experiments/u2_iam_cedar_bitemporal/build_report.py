import sys; sys.dont_write_bytecode = True
r"""Renders U2_SUMMARY_REPORT_VI.md from templates/U2_SUMMARY_REPORT_VI.tmpl.md.

Every number of the report is a field {{ expression | format }} evaluated on the JSON files
of results/ (names: ic = u2_iam_and_cedar, ab = lift ablation, wl = workloads, e7, e8, st = stores,
tr = test report), or a table built here from the same files.  Formats: n (integer, dot as thousands
separator), f1 f2 f3 (decimal comma), p1 p2 (percent), s (text).  The report is written only
when the last full test run passed every test and no experiment has a mismatch; `draft`
overrides.           Run: python -I -B -X utf8 build_report.py [draft]
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u2_common as K  # noqa: E402

DRAFT = 'draft' in sys.argv[1:]
R = K.RESULTS


def load(name):
    p = R / name
    return K.load(p) if p.exists() else {}


ic, wl, e7, e8, st, tr = (load(n) for n in ('u2_iam_and_cedar.json', 'u2_workloads_w2_w3_and_scale2560.json', 'u2_e7_epoch_churn.json',
                                            'u2_e8_bitemporal_asof.json', 'u2_benchmark_stores_for_u3.json', 'u2_test_report.json'))
iam, ced = ic.get('iam', {}), ic.get('cedar', {})
ab = load('u2_ablation_store_lift.json')


def vn(x, d=None):
    """Vietnamese number format: 1.234.567 and 12,35."""
    if x is None:
        return '—'
    if isinstance(x, bool):
        return 'có' if x else 'không'
    if d is None and isinstance(x, float) and x == int(x):
        x = int(x)
    if isinstance(x, int) and d is None:
        return f'{x:,}'.replace(',', '.')
    s = f'{float(x):,.{d if d is not None else 3}f}'
    return s.replace(',', '§').replace('.', ',').replace('§', '.')


def fmt(v, f):
    f = f.strip()
    if f == 's':
        return str(v)
    if f == 'n':
        return vn(int(round(v)))
    if f in ('f1', 'f2', 'f3', 'f4'):
        return vn(v, int(f[1]))
    if f in ('p1', 'p2', 'p3'):
        return vn(v, int(f[1])) + '%'
    raise ValueError(f)


def pct(a, b, d=1):
    return vn(100 * a / b, d) + '%' if b else '—'


def row(*cells):
    return '| ' + ' | '.join(str(c) for c in cells) + ' |'


def head(*cells):
    return row(*cells) + '\n' + '|' + '---|' * len(cells)


# ------------------------------------------------------------------ tables
def t_iam_parts():
    out = [head('Phần', 'Chính sách / danh tính', 'Lượt đánh giá', 'Sai khác', 'Chứng chỉ bị bác', 'Header `naive` sai')]
    pp, ph = iam['per_policy'], iam['per_policy_head']
    for lab, v, who in (('Từng chính sách, bố cục `doc` (snapshot niêm phong)', pp['doc'], pp['policies']),
                        ('Từng chính sách, bố cục `trie`', pp['trie'], pp['policies']),
                        ('Từng chính sách, checkout HEAD (mới hơn một ngày), `doc`', ph['doc'], ph['policies']),
                        ('Từng chính sách, checkout HEAD, `trie`', ph['trie'], ph['policies'])):
        out.append(row(lab, vn(who), vn(v['requests']), vn(v['mismatches']), vn(v['certificates_rejected']),
                       f"{vn(v['naive_wrong'])} ({pct(v['naive_wrong'], v['requests'])})"))
    for sec, lab in (('identities', 'Danh tính 1–10 chính sách'), ('bundles', 'Bó doanh nghiệp 50–500 statement')):
        s = iam[sec]
        for lay in ('doc', 'trie'):
            v = s[f'{lay}_k16']
            out.append(row(f'{lab}, `{lay}`, k = 16', vn(s['groups']), vn(v['requests']), vn(v['mismatches']), vn(v['certificates_rejected']),
                           f"{vn(v['naive_wrong'])} ({pct(v['naive_wrong'], v['requests'])})"))
    b = iam['boundary']
    out.append(row('Hai tầng: danh tính + permissions boundary', vn(b['pairs']), vn(b['requests']), vn(b['mismatches']), vn(b['certificates_rejected']),
                   f"{vn(b['naive_wrong'])} ({pct(b['naive_wrong'], b['requests'])})"))
    for key, lab in (('doc_k16', 'Kho cả corpus (1.729 danh tính), `doc`, k = 16'), ('trie_k16', 'Kho cả corpus, `trie`, k = 16')):
        v = iam['corpus_store'][key]
        out.append(row(lab, vn(v['store']['identities']), vn(v['requests']), vn(v['mismatches']), vn(v['certificates_rejected']), 'không đo'))
    t = iam['total']
    out.append(row('**Tổng (mọi cấu hình, kể cả ablation và cây ba giá trị)**', '', f"**{vn(t['request_evaluations'])}**", f"**{vn(t['mismatches'])}**",
                   f"**{vn(t['certificates_rejected'])}**", f"**{vn(t['naive_wrong'])} / {vn(t['naive_checked'])}**"))
    return '\n'.join(out)


def t_iam_pages():
    cols = ('B0', 'S0', 'S1', 'S1D', 'S2', 'CERT*')
    out = [head('Tập', 'Bố cục', 'k', *cols, 'Byte chứng chỉ S1')]
    for sec, lab in (('identities', 'Danh tính'), ('bundles', 'Bó doanh nghiệp')):
        s = iam[sec]
        for key, lay, k in (('doc_k16', 'doc', 16), ('trie_k16', 'trie', 16), ('ablation_doc_k2', 'doc', 2), ('ablation_trie_k2', 'trie', 2)):
            v = s[key]
            note = '' if key.endswith('k16') else f" (ablation, {vn(v['requests'])} yêu cầu)"
            out.append(row(lab + note, f'`{lay}`', k, *[vn(v['mean_pages'].get(c), 3) for c in cols], vn(v.get('mean_bytes_S1'), 0)))
    for key, lay, k in (('doc_k16', 'doc', 16), ('trie_k16', 'trie', 16), ('doc_k2', 'doc', 2), ('trie_k2', 'trie', 2)):
        v = iam['corpus_store'][key]
        out.append(row('Kho cả corpus', f'`{lay}`', k, *[vn(v['mean_pages'].get(c), 3) for c in cols], vn(v.get('mean_bytes_S1'), 0)))
    return '\n'.join(out)


def t_iam_class(sec='identities', key='trie_k16'):
    v = iam[sec][key]['by_class']
    out = [head('Lớp quyết định (theo bộ thông dịch tham chiếu)', 'Yêu cầu', 'S1 (trang)', 'trong đó chỉ mục', 'thuộc tính phải lấy', 'CERT\\*', 'Byte', 'Chứng chỉ 0 trang')]
    for cls, lab in (('Allow', 'Allow'), ('ExplicitDeny', 'Deny tường minh'), ('ImplicitDeny', 'Deny mặc định')):
        c = v[cls]
        out.append(row(lab, vn(c['requests']), vn(c['S1'], 3), vn(c['index'], 3), vn(c['support'], 3), vn(c.get('CERT*'), 3), vn(c['bytes'], 0),
                       f"{vn(c['zero_page_certificates'])} ({pct(c['zero_page_certificates'], c['requests'])})"))
    return '\n'.join(out)


def t_deny():
    out = [head('Tập (bố cục `trie`, k = 16)', 'Yêu cầu bị từ chối', 'Loại chứng chỉ', 'Số chứng chỉ', 'S1 (trang)', 'CERT\\*', 'Byte', '0 trang')]
    names = {'ExplicitDeny/explicit-witness': ('có statement Deny khớp', 'nhân chứng Deny (một statement giá trị D)'),
             'ExplicitDeny/default-refutation': ('có statement Deny khớp', 'bác bỏ mọi nhánh Allow (không mở statement Deny nào)'),
             'ImplicitDeny/default-refutation': ('không statement nào khớp', 'bác bỏ mọi nhánh Allow')}
    for sec, lab in (('identities', 'Danh tính'), ('bundles', 'Bó doanh nghiệp')):
        d = iam[sec]['trie_k16']['deny_certificates']
        for key, (a, b) in names.items():
            if key in d:
                c = d[key]
                out.append(row(lab, a, b, vn(c['certificates']), vn(c['mean_pages_S1'], 3), vn(c['mean_pages_CERT*'], 3), vn(c['mean_bytes'], 0), vn(c['zero_page'])))
    return '\n'.join(out)


def t_cap():
    out = [head('Tập (các nhóm ablation)', 'Bố cục', 'Trần token/header', 'S1 (trang)', 'Byte chứng chỉ', 'Byte chỉ mục', 'Trang lớn nhất (byte)')]
    for sec, lab in (('identities', 'Danh tính'), ('bundles', 'Bó doanh nghiệp')):
        for lay in ('doc', 'trie'):
            for cap in ('cap_8', 'cap_16', 'cap_64', 'cap_none'):
                v = iam[sec][f'ablation_{lay}_{cap}']
                out.append(row(lab, f'`{lay}`', {'cap_none': 'không trần (U1)'}.get(cap, cap[4:]), vn(v['mean_pages']['S1'], 3), vn(v['mean_bytes_S1'], 0),
                               vn(v['index_bytes']), vn(v['max_page_bytes'])))
    for lay in ('doc', 'trie'):
        for cap, v in iam['corpus_store'][f'{lay}_k16_cap_sweep'].items():
            out.append(row('Kho cả corpus', f'`{lay}`', cap, vn(v['mean_pages_S1'], 3), vn(v['mean_bytes_S1'], 0), vn(v['index_bytes']), vn(v['max_page_bytes'])))
    return '\n'.join(out)


def t_traps():
    c = iam['traps']['counts']
    out = [head('Cấu trúc', 'Mệnh đề trong statement Allow', 'trong đó không có mệnh đề nào khác buộc khoá phải có mặt', 'Số chính sách', 'Trong statement Deny (không được che)')]
    for tag, lab in (('forallvalues_positive', '`ForAllValues:` + toán tử dương (đúng rỗng khi thiếu khoá)'), ('ifexists', 'hậu tố `IfExists` (đúng khi thiếu khoá)'),
                     ('negated_operator', 'toán tử phủ định `…Not…` (đúng khi thiếu khoá)')):
        out.append(row(lab, vn(c.get(f'Allow_{tag}_clauses', 0)), vn(c.get(f'Allow_{tag}_unguarded', 0)), vn(c.get(f'policies_with_Allow_{tag}_unguarded', 0)),
                       vn(c.get(f'Deny_{tag}_unguarded', 0))))
    return '\n'.join(out)


def t_cedar():
    out = [head('Bộ chính sách', 'Policy (permit / forbid)', 'Thực thể', 'Yêu cầu kèm đáp án gốc (khớp)', 'Yêu cầu lưới', 'Sai khác k = 2 / 16', 'S1 k = 2 → 16',
                'CERT\\* k = 16', '`naive` sai', 'Yêu cầu có forbid bị bỏ qua do lỗi', 'trong đó vẫn Allow')]
    for name, v in ced['cases'].items():
        e = v['errors']
        out.append(row(name, f"{v['policies']} ({v['permit']} / {v['forbid']})", v['entities'], f"{v['shipped_requests']} ({v['shipped_matching_expected']})",
                       vn(v['k16']['requests'] - v['shipped_requests']), f"{v['k2']['mismatches']} / {v['k16']['mismatches']}",
                       f"{vn(v['k2']['mean_pages']['S1'], 3)} → {vn(v['k16']['mean_pages']['S1'], 3)}", vn(v['k16']['mean_pages']['CERT*'], 3),
                       v['k16']['naive_wrong'], e['requests_with_a_forbid_skipped_by_error'], e['allow_while_a_forbid_was_skipped']))
    t = ced['total']
    out.append(row('**Tổng**', f"**{t['policies']}**", '', f"**{t['shipped_requests']} ({t['shipped_matching_expected']})**", f"**{vn(t['requests'] - t['shipped_requests'])}**",
                   f"**{t['mismatches_k2']} / {t['mismatches']}**", '', '', f"**{t['naive_wrong']}**", f"**{t['requests_with_a_forbid_skipped_by_error']}**",
                   f"**{t['allow_while_a_forbid_was_skipped']}**"))
    return '\n'.join(out)


def t_w1w2():
    cols = ('B0', 'RB2', 'S0', 'S1', 'S1D', 'S1H', 'S2', 'CERT*', 'OPT')
    out = [head('Tập', 'Yêu cầu', 'Workload', *[c.replace('*', '\\*') for c in cols], 'S1 so với OPT', 'S1D so với OPT')]
    for name, v in wl['w1_vs_w2'].items():
        for w in ('W1', 'W2'):
            a, b = v['2'][w], v['16'][w]
            cells = []
            for c in cols:
                x, y = a['mean_pages'].get(c), b['mean_pages'].get(c)
                cells.append(f'{vn(x, 3)} → {vn(y, 3)}' if (x is not None and y is not None) else (vn(x, 3) + ' → —' if x is not None else '—'))
            g = b.get('gap_to_OPT_percent') or {}
            out.append(row(name if w == 'W1' else '', vn(v['requests']) if w == 'W1' else '', w, *cells,
                           ('+' + vn(g['S1'], 2) + '%') if 'S1' in g else '—', ('+' + vn(g['S1D'], 2) + '%') if 'S1D' in g else '—'))
    return '\n'.join(out)


def t_s1h():
    g = wl['s1h_generalisation']
    lab = {'W1->W1': 'W1 nửa đầu → W1 nửa sau (cách của U1)', 'W1->W2': 'W1 nửa đầu → W2 nửa sau', 'W2->W2': 'W2 nửa đầu → W2 nửa sau',
           'W1->W3': 'W1 nửa đầu → W3 nửa sau', 'W3->W3': 'W3 nửa đầu → W3 nửa sau', 'W2->W3': 'W2 nửa đầu → W3 nửa sau'}
    out = [head('Hiệu chỉnh bit → chấm điểm', 'Cấu hình (13 tập × k ∈ {2, 16})', 'Bit chọn đúng phương án tốt hơn', 'Mất nhiều nhất (trang)', 'Cấu hình chọn sai')]
    for key, v in g.items():
        out.append(row(lab[key], v['configurations'], v['bit_picks_the_better'], vn(v['max_regret_pages'], 3), ', '.join(v['losers']) or '—'))
    return '\n'.join(out)


def t_decisions():
    out = [head('Tập', 'W1 (P / D / NA / I)', 'W2', 'W3', 'Thông tin tương hỗ chuẩn hoá W1 → W2 → W3')]
    for name, v in wl['w1_vs_w2'].items():
        cells = []
        for w in ('W1', 'W2', 'W3'):
            d = v['16'][w]['decisions']
            cells.append(' / '.join(str(d.get(x, 0)) for x in ('P', 'D', 'NA', 'I')))
        dep = v['dependence']
        out.append(row(name, *cells, ' → '.join(vn(dep[w]['mean_normalised_mutual_information'], 3) for w in ('W1', 'W2', 'W3'))))
    return '\n'.join(out)


def t_gpms():
    out = [head('Workload', 'k', 'P hoặc D / yêu cầu', 'Có nghĩa vụ', 'S1 chỉ quyết định, trang không mang biểu thức', 'S1 chỉ quyết định', 'Giá F5 (trang)',
                'S1 + nghĩa vụ `first` (có bit)', 'như trên, không bit `hasOb`', 'S1 chọn theo thứ tự văn bản', 'Trang phụ cho nghĩa vụ', 'Quyết định thành Indeterminate do F5')]
    for w in ('W1', 'W3'):
        for k in ('2', '16'):
            g = wl['w3_gpms'][w][k]
            m = g['mean_pages']
            out.append(row(w, k, f"{g['permit_or_deny']} / {wl['w3_gpms']['requests']}", g['requests_with_obligations'], vn(m['S1_pages_without_expressions'], 3),
                           vn(m['S1_decision'], 3), vn(g['F5_cost_pages'], 3), vn(m['S1_decision_and_obligations_with_hasOb'], 3),
                           vn(m['S1_decision_and_obligations_without_hasOb'], 3), vn(m.get('S1_document_order_decision_and_obligations'), 3),
                           f"{vn(g['extra_pages_for_obligations']['with_hasOb'], 3)} (+{pct(g['extra_pages_for_obligations']['with_hasOb'], m['S1_decision'])})",
                           g['decisions_made_indeterminate_by_F5']))
    return '\n'.join(out)


def t_scale():
    cols = ('B0', 'RB2', 'S0', 'S1', 'S1D', 'S1H', 'S2')
    out = [head('Tập', 'Luật', 'k', 'Trang chỉ mục (+ khoá)', 'Byte chỉ mục', 'Dựng (giây)', 'Workload', *cols, 'Quyết định P / D / NA / I')]
    for name, v in wl['scale'].items():
        for k in ('2', '16'):
            s = v[k]
            for w in ('W1', 'W2', 'W3'):
                d = s[w]['decisions']
                first = w == 'W1'
                out.append(row(name if first else '', vn(v['rules']) if first else '', k if first else '',
                               f"{vn(s['index_pages'])} ({vn(s['pages_with_support'])})" if first else '', vn(s['index_bytes']) if first else '',
                               vn(s['build_seconds'], 2) if first else '', w, *[vn(s[w]['mean_pages'].get(c), 3) for c in cols],
                               ' / '.join(str(d.get(x, 0)) for x in ('P', 'D', 'NA', 'I'))))
    return '\n'.join(out)


def t_engines():
    out = [head('Tập', 'Động cơ', 'Yêu cầu', 'Động cơ = hồ sơ U1', 'Lớp quyết định = chứng chỉ', 'Quyết định', 'Nạp + đánh giá (giây)')]
    for name, v in wl['scale'].items():
        for kind, lab in (('balana', 'WSO2 Balana 1.2.29'), ('authzforce', 'OW2 AuthzForce 21.0.1')):
            e = v['engines'][kind]
            if 'refused' in e:
                out.append(row(name, lab, '—', '—', '—', '**từ chối nạp**: ' + e['refused'][:150].replace('|', '/'), '—'))
            else:
                out.append(row(name, lab, e['requests'], e['engine_equals_profile'], e['engine_class_equals_certificate'],
                               ', '.join(f'{k}: {n}' for k, n in sorted(e['decisions'].items())), vn(e['seconds_load_and_evaluate'], 1)))
    return '\n'.join(out)


def t_e7():
    out = [head('Kho', 'Epoch', 'Số epoch có thay đổi', 'Sự kiện', 'Fact đổi', 'Trang phải băm lại (tổng)', 'Trang kho lúc cuối', 'Vùng bẩn / kho: trung vị · p99 · lớn nhất',
                'Trang bẩn / fact đổi (trung bình)', 'β · R² của mô hình bẩn = β·Δ·log₁₆N', 'So với xuất bản lại toàn bộ', 'Xuất bản: trung vị · p99 (ms/epoch)', 'Trang/giây')]
    rows = [('UCI', lbl, e7['uci']['epochs'][lbl]) for lbl in ('1h', '1d', '7d')] + [('IAMTrail', '1d', e7['iamtrail']['epochs']['1d'])]
    for kho, lbl, v in rows:
        sh, ps = v['dirty_share_of_store_percent'], v['publish_seconds']['per_epoch']
        f = v['fit_dirty_equals_beta_changed_log16_pages']
        out.append(row(kho, {'1h': '1 giờ', '1d': '1 ngày', '7d': '7 ngày'}[lbl], vn(v['epochs_with_changes']), vn(v['events']), vn(v['facts_changed']),
                       vn(v['pages_rebuilt_with_a_new_hash']), vn(v['final_pages']), f"{vn(sh['p50'], 3)}% · {vn(sh['p99'], 2)}% · {vn(sh['max'], 1)}%",
                       vn(v['dirty_pages_per_changed_fact']['mean'], 2), f"{vn(f['beta'], 3)} · {vn(f['r2'], 3)}", '÷ ' + vn(v['saving_factor_vs_full_republication'], 1),
                       f"{vn(1000 * ps['p50'], 1)} · {vn(1000 * ps['p99'], 1)}", vn(v['publish_seconds']['pages_per_second'])))
    return '\n'.join(out)


def t_e7_peak():
    out = [head('Kho, epoch', 'Epoch', 'Sự kiện', 'Fact đổi', 'Trang bẩn', 'Trang kho', 'Tỷ lệ', 'Giây')]
    for kho, lbl, v in [('UCI', l, e7['uci']['epochs'][l]) for l in ('1h', '1d', '7d')] + [('IAMTrail', '1d', e7['iamtrail']['epochs']['1d'])]:
        for key, lab in (('median_epoch', 'trung vị'), ('peak_epoch', 'đỉnh')):
            r = v[key]
            out.append(row(f'{kho}, {lbl}', lab, vn(r['events']), vn(r['changed']), vn(r['dirty']), vn(r['pages']), vn(r['dirty_share_percent'], 3) + '%', vn(r['seconds'], 3)))
    return '\n'.join(out)


def t_e7_size():
    out = [head('Kho, epoch', 'Cỡ kho', 'Số epoch', 'log₁₆ (số trang)', 'Trang bẩn / fact đổi', 'Vùng bẩn / kho (trung bình)')]
    for kho, lbl, v in [('UCI', l, e7['uci']['epochs'][l]) for l in ('1h', '1d')] + [('IAMTrail', '1d', e7['iamtrail']['epochs']['1d'])]:
        for b, r in v['by_store_size'].items():
            out.append(row(f'{kho}, {lbl}', b.replace('pages', 'trang').replace('..', ' – '), vn(r['epochs']), vn(r['mean_log16_pages'], 2),
                           vn(r['mean_dirty_per_changed_fact'], 3), vn(r['mean_dirty_share_percent'], 3) + '%'))
    return '\n'.join(out)


def t_e8_ref():
    by = e8['uci']['reference']['by_epoch']
    out = [head('Epoch', 'Họ truy vấn', 'Truy vấn', 'As-of trực tuyến ≠ sự thật cuối', 'trong đó Permit sai · Deny cũ', 'Do sự kiện hồi tố (manifest tức thời)',
                'Chỉ do trễ xuất bản', 'Kho một trục, đọc lúc truy vấn ≠ sự thật', 'Kho một trục ≠ as-of trực tuyến')]
    fam = {'A': 'A — dùng sau khi được cấp', 'B': 'B — cặp không liên quan', 'C': 'C — neo theo thời gian hiệu lực', 'all': '**cả ba**'}
    for lbl in ('1h', '1d', '7d'):
        for f in ('A', 'B', 'C', 'all'):
            c = by[lbl][f]
            q = c['queries']
            out.append(row({'1h': '1 giờ', '1d': '1 ngày', '7d': '7 ngày'}[lbl] if f == 'A' else '', fam[f], vn(q),
                           f"{vn(c['asof_online_differs_from_final_truth'])} ({pct(c['asof_online_differs_from_final_truth'], q, 2)})",
                           f"{vn(c['  of_which_false_permit'])} · {vn(c['  of_which_stale_deny'])}",
                           f"{vn(c['fresh_bitemporal_differs_from_truth'])} ({pct(c['fresh_bitemporal_differs_from_truth'], q, 2)})",
                           vn(c['publication_lag_only']),
                           f"{vn(c['one_axis_fresh_cache_differs_from_truth'])} ({pct(c['one_axis_fresh_cache_differs_from_truth'], q, 2)})",
                           vn(c['one_axis_cache_differs_from_asof_online'])))
    return '\n'.join(out)


def t_e8_cert():
    out = [head('Kho', 'Chứng chỉ as-of cấp trực tuyến', 'Khác ngữ nghĩa tham chiếu (v, t)', 'Bị bác lúc cấp', 'Trang trung bình', 'Kiểm lại với manifest gốc (đạt)',
                'Được nhận dưới manifest cuối', 'Kho cuối ≠ sự thật', 'Quyết định đổi từ lúc cấp', 'Permit→Deny · Deny→Permit')]
    for kho, v in (('UCI (epoch 1 ngày)', e8['uci']['certificates']), ('IAMTrail (epoch 1 ngày)', e8['iamtrail'])):
        a = v['audit_at_the_end']
        n = v.get('issued_online', v.get('queries'))
        out.append(row(kho, vn(n), v['decision_differs_from_reference_asof'], v['rejected_at_issue'], vn(v['mean_pages'], 3), vn(a['reverified_against_own_manifest']),
                       vn(a['accepted_against_final_manifest']), a['final_store_differs_from_truth'],
                       f"{vn(a['decision_changed_since_issue'])} ({vn(v['decision_changed_since_issue_percent'], 2)}%)",
                       f"{vn(a['  changed_permit_to_deny'])} · {vn(a['  changed_deny_to_permit'])}"))
    return '\n'.join(out)


def t_e8_families():
    out = [head('Kho', 'Họ truy vấn', 'Truy vấn', 'Quyết định đổi sau khi mọi bản ghi về tới')]
    a = e8['uci']['certificates']['audit_at_the_end']
    n = e8['uci']['certificates']['issued_online'] // 3
    for f, lab in (('A', 'A — dùng sau khi được cấp'), ('B', 'B — cặp không liên quan'), ('C', 'C — neo theo thời gian hiệu lực')):
        out.append(row('UCI', lab, vn(n), f"{vn(a.get('decision_changed_family_' + f, 0))} ({pct(a.get('decision_changed_family_' + f, 0), n, 2)})"))
    a = e8['iamtrail']['audit_at_the_end']
    for f, lab in (('A', 'A — giữa CreateDate và commit ghi nhận'), ('B', 'B — trong một ngày sau khi ghi nhận'), ('C', 'C — tới 30 ngày trước CreateDate')):
        q = a.get('queries_family_' + f, 0)
        out.append(row('IAMTrail', lab, vn(q), f"{vn(a.get('decision_changed_family_' + f, 0))} ({pct(a.get('decision_changed_family_' + f, 0), q, 2)})"))
    return '\n'.join(out)


def t_stores():
    out = [head('Kho', 'Loại', 'k', 'Trang chỉ mục', 'Byte chỉ mục', 'Khoá', 'Yêu cầu', 'Quyết định', 'Trang / chứng chỉ', 'Byte / chứng chỉ', 'gzip (trang + yêu cầu)')]
    for name, v in st['stores'].items():
        s = v['statistics']
        out.append(row(f'`{name}`', v['kind'], v['k'], vn(s['index_pages']), vn(s['index_bytes']), vn(s['keys']), vn(s['requests']),
                       ', '.join(f'{k}: {n}' for k, n in s['decisions'].items()), vn(s['mean_certificate_pages'], 3), vn(s['mean_certificate_bytes'], 0),
                       vn(s['gzip_bytes']['pages'] + s['gzip_bytes']['requests'])))
    return '\n'.join(out)


def t_tests():
    out = [head('Mã', 'Nội dung', 'Kết quả', 'Số phép kiểm', 'Giây')]
    for r in tr.get('rows', []):
        out.append(row(r['id'], r['title'], r['status'], vn(r['checks']), vn(r['seconds'], 1)))
    out.append(row('**Tổng**', '', f"**{tr.get('passed')}/{tr.get('tests')}**", f"**{vn(tr.get('checks'))}**", f"**{vn(tr.get('seconds'), 1)}**"))
    return '\n'.join(out)


def seal_lines():
    p = K.WORK / 'seal_check_output.txt'
    return p.read_text(encoding='utf-8').strip() if p.exists() else '(chưa chạy)'


def bookkeeping():
    p = K.WORK / 'external_git_bookkeeping.txt'
    lines = [ln for ln in p.read_text(encoding='utf-8').splitlines() if ln.strip()] if p.exists() else []
    vi = {'modification time only; SHA-1 trailer and verify-pack pass': 'chỉ đổi thời điểm sửa; SHA-1 ở đuôi tệp và `git verify-pack` đều đạt',
          'stat cache rewritten; working tree identical to HEAD': 'bộ đệm stat của Git được ghi lại; cây làm việc trùng HEAD'}
    return '\n'.join(f'  - `{ln.split(" (")[0]}` — {vi.get(ln.split(" (", 1)[1].rstrip(")"), ln.split(" (", 1)[1].rstrip(")"))}'
                     for ln in lines) or '  - (không có)'


def gate():
    problems = []
    if not tr or tr.get('quick') or tr.get('passed') != tr.get('tests'):
        problems.append('the last full test run did not pass every test')
    if iam and (iam['total']['mismatches'] or iam['total']['certificates_rejected']):
        problems.append('IAM mismatches')
    if ced and (ced['total']['mismatches'] or ced['total']['mismatches_k2'] or ced['total']['shipped_matching_expected'] != ced['total']['shipped_requests']):
        problems.append('Cedar mismatches')
    if wl and wl.get('wrong_decisions_total'):
        problems.append('workload decisions')
    return problems


def render(text):
    ns = dict(globals())

    def sub(m):
        body = m.group(1)
        expr, _, f = body.rpartition('|') if '|' in body and body.rsplit('|', 1)[1].strip() in ('n', 's', 'f1', 'f2', 'f3', 'f4', 'p1', 'p2', 'p3') else (body, '', 's')
        try:
            return fmt(eval(expr.strip(), ns), f)          # noqa: S307  (template of this project, no outside input)
        except Exception as ex:                            # noqa: BLE001
            if DRAFT:
                return f'⟦{expr.strip()}: {type(ex).__name__}⟧'
            raise RuntimeError(f'field {{{{{body}}}}}: {ex!r}')

    return re.sub(r'\{\{(.+?)\}\}', sub, text, flags=re.S)


def main():
    problems = gate()
    if problems and not DRAFT:
        raise SystemExit('refusing to write the report: ' + '; '.join(problems))
    tmpl = (HERE / 'templates' / 'U2_SUMMARY_REPORT_VI.tmpl.md').read_text(encoding='utf-8')
    out = render(tmpl)
    if DRAFT and problems:
        out = '> BẢN NHÁP — ' + '; '.join(problems) + '\n\n' + out
    target = HERE / ('U2_SUMMARY_REPORT_VI_draft.md' if DRAFT else 'U2_SUMMARY_REPORT_VI.md')
    target.write_text(out, encoding='utf-8', newline='\n')
    print('wrote', target.name, len(out), 'characters;', out.count('⟦'), 'unresolved fields')


if __name__ == '__main__':
    main()
