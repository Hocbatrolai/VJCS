import sys; sys.dont_write_bytecode = True
r"""U4 report builder: templates/U4_SUMMARY_REPORT_VI.tmpl.md + results/*.json -> U4_SUMMARY_REPORT_VI.md.

    python -I -B -X utf8 build_report.py

Every number in the report comes from the result files (placeholders {{name}} and generated tables {{TABLE_*}}).
The builder refuses to write unless results/u4_test_report.json says that the last full test run passed.
Numbers are written the Vietnamese way (decimal comma, dot for thousands).
"""
import json
import re
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE / 'results'
WORK = HERE / 'work'
TMPL = HERE / 'templates' / 'U4_SUMMARY_REPORT_VI.tmpl.md'
OUT = HERE / 'U4_SUMMARY_REPORT_VI.md'
STORES11 = ['kmarket-hier', 'conference3', 'continue-a', 'gpms', 'itrust3-10', 'iam_identity_3_policies', 'iam_bundle',
            'iam_corpus_1729_identities', 'cedar_photoapp', 'uci_asof_first_150000_events', 'xacml_itrust3_40']
SHORT = {'iam_corpus_1729_identities': 'iam_corpus_1729', 'uci_asof_first_150000_events': 'uci_asof_150k', 'xacml_itrust3_40': 'itrust3-40',
         'iam_identity_3_policies': 'iam_identity_3'}
BASE8 = ['B0-batch@k16', 'S0@k2', 'S1H@k16', 'S2@k16', 'S1H@k16+root_inline', 'S2@k16+root_inline', 'one-shot@k16', 'one-shot@k16+root_inline']


def load(p):
    return json.loads(Path(p).read_text(encoding='utf-8'))


def vn(x, d=1):
    """1234.5 -> '1.234,5' (Vietnamese)."""
    if x is None:
        return '—'
    if isinstance(x, str):
        return {'unbounded': 'mọi N', 'always': 'luôn lợi', 'never': 'không bao giờ'}.get(x, x)
    if isinstance(x, bool):
        return 'có' if x else 'không'
    if isinstance(x, int) and d == 0:
        s = f'{x:,}'
        return s.replace(',', '.')
    s = f'{float(x):,.{d}f}'
    return s.replace(',', 'X').replace('.', ',').replace('X', '.')


def pct(x, d=1):
    return '—' if x is None else vn(100 * x, d) + '%'


def sh(st):
    return SHORT.get(st, st)


def table(head, rows):
    out = ['| ' + ' | '.join(head) + ' |', '| ' + ' | '.join('---' for _ in head) + ' |']
    out += ['| ' + ' | '.join(str(c) for c in r) + ' |' for r in rows]
    return '\n'.join(out)


# ---------------------------------------------------------------- A
def tables_a(a):
    rows = []
    for row in a['speed']['rows']:
        def g(k, f):
            return vn(row.get(k, {}).get(f), 1)
        rows.append([f'`{row["frames"]}`', vn(row['mean_certificate_bytes'], 0) if isinstance(row['mean_certificate_bytes'], int) else vn(row['mean_certificate_bytes'], 0),
                     f"{g('windows_java', 'cached_p50_us')} · {g('windows_java', 'cached_p99_us')}", f"{g('linux_java', 'cached_p50_us')} · {g('linux_java', 'cached_p99_us')}",
                     f"{g('windows_rust', 'cached_p50_us')} · {g('windows_rust', 'cached_p99_us')}", f"{g('linux_rust', 'cached_p50_us')} · {g('linux_rust', 'cached_p99_us')}",
                     f"{vn(row.get('windows_java', {}).get('full_p50_us'), 0)} / {vn(row.get('windows_rust', {}).get('full_p50_us'), 0)}",
                     f"{vn(row.get('linux_java', {}).get('full_p50_us'), 0)} / {vn(row.get('linux_rust', {}).get('full_p50_us'), 0)}",
                     f"{vn(row.get('java_linux_over_windows_cached_p50'), 2)} / {vn(row.get('rust_linux_over_windows_cached_p50'), 2)}"])
    speed = table(['Khung', 'Byte chứng chỉ TB', 'Java Win (24): p50 · p99 µs', 'Java Linux (21): p50 · p99 µs', 'Rust Win (1.96): p50 · p99 µs',
                   'Rust Linux (1.75): p50 · p99 µs', 'Kiểm đủ gói p50 Win: Java / Rust (µs)', 'Kiểm đủ gói p50 Linux: Java / Rust (µs)',
                   'Linux ÷ Windows (p50 cache): Java / Rust'], rows)
    b = a['bit_for_bit']
    bits = table(['Máy', 'JDK / rustc', 'SHA-256 dòng phán quyết Java', 'SHA-256 dòng phán quyết Rust', 'Số dòng', 'Bộ chứng minh Java: kho · dòng · lệch'],
                 [['Windows 11 (hôm nay)', a['machines']['windows']['java'].replace('"', '') + ' / ' + a['machines']['windows']['rustc'].split(' (')[0],
                   f"`{b['windows_today']['java_sha256'][:16]}…`", f"`{b['windows_today']['rust_sha256'][:16]}…`", vn(b['windows_today']['java_lines'], 0),
                   f"{b['windows_today']['stores']} · {vn(b['windows_today']['prover_lines'], 0)} · {b['windows_today']['prover_mismatches']}"],
                  ['Ubuntu 24.04 (Azure)', a['machines']['linux']['java'] + ' / ' + a['machines']['linux']['rustc'].split(' (')[0],
                   f"`{b['linux']['java_sha256'][:16]}…`", f"`{b['linux']['rust_sha256'][:16]}…`", vn(b['linux']['java_lines'], 0),
                   f"{b['linux']['stores']} · {vn(b['linux']['prover_lines'], 0)} · {b['linux']['prover_mismatches']}"]])
    return speed, bits


# ---------------------------------------------------------------- B
def cell(b, st, label, tls):
    for c in b['e4']['cells']:
        if c['store'] == st and c['label'] == label and c['tls'] == tls:
            return c
    return None


def tables_b(b):
    T = {}
    w0, w1 = b['wan']['start'], b['wan']['end']

    def wrow(name, f):
        return [name, f(w0), f(w1)]
    q = lambda d: f"{vn(d['p50'], 1)} · {vn(d['p95'], 1)} · {vn(d['p99'], 1)} · {vn(d['min'], 1)}–{vn(d['max'], 1)}"  # noqa: E731
    T['wan'] = table(['Đại lượng', 'Đầu phiên', 'Cuối phiên'], [
        wrow('TCP connect (ms): p50 · p95 · p99 · min–max', lambda w: q(w['tcp_connect_ms'])),
        wrow('HTTPS `/ping` keep-alive RTT (ms): p50 · p95 · p99 · min–max', lambda w: q(w['https_ping_rtt_ms'])),
        wrow('RTT p50, KTC 95% bootstrap (ms)', lambda w: f"{vn(w['https_ping_rtt_median_ci95_ms'][0], 2)} – {vn(w['https_ping_rtt_median_ci95_ms'][1], 2)}"),
        wrow('Jitter (TB chênh lệch của hai RTT liên tiếp) · độ lệch chuẩn (ms)', lambda w: f"{vn(w['jitter_ms_mean_abs_successive'], 2)} · {vn(w['rtt_stdev_ms'], 2)}"),
        wrow('Bắt tay TLS 1.3 lạnh (TCP + TLS, ms): p50 · p95 · p99', lambda w: f"{vn(w['tls_cold_handshake_ms']['p50'], 1)} · {vn(w['tls_cold_handshake_ms']['p95'], 1)} · {vn(w['tls_cold_handshake_ms']['p99'], 1)}"),
        wrow('Bắt tay TLS 1.3 resumed (ms): p50 · p95 · p99', lambda w: f"{vn(w['tls_resumed_handshake_ms']['p50'], 1)} · {vn(w['tls_resumed_handshake_ms']['p95'], 1)} · {vn(w['tls_resumed_handshake_ms']['p99'], 1)}"),
        wrow('Byte bắt tay nhận về: lạnh / resumed', lambda w: f"{vn(w['tls_cold_handshake_bytes_in'], 0)} / {vn(w['tls_resumed_handshake_bytes_in'], 0)}"),
        wrow('Thông lượng tải 4,4 MB, kết nối mới (Mbit/s): p50 (min–max)', lambda w: f"{vn(w['fresh_connection_body_mbit_s']['p50'], 1)} ({vn(w['fresh_connection_body_mbit_s']['min'], 1)}–{vn(w['fresh_connection_body_mbit_s']['max'], 1)})"),
        wrow('Thông lượng tải 4,4 MB, kết nối ấm (Mbit/s): p50 (min–max)', lambda w: f"{vn(w['warm_connection_body_mbit_s']['p50'], 1)} ({vn(w['warm_connection_body_mbit_s']['min'], 1)}–{vn(w['warm_connection_body_mbit_s']['max'], 1)})"),
        wrow('Tổng thời gian kéo 4,4 MB qua kết nối mới (ms): p50', lambda w: vn(w['fresh_connection_total_ms']['p50'], 0))])
    for tls, title in (('keepalive', 'ka'), ('cold', 'cold'), ('resumed', 'res')):
        rows = []
        for st in STORES11:
            r = [f'`{sh(st)}`']
            for lab in BASE8:
                c = cell(b, st, lab, tls)
                if not c:
                    r.append('—')
                    continue
                med = c['latency']['median_ms']
                lo, hi = c['latency']['median_ci95_ms']
                r.append(f"{vn(med, 1)} [{vn(lo, 1)}–{vn(hi, 1)}] ({vn(c['round_trips_mean'], 2)})")
            rows.append(r)
        T[f'e4_{title}'] = table(['Kho'] + BASE8, rows)
    rows = []
    for tls in ('cold', 'resumed', 'keepalive'):
        row = [tls]
        for lab in BASE8[1:]:
            x = b['comparisons']['vs_B0_batch'][tls][lab]
            row.append(f"{x['not_slower_by_median']}/{x['stores']} ({x['faster_ci_disjoint']}↑ {x['slower_ci_disjoint']}↓)")
        rows.append(row)
    T['vs_b0'] = table(['TLS'] + [f'{l} ≤ B0' for l in BASE8[1:]], rows)
    rows = []
    for x in b['comparisons']['lazy_connect']:
        rows.append([f'`{sh(x["store"])}`', x['strategy'] + '+RI', x['tls'], vn(x['eager_mean_ms'], 1), vn(x['lazy_mean_ms'], 1),
                     f"{vn(x['mean_saving_ms'], 1)} [{vn(x['mean_saving_ci95_ms'][0], 1)}–{vn(x['mean_saving_ci95_ms'][1], 1)}]", pct(x['mean_saving_share']),
                     pct(x['zero_connection_share_lazy']), vn(x['eager_median_ms'], 1), vn(x['lazy_median_ms'], 1)])
    T['lazy'] = table(['Kho', 'Chiến lược', 'TLS', 'TB eager (ms)', 'TB lazy (ms)', 'Tiết kiệm TB, KTC 95% ghép cặp (ms)', 'Tỉ lệ tiết kiệm',
                       'Yêu cầu không mở kết nối', 'Trung vị eager', 'Trung vị lazy'], rows)
    rows = []
    for x in b['comparisons']['tiers']:
        if x['strategy'] != 'S2':
            continue
        ka, co = x['keepalive'], x['cold_lazy']
        f = lambda d: '—' if not d else f"{vn(d['mean_ms'], 1)} ({vn(d['round_trips'], 2)})"  # noqa: E731
        g = lambda d: '—' if not d else f"{vn(d['mean_ms'], 1)} / {pct(d.get('zero_connection_share'), 0) if d.get('zero_connection_share') is not None else '—'}"  # noqa: E731
        ep = b['epochs'].get(x['store'], {})
        rows.append([f'`{sh(x["store"])}`', f(ka.get('0') or ka.get(0)), f(ka.get('1') or ka.get(1)), f(ka.get('2') or ka.get(2)),
                     g(co.get('0') or co.get(0)), g(co.get('1') or co.get(1)), g(co.get('2') or co.get(2)),
                     ' / '.join(vn((ep.get(L) or {}).get('total_ms_p50'), 1) for L in ('0', '1', '2')),
                     ' / '.join(vn(((ep.get(L) or {}).get('bundle_bytes') or 0) + ((ep.get(L) or {}).get('tier_bytes') or 0), 0) for L in ('0', '1', '2'))])
    T['tiers'] = table(['Kho', 'S2 keep-alive L=0: TB ms (lượt)', 'L=1', 'L=2', 'S2 lạnh: L=0 eager TB ms / không kết nối', 'L=1 lazy', 'L=2 lazy',
                        'E(L) đo thật p50 (ms): L=0 / 1 / 2', 'Byte mỗi epoch: L=0 / 1 / 2'], rows)
    rows = []
    for x in b['comparisons']['hybrid']:
        def h(k):
            d = x.get(k)
            return '—' if not d else f"{vn(d['mean_ms'], 1)}" + (f" ({pct(d['local_share'], 0)} cục bộ)" if d.get('local_share') else '')
        rows.append([f'`{sh(x["store"])}`', h('one-shot@k16+root_inline|keepalive'), h('S2@k16+root_inline|keepalive'), h('HYB@k16+L1|keepalive'), h('HYB@k16+L2|keepalive'),
                     h('one-shot@k16+root_inline|cold'), h('S2@k16+root_inline+lazy|cold'), h('HYB@k16+L1+lazy|cold'), h('HYB@k16+L2+lazy|cold')])
    T['hyb'] = table(['Kho', 'one-shot+RI ka', 'S2+RI ka', 'HYB L1 ka', 'HYB L2 ka', 'one-shot+RI lạnh', 'S2+RI lạnh lazy', 'HYB L1 lạnh lazy', 'HYB L2 lạnh lazy'], rows)
    rows = []
    for st, row in b['e5'].items():
        ns = row['N_star']

        def n(name, tag):
            x = (ns.get(name) or {}).get(f'N_star_{tag}')
            return vn(x, 2) if isinstance(x, (int, float)) and x < 10 else vn(x, 1)
        bal = row['balana'] or {}
        rows.append([f'`{sh(st)}`', f"{vn(row['policy_bytes'], 0)} / {vn(row['policy_gzip_bytes'], 0)}",
                     f"{vn(row.get('pull_raw_total_ms_p50'), 1)} / {vn(row.get('pull_gzip_total_ms_p50'), 1)}",
                     f"{vn(row.get('pull_raw_body_mbit_s_p50'), 1)}", f"{vn(bal.get('load_ms_p50'), 1)} · {vn(bal.get('eval_ms_mean'), 3)}" if bal else '— (cận dưới)',
                     f"{n('one-shot@k16+root_inline', 'raw')} / {n('one-shot@k16+root_inline', 'gzip')}",
                     f"{n('S2@k16+root_inline', 'raw')} / {n('S2@k16+root_inline', 'gzip')}", f"{n('HYB@k16+L1', 'raw')} / {n('HYB@k16+L1', 'gzip')}",
                     f"{n('HYB@k16+L2', 'raw')} / {n('HYB@k16+L2', 'gzip')}", f"{n('S2@k16+L2', 'raw')} / {n('S2@k16+L2', 'gzip')}",
                     f"{n('one-shot@k16+root_inline', 'gzip_u3_convention')}"])
    T['e5'] = table(['Chính sách', 'Byte: nguyên bản / gzip', 'Kéo qua TLS lạnh p50 (ms): nguyên bản / gzip', 'Thân tải Mbit/s (nguyên bản)',
                     'Balana Windows: nạp p50 (ms) · đánh giá TB (ms)', 'N*: one-shot+RI (raw / gzip)', 'S2+RI', 'HYB L1', 'HYB L2', 'S2 L2',
                     'N* one-shot+RI gzip theo quy ước U3'], rows)
    rows = []
    for st, cv in b['n_star_curve']['stores'].items():
        opt = cv['cheapest_L_by_requests_per_epoch']
        rows.append([f'`{sh(st)}`', cv['depth'], ' · '.join(f"{p['L']}:{vn(p['S2_round_trips'], 2)}" for p in cv['points']),
                     ' · '.join(f"{N}→L{L}" for N, L in opt.items()),
                     ' · '.join(f"{N}→L{L}" for N, L in cv['cheapest_L_if_levels_in_manifest'].items())])
    T['curve'] = table(['Kho', 'Độ sâu', 'L : lượt khứ hồi S2 (ngoại tuyến, đúng từng yêu cầu)',
                        'Yêu cầu mỗi epoch → L rẻ nhất, như đã hiện thực (mỗi tầng một lô)', 'Nếu các tầng nằm trong manifest (chỉ trả byte)'], rows)
    rows = []
    for x in b['zero_packet_decisions']:
        rows.append([f'`{sh(x["store"])}`', x['L'], pct(x['predicted_zero_rt_share_S2']), pct(x['measured_zero_connection_share']), x['measured_n']])
    T['zp'] = table(['Kho', 'L', 'Dự đoán ngoại tuyến (300 yêu cầu)', 'Đo trên WAN (lazy, lạnh)', 'Số yêu cầu đo'], rows)
    rows = []
    ti = b['tier_identity']
    for st in STORES11:
        v = ti['stores'].get(st)
        if not v:
            continue
        marg = ti.get('marginal_break_even', {}).get('stores', {}).get(st, [])
        rows.append([f'`{sh(st)}`', v['depth'], vn(v['checks'], 0), v['mismatches'], ' · '.join(vn(x, 2) for x in v['batch_level_profile']['S2']),
                     ' · '.join(f"l{x['level']}: {vn(x['level_bytes'] / 1024, 1)} KiB → N>{vn(x['pays_after_requests'], 1)}" for x in marg[:4])])
    T['marg'] = table(['Kho', 'Độ sâu', 'Phép kiểm định luật tầng', 'Sai lệch', 'Hồ sơ lô S2 theo tầng 0 · 1 · 2 · …',
                       'Tầng l: kích thước → tầng đáng nhúng khi N vượt (4 tầng đầu)'], rows)
    rows = [[f"{vn(x['tls_bytes_in'][0] / 1000, 0)}–{vn(x['tls_bytes_in'][1] / 1000, 0)} KB", vn(x['n'], 0), vn(x['median_ms'], 1), vn(x['p25_ms'], 1),
             vn(x['p75_ms'], 1), vn(x['p90_ms'], 1)] for x in b['response_size_effect']['bins']]
    T['rs'] = table(['Byte TLS nhận về', 'Số yêu cầu', 'Trung vị (ms)', 'p25', 'p75', 'p90'], rows)
    return T


# ---------------------------------------------------------------- C
def tables_c(c):
    T = {}
    for per in (1000, 10000, 60000):
        rows = []
        for x in sorted([x for x in c['runs'] if x['period_ms'] == per], key=lambda z: (z['system'], z['readers'])):
            sm, rq, gc = x.get('system_monitor') or {}, x.get('run_queue') or {}, x.get('gc') or {}
            pub = x.get('publish_ms_p50', x.get('reload_ms_p50'))
            pcpu = x.get('publish_cpu_ms_mean', x.get('reload_cpu_ms_mean'))
            rows.append([x['system'], x['readers'], vn(x['throughput_per_s'], 0), vn(x['latency_us']['p50'], 1), vn(x['latency_us']['p99'], 1),
                         vn(x['latency_us']['p999'], 1), vn(x['latency_us']['max'] / 1000, 2), x['epochs_published'], f"{vn(pub, 2)} / {vn(pcpu, 2)}",
                         vn(rq.get('runnable_waiting_threads'), 2), vn(rq.get('runqueue_wait_us_per_request'), 1), vn(gc.get('longest_ms'), 2),
                         vn(sm.get('steal_pct'), 3), vn(sm.get('cpu_busy_pct'), 1)])
        T[f'c_{per}'] = table(['Hệ', 'Luồng đọc', 'Thông lượng (yc/s)', 'p50 (µs)', 'p99 (µs)', 'p99,9 (µs)', 'Lớn nhất (ms)', 'Epoch', 'Xuất bản / nạp lại p50 · CPU TB (ms)',
                               'Luồng chờ CPU TB', 'Chờ hàng đợi CPU / yêu cầu (µs)', 'GC dừng dài nhất (ms)', 'steal (%)', 'CPU bận (%)'], rows)
    rows = []
    for x in c['u3_vs_u4']:
        if x['period_ms'] != 1000:
            continue
        rows.append([x['system'], x['readers'], vn(x['u3_throughput'], 0), vn(x['u4_throughput'], 0), vn(x['u4_over_u3_throughput'], 3),
                     f"{vn(x['u3_p50_us'], 1)} / {vn(x['u4_p50_us'], 1)}", f"{vn(x['u3_p99_us'], 1)} / {vn(x['u4_p99_us'], 1)}", f"{vn(x['u3_max_ms'], 1)} / {vn(x['u4_max_ms'], 1)}"])
    T['u3u4'] = table(['Hệ', 'Luồng đọc', 'Thông lượng U3 (i5, 16 CPU)', 'U4 (Xeon, 2 vCPU)', 'U4 ÷ U3', 'p50 µs: U3 / U4', 'p99 µs: U3 / U4', 'Lớn nhất ms: U3 / U4'], rows)
    rows = []
    for s, v in c['saturation'].items():
        rows.append([s, vn(v['u3_best_throughput'], 0), v['u3_saturates_at_readers'], vn(v['u4_best_throughput'], 0), v['u4_saturates_at_readers'], vn(v['u4_best_over_u3_best'], 3),
                     ' · '.join(f"{p['readers']}:{vn(p['ratio'], 2)}" for p in v['processor_sharing_check'])])
    T['sat'] = table(['Hệ', 'Đỉnh U3 (yc/s)', 'U3 bão hoà từ (luồng)', 'Đỉnh U4 (yc/s)', 'U4 bão hoà từ (luồng)', 'Đỉnh U4 ÷ U3',
                      'p50 đo ÷ p50 mô hình chia sẻ CPU max(1, R/2)·S (theo R)'], rows)
    return T


# ---------------------------------------------------------------- E9
def tables_e9(e):
    rows = []
    for x in e['table']:
        rows.append([f"`{x['id']}`", x['status_u4'], vn(x.get('db_matrix_gb'), 3), vn(x.get('u3_go_answer_ms_gomaxprocs1'), 3), vn(x.get('u4_purego_answer_ms_gomaxprocs1'), 3),
                     vn(x.get('u4_c_answer_ms_gomaxprocs1'), 3), vn(x.get('u4_avx512_answer_ms_gomaxprocs1'), 3), vn(x.get('speedup_answer_c_over_go_same_xeon'), 2),
                     vn(x.get('speedup_answer_c_xeon_over_go_i5'), 2),
                     f"{vn((x.get('u3_go_hint_mult_adds_per_s_one_thread') or 0) / 1e9, 2)} / {vn((x.get('u4_c_hint_mult_adds_per_s_one_thread') or 0) / 1e9, 2)}",
                     f"{vn(x.get('u3_go_hint_wall_s'), 2)} / {vn(x.get('u4_c_hint_wall_s'), 2)}",
                     f"{vn(x.get('u3_go_request_server_ms'), 2)} / {vn(x.get('u4_c_request_server_ms'), 2)}"])
    return table(['Cấu hình', 'U4', 'Ma trận DB (GB)', 'Answer 1 luồng (ms): Go i5 (U3)', 'Go Xeon', 'C Xeon (AVX2)', 'C Xeon (AVX-512)', 'C ÷ Go cùng Xeon', 'C Xeon ÷ Go i5',
                  'Hint 1 luồng (G nhân-cộng/s): Go i5 / C Xeon', 'Hint wall (s): U3 16 luồng / U4 2 vCPU', 'CPU máy chủ mỗi yêu cầu (ms): U3 / U4'], rows)


def g(obj, *path):
    for p in path:
        obj = obj[p]
    return obj


def derived(a, b, c, e, w, pre, rep, post):
    """Named scalars for the prose of the report; every one is read from a result file."""
    D = {}
    st = w['state']
    D['PAUSED_S'] = vn(st['tutorhub_paused_seconds'], 1)
    D['PAUSED_MIN'] = vn(st['tutorhub_paused_seconds'] / 60, 1)
    D['WINDOW_S'] = vn(st['window_seconds'], 1)
    D['STOP_S'] = vn(st['compose_stop_s'], 1)
    D['START_S'] = vn(w['restore']['compose_start_s'], 1)
    mk = w['vm_info_clean']['mem_available_kb']
    D['MEM_CLEAN_KB'] = vn(mk, 0)
    D['MEM_CLEAN_GIB'] = vn(mk / 2 ** 20, 2)
    D['POST_UTC'] = post['checked_utc']
    D['TESTS'] = f"{sum(1 for t in rep['tests'] if t['pass'])}/{len(rep['tests'])}"
    D['CHECKS'] = vn(rep['checks'], 0)
    # ---- A
    bb = a['bit_for_bit']
    D['A_SHA'] = bb['expected_verdict_sha256_from_windows_record']
    D['A_LINES'] = vn(bb['linux']['java_lines'], 0)
    D['A_ACCEPTED'] = vn(bb['linux']['accepted_lines'], 0)
    D['A_PROVER_LINES'] = vn(bb['linux']['prover_lines'], 0)
    D['A_LINUX_S'] = vn(bb['linux']['seconds'], 1)
    D['A_RUSTC_S'] = vn(bb['linux']['rustc_seconds'], 1)
    D['A_WIN_S'] = vn(bb['windows_today']['seconds'], 1)
    sm = a['speed']['summary']
    for k, name in (('java_linux_over_windows_cached_p50', 'A_JR'), ('rust_linux_over_windows_cached_p50', 'A_RR'),
                    ('java_linux_over_windows_full_p50', 'A_JRF'), ('rust_linux_over_windows_full_p50', 'A_RRF'),
                    ('windows_rust_over_java_cached_p50', 'A_W_RJ'), ('linux_rust_over_java_cached_p50', 'A_L_RJ'),
                    ('windows_java_over_rust_full_p50', 'A_W_JRF'), ('linux_java_over_rust_full_p50', 'A_L_JRF')):
        D[name] = vn(sm[k]['median'], 2)
        D[name + '_MIN'], D[name + '_MAX'] = vn(sm[k]['min'], 2), vn(sm[k]['max'], 2)
    km = next(x for x in a['speed']['rows'] if x['frames'] == 'kmarket-hier_k16')
    D['A_KM_WJ_FULL'], D['A_KM_LJ_FULL'] = vn(km['windows_java']['full_p50_us'], 0), vn(km['linux_java']['full_p50_us'], 0)
    D['A_KM_WR_FULL'], D['A_KM_LR_FULL'] = vn(km['windows_rust']['full_p50_us'], 0), vn(km['linux_rust']['full_p50_us'], 0)
    D['A_LJAVA'] = a['machines']['linux']['java']
    D['A_WJAVA'] = a['machines']['windows']['java'].replace('"', '')
    # ---- B
    w0, w1 = b['wan']['start'], b['wan']['end']
    D['RTT'] = vn(w0['https_ping_rtt_ms']['p50'], 1)
    D['RTT_LO'], D['RTT_HI'] = vn(w0['https_ping_rtt_median_ci95_ms'][0], 2), vn(w0['https_ping_rtt_median_ci95_ms'][1], 2)
    D['RTT_P99'] = vn(w0['https_ping_rtt_ms']['p99'], 1)
    D['RTT_MIN'] = vn(w0['https_ping_rtt_ms']['min'], 1)
    D['RTT_END'] = vn(w1['https_ping_rtt_ms']['p50'], 1)
    D['TCP'] = vn(w0['tcp_connect_ms']['p50'], 1)
    D['COLD_HS'], D['RES_HS'] = vn(w0['tls_cold_handshake_ms']['p50'], 1), vn(w0['tls_resumed_handshake_ms']['p50'], 1)
    D['TLS_PART'] = vn(w0['tls_cold_handshake_ms']['p50'] - w0['tcp_connect_ms']['p50'], 1)
    D['TLS_PART_RTT'] = vn((w0['tls_cold_handshake_ms']['p50'] - w0['tcp_connect_ms']['p50']) / w0['https_ping_rtt_ms']['p50'], 1)
    D['HS_RTT'] = vn(w0['tls_cold_handshake_ms']['p50'] / w0['https_ping_rtt_ms']['p50'], 1)
    D['COLD_B'], D['RES_B'] = vn(w0['tls_cold_handshake_bytes_in'], 0), vn(w0['tls_resumed_handshake_bytes_in'], 0)
    D['RES_N'] = vn(w0['tls_resumed_small_handshakes'], 0)
    D['BW_FRESH'], D['BW_WARM'] = vn(w0['fresh_connection_body_mbit_s']['p50'], 1), vn(w0['warm_connection_body_mbit_s']['p50'], 1)
    D['BW_FRESH_END'], D['BW_WARM_END'] = vn(w1['fresh_connection_body_mbit_s']['p50'], 1), vn(w1['warm_connection_body_mbit_s']['p50'], 1)
    D['JIT'] = vn(w0['jitter_ms_mean_abs_successive'], 2)
    D['BDP'] = vn(b['n_star_curve']['bandwidth_delay_product_bytes'], 0)
    D['BDP_KIB'] = vn(b['n_star_curve']['bandwidth_delay_product_bytes'] / 1024, 0)
    e4 = b['e4']
    D['CELLS'], D['CONFIGS'], D['REQS'] = vn(e4['cells_written'], 0), vn(e4['configurations'], 0), vn(e4['requests_measured'], 0)
    D['ROUNDS'] = str(b['meta']['rounds'])
    D['ROUND_S'] = ' / '.join(vn(x['seconds'], 1) for x in b['rounds'])
    vb = b['comparisons']['vs_B0_batch']['keepalive']
    for lab, name in (('S2@k16', 'VB_S2'), ('S1H@k16', 'VB_S1H'), ('S2@k16+root_inline', 'VB_S2RI'), ('one-shot@k16', 'VB_OS')):
        D[name] = f"{vb[lab]['not_slower_by_median']}/{vb[lab]['stores']}"
        D[name + '_F'], D[name + '_S'] = str(vb[lab]['faster_ci_disjoint']), str(vb[lab]['slower_ci_disjoint'])
    lz = {(x['store'], x['strategy'], x['tls']): x for x in b['comparisons']['lazy_connect']}
    for st_, tag in (('itrust3-10', 'IT10'), ('conference3', 'CONF'), ('xacml_itrust3_40', 'IT40'), ('iam_identity_3_policies', 'IAM3')):
        x = lz[(st_, 'S2', 'cold')]
        D[f'LZ_{tag}_E'], D[f'LZ_{tag}_L'] = vn(x['eager_mean_ms'], 1), vn(x['lazy_mean_ms'], 1)
        D[f'LZ_{tag}_S'] = vn(x['mean_saving_ms'], 1)
        D[f'LZ_{tag}_CI'] = f"{vn(x['mean_saving_ci95_ms'][0], 1)}–{vn(x['mean_saving_ci95_ms'][1], 1)}"
        D[f'LZ_{tag}_P'] = pct(x['mean_saving_share'], 0)
        D[f'LZ_{tag}_Z'] = pct(x['zero_connection_share_lazy'], 0)
    pos = [x for x in b['comparisons']['lazy_connect'] if x['mean_saving_ci95_ms'][0] > 0]
    zero = [x for x in b['comparisons']['lazy_connect'] if x['zero_connection_share_lazy'] == 0]
    D['LZ_SIG'] = str(len(pos))
    D['LZ_TOTAL'] = str(len(b['comparisons']['lazy_connect']))
    D['LZ_ZERO_CI0'] = f"{sum(1 for x in zero if x['mean_saving_ci95_ms'][0] <= 0 <= x['mean_saving_ci95_ms'][1])}/{len(zero)}"
    tiers = {(x['store'], x['strategy']): x for x in b['comparisons']['tiers']}
    for st_, tag in (('iam_bundle', 'IB'), ('conference3', 'CONF'), ('itrust3-10', 'IT10'), ('xacml_itrust3_40', 'IT40'), ('cedar_photoapp', 'PH')):
        ka = tiers[(st_, 'S2')]['keepalive']
        for L in ('0', '1', '2'):
            D[f'T_{tag}_{L}'] = vn(ka[L]['mean_ms'], 1)
    savings = []
    for x in b['comparisons']['tiers']:
        if x['strategy'] == 'S2':
            ka = x['keepalive']
            savings += [ka['0']['mean_ms'] - ka['1']['mean_ms'], ka['1']['mean_ms'] - ka['2']['mean_ms']]
    D['T_SAVE_MED'] = vn(sorted(savings)[len(savings) // 2], 1)
    ti = b['tier_identity']
    D['TI_CHECKS'], D['TI_MIS'] = vn(ti['checks'], 0), vn(ti['mismatches'], 0)
    prof = ti['stores']['itrust3-10']['batch_level_profile']['S1H']
    D['TI_IT10_PROF'] = ' · '.join(vn(p, 2) for p in prof)
    D['TI_IT10_P0'], D['TI_IT10_P1'] = vn(prof[0], 2), vn(prof[1], 2)
    best = b['comparisons']['best_by_mean']
    D['HYB_BEST_KA'] = str(sum(1 for v in best['keepalive'].values() if v['label'].startswith('HYB')))
    D['HYB_BEST_COLD'] = str(sum(1 for v in best['cold'].values() if v['label'].startswith('HYB')))
    hy = {x['store']: x for x in b['comparisons']['hybrid']}
    for st_, tag in (('itrust3-10', 'IT10'), ('xacml_itrust3_40', 'IT40'), ('cedar_photoapp', 'PH'), ('iam_identity_3_policies', 'IAM3'), ('gpms', 'GP')):
        D[f'H_{tag}_OS'] = vn(hy[st_]['one-shot@k16+root_inline|keepalive']['mean_ms'], 1)
        D[f'H_{tag}_H2'] = vn(hy[st_]['HYB@k16+L2|keepalive']['mean_ms'], 1)
        D[f'H_{tag}_LOC'] = pct(hy[st_]['HYB@k16+L2|keepalive']['local_share'], 0)
        D[f'H_{tag}_OSC'] = vn(hy[st_]['one-shot@k16+root_inline|cold']['mean_ms'], 1)
        D[f'H_{tag}_H2C'] = vn(hy[st_]['HYB@k16+L2+lazy|cold']['mean_ms'], 1)
    D['H_IT10_X'] = vn(hy['itrust3-10']['one-shot@k16+root_inline|keepalive']['mean_ms'] / hy['itrust3-10']['HYB@k16+L2|keepalive']['mean_ms'], 1)
    e5 = b['e5']
    lt1 = [s for s, r_ in e5.items() if isinstance(r_['N_star']['one-shot@k16+root_inline'].get('N_star_gzip'), (int, float))
           and r_['N_star']['one-shot@k16+root_inline']['N_star_gzip'] < 1 or r_['N_star']['one-shot@k16+root_inline'].get('N_star_gzip') is None]
    D['E5_GZ_LT1'] = f'{len(lt1)}/{len(e5)}'
    D['E5_PULLGZ'] = ' · '.join(f"{sh(s)} {vn(r_['pull_gzip_total_ms_p50'], 0)}" for s, r_ in e5.items())
    D['E5_E1'] = ' · '.join(f"{sh(s)} {vn(b['epochs'][s]['1']['total_ms_p50'], 0)}" for s in e5)
    D['E5_NS_RAW_OS'] = ' · '.join(f"{sh(s)} {vn(r_['N_star']['one-shot@k16+root_inline'].get('N_star_raw'), 1)}" for s, r_ in e5.items())
    D['E5_NS_RAW_HYB'] = ' · '.join(f"{sh(s)} {vn(r_['N_star']['HYB@k16+L1'].get('N_star_raw'), 1)}" for s, r_ in e5.items())
    D['E5_IT10_PULLRAW'] = vn(e5['itrust3-10']['pull_raw_total_ms_p50'], 1)
    D['E5_IT40_PULLRAW'] = vn(e5['xacml_itrust3_40']['pull_raw_total_ms_p50'], 1)
    D['E5_CORPUS_PULLRAW'] = vn(e5['iam_corpus_1729_identities']['pull_raw_total_ms_p50'], 1)
    rs = {tuple(x['tls_bytes_in']): x for x in b['response_size_effect']['bins']}
    D['RS_SMALL'] = vn(rs[(0, 2000)]['median_ms'], 1)
    D['RS_8_12'] = vn(rs[(8000, 12000)]['median_ms'], 1)
    D['RS_20_28'] = vn(rs[(20000, 28000)]['median_ms'], 1)
    D['RS_20_28_P75'] = vn(rs[(20000, 28000)]['p75_ms'], 1)
    D['RS_28_40'] = vn(rs[(28000, 40000)]['median_ms'], 1) if (28000, 40000) in rs else '—'
    D['RS_N'] = vn(b['response_size_effect']['requests'], 0)
    me = b['n_star_curve']['model_vs_measured_relative_error']
    D['MODEL_ERR_MED'], D['MODEL_ERR_MAX'] = pct(me['median'], 1), pct(me['max'], 1)
    # ---- C
    ch = {x['readers']: x for x in c['runs'] if x['system'] == 'cert-hier' and x['period_ms'] == 1000}
    D['C_THR1'], D['C_THRMAX'] = vn(ch[1]['throughput_per_s'], 0), vn(c['saturation']['cert-hier']['u4_best_throughput'], 0)
    D['C_U3_THR1'] = vn(next(x['u3_throughput'] for x in c['u3_vs_u4'] if x['system'] == 'cert-hier' and x['readers'] == 1 and x['period_ms'] == 1000), 0)
    D['C_U3_MAX'] = vn(c['saturation']['cert-hier']['u3_best_throughput'], 0)
    D['C_U3_SAT'] = str(c['saturation']['cert-hier']['u3_saturates_at_readers'])
    D['C_SAT'] = str(c['saturation']['cert-hier']['u4_saturates_at_readers'])
    D['C_BEST_RATIO'] = vn(c['saturation']['cert-hier']['u4_best_over_u3_best'], 2)
    D['C_SMT_THR'], D['C_SMT_P50'] = vn(c['smt']['throughput_2_over_1'], 2), vn(c['smt']['p50_2_over_1'], 2)
    D['C_P50_RANGE'] = f"{vn(min(ch[r_]['latency_us']['p50'] for r_ in (2, 4, 8, 16, 32)), 1)}–{vn(max(ch[r_]['latency_us']['p50'] for r_ in (2, 4, 8, 16, 32)), 1)}"
    D['C_P99S'] = ' · '.join(vn(ch[r_]['latency_us']['p99'] / 1000, 1) for r_ in (2, 4, 8, 16, 32))
    D['C_WAITS'] = ' · '.join(vn(x['runnable_waiting_threads'], 1) for x in c['slice_fit'])
    D['C_WSHARE'] = ' · '.join(pct(x['wait_share_of_thread_time'], 0) for x in c['slice_fit'])
    D['C_SLICES'] = ' · '.join(vn(x['effective_slice_ms'], 1) for x in c['slice_fit'])
    D['C_BASE_SLICE'] = vn(c['topology']['base_slice_ns'] / 1e6, 1)
    D['C_GCMAX'] = vn(max((x['gc'] or {}).get('longest_ms', 0) for x in c['runs'] if x['system'] == 'cert-hier'), 1)
    D['C_GC16'], D['C_GC32'] = vn((ch[16]['gc'] or {}).get('longest_ms'), 1), vn((ch[32]['gc'] or {}).get('longest_ms'), 1)
    D['C_P99_16'], D['C_P99_32'] = vn(ch[16]['latency_us']['p99'] / 1000, 1), vn(ch[32]['latency_us']['p99'] / 1000, 1)
    D['C_STEAL'] = vn(c['steal_check']['max_steal_pct'], 3)
    D['C_RUNS'] = str(len(c['runs']))
    rw = [x for x in c['runs'] if x['system'] == 'balana-rwlock' and x['period_ms'] == 1000]
    D['C_RW_THR'] = f"{vn(min(x['throughput_per_s'] for x in rw), 0)}–{vn(max(x['throughput_per_s'] for x in rw), 0)}"
    D['C_RW_RELOAD'] = f"{vn(min(x['reload_ms_p50'] for x in rw), 0)}–{vn(max(x['reload_ms_p50'] for x in rw), 0)}"
    D['C_RW_MAX'] = f"{vn(min(x['latency_us']['max'] for x in rw) / 1000, 0)}–{vn(max(x['latency_us']['max'] for x in rw) / 1000, 0)}"
    sw = {x['readers']: x for x in c['runs'] if x['system'] == 'balana-swap' and x['period_ms'] == 1000}
    D['C_SW_RELOAD16'], D['C_SW_RELOAD32'] = vn(sw[16]['reload_ms_p50'] / 1000, 2), vn(sw[32]['reload_ms_p50'] / 1000, 2)
    D['C_SW_EP16'], D['C_SW_EP32'] = str(sw[16]['epochs_published']), str(sw[32]['epochs_published'])
    D['C_CH_PUB1'], D['C_CH_PUB32'] = vn(ch[1]['publish_ms_p50'], 1), vn(ch[32]['publish_ms_p50'], 1)
    D['C_CH_PUBCPU'] = f"{vn(min(x['publish_cpu_ms_mean'] for x in ch.values()), 1)}–{vn(max(x['publish_cpu_ms_mean'] for x in ch.values()), 1)}"
    vs2 = next(x for x in c['cert_vs_baselines'] if x['readers'] == 2 and x['period_ms'] == 1000 and x['baseline'] == 'balana-rwlock')
    D['C_VS_THR2'] = vn(vs2['throughput_ratio'], 1)
    D['C_CH_P99_2'], D['C_RW_P99_2'] = vn(ch[2]['latency_us']['p99'] / 1000, 2), vn(next(x for x in rw if x['readers'] == 2)['latency_us']['p99'] / 1000, 2)
    D['C_CH_P50_1'] = vn(ch[1]['latency_us']['p50'], 1)
    D['C_U3_P50_1'] = vn(next(x['u3_p50_us'] for x in c['u3_vs_u4'] if x['system'] == 'cert-hier' and x['readers'] == 1 and x['period_ms'] == 1000), 1)
    # ---- E9
    s9 = e['summary']
    D['E9_CGO'] = vn(s9['answer_c_over_go_same_xeon (>= 0.1 ms)']['median'], 2)
    D['E9_CGO_MIN'], D['E9_CGO_MAX'] = vn(s9['answer_c_over_go_same_xeon (>= 0.1 ms)']['min'], 2), vn(s9['answer_c_over_go_same_xeon (>= 0.1 ms)']['max'], 2)
    D['E9_CGO_N'] = str(s9['answer_c_over_go_same_xeon (>= 0.1 ms)']['n'])
    D['E9_CX'] = vn(s9['answer_c_xeon_over_go_i5 (>= 0.1 ms)']['median'], 2)
    D['E9_CX_MIN'], D['E9_CX_MAX'] = vn(s9['answer_c_xeon_over_go_i5 (>= 0.1 ms)']['min'], 2), vn(s9['answer_c_xeon_over_go_i5 (>= 0.1 ms)']['max'], 2)
    D['E9_GOX'] = vn(s9['answer_go_xeon_over_go_i5_time (>= 0.1 ms)']['median'], 2)
    D['E9_512A'] = vn(s9['answer_avx512_over_avx2 (>= 0.1 ms)']['median'], 2)
    D['E9_512A_MIN'], D['E9_512A_MAX'] = vn(s9['answer_avx512_over_avx2 (>= 0.1 ms)']['min'], 2), vn(s9['answer_avx512_over_avx2 (>= 0.1 ms)']['max'], 2)
    D['E9_512H'] = vn(s9['hint_avx512_over_avx2']['median'], 2)
    D['E9_HINT_CGO'] = vn(s9['hint_c_over_go_same_xeon']['median'], 2)
    D['E9_HINT_CX'] = vn(s9['hint_c_xeon_over_go_i5']['median'], 2)
    bv = e['binary_vector_width']
    D['E9_ZMM'], D['E9_YMM'], D['E9_ZMM512'] = str(bv['zmm_cgo']), vn(bv['ymm_cgo'], 0), vn(bv['zmm_cgo512'], 0)
    D['E9_ZMM_MV512'] = vn(bv['zmm_matvec_cgo512'], 0)
    D['E9_SHAPES'] = f"{e['shapes_measured']}/{e['shapes_total']}"
    pb = e['meta']['build_and_tests']
    D['E9_TESTS_S'], D['E9_BUILD_S'] = vn(pb['tests_seconds'], 1), vn(pb['build_seconds'], 1)
    tb = {x['id']: x for x in e['table']}
    c2 = tb['iam_corpus_1729@k2']
    D['E9_C2_ANS'], D['E9_C2_ANS_U3'] = vn(c2['u4_c_answer_ms_gomaxprocs1'], 1), vn(c2['u3_go_answer_ms_gomaxprocs1'], 1)
    D['E9_C2_REQ'], D['E9_C2_REQ_U3'] = vn(c2['u4_c_request_server_ms'], 0), vn(c2['u3_go_request_server_ms'], 0)
    D['E9_C2_WALL'], D['E9_C2_WALL_U3'] = vn(c2['u4_c_hint_wall_s'], 1), vn(c2['u3_go_hint_wall_s'], 1)
    D['E9_C2_RSS'] = vn(e['memory']['default_corpus2']['peak_rss_mib'], 0)
    D['E9_C2_SWAP'] = vn(e['memory']['default_corpus2']['max_swap_mib'], 0)
    D['E9_G1C2_SWAP'] = vn(e['memory']['g1_corpus2']['max_swap_mib'], 0)
    D['E9_C2_MEMB'] = vn(next(x for x in e['meta']['runs'] if x.get('tag') == 'default_corpus2')['mem_available_kb_before'], 0)
    D['E9_HINT_RATE_C'] = vn(tb['itrust3-10@k16']['u4_c_hint_mult_adds_per_s_one_thread'] / 1e9, 2)
    D['E9_HINT_RATE_GOX'] = vn(tb['itrust3-10@k16']['u4_purego_hint_mult_adds_per_s'] / 1e9, 2)
    D['E9_HINT_RATE_GOI5'] = vn(tb['itrust3-10@k16']['u3_go_hint_mult_adds_per_s_one_thread'] / 1e9, 2)
    D['E9_CRLF'] = f"{e['upstream_sources_crlf']['with_crlf']}/{e['upstream_sources_crlf']['go_files']}"
    return D


def main():
    rep = load(RES / 'u4_test_report.json')
    if not rep.get('pass') or rep.get('offline'):
        raise SystemExit('the last full test run did not pass (or ran offline): run test_u4_all.py first')
    a, b, c, e = (load(RES / f) for f in ('u4_scenario_a_cross_platform.json', 'u4_scenario_b_wan_tls_e4_e5.json',
                                         'u4_scenario_c_linux_concurrency.json', 'u4_e9_simplepir_cgo_linux.json'))
    w, pre = load(WORK / 'window.json'), load(WORK / 'prewindow.json')
    vals = {}
    sa, bits = tables_a(a)
    vals['TABLE_A_SPEED'], vals['TABLE_A_BITS'] = sa, bits
    for k, v in tables_b(b).items():
        vals['TABLE_B_' + k.upper()] = v
    for k, v in tables_c(c).items():
        vals['TABLE_C_' + k.upper()] = v
    vals['TABLE_E9'] = tables_e9(e)
    vals.update(derived(a, b, c, e, w, pre, rep, load(WORK / 'post_window_check.json')))
    vals['TABLE_TESTS'] = table(['Mã', 'Nội dung', 'Kết quả', 'Số phép kiểm', 'Giây'],
                                [[t['code'], t['name'], 'PASS' if t['pass'] else 'FAIL', vn(t['checks'], 0), vn(t['seconds'], 1)] for t in rep['tests']]
                                + [['**Tổng**', '', f"**{sum(1 for t in rep['tests'] if t['pass'])}/{len(rep['tests'])}**", f"**{vn(rep['checks'], 0)}**", '']])
    # scalar placeholders: flattened JSON paths {{a.x.y}} / {{b...}} / {{c...}} / {{e...}} / {{w...}} / {{pre...}} / {{rep...}}
    roots = {'a': a, 'b': b, 'c': c, 'e': e, 'w': w, 'pre': pre, 'rep': rep}
    text = TMPL.read_text(encoding='utf-8')

    def resolve(m):
        expr = m.group(1).strip()
        fmt = None
        if '|' in expr:
            expr, fmt = expr.split('|', 1)
        if expr in vals:
            return vals[expr]
        parts = expr.split('.')
        obj = roots.get(parts[0])
        for p in parts[1:]:
            if isinstance(obj, list):
                obj = obj[int(p)]
            elif isinstance(obj, dict):
                obj = obj.get(p, obj.get(int(p)) if p.isdigit() else None) if p not in obj else obj[p]
            else:
                obj = None
        if obj is None:
            raise KeyError('placeholder without a value: ' + m.group(1))
        if fmt is None:
            return vn(obj, 0) if isinstance(obj, int) and not isinstance(obj, bool) else (vn(obj, 2) if isinstance(obj, float) else str(obj))
        kind, _, d = fmt.partition(':')
        d = int(d or 1)
        if kind == 'pct':
            return pct(obj, d)
        if kind == 'k':
            return vn(obj / 1000, d)
        if kind == 'g':
            return vn(obj / 1e9, d)
        if kind == 'mib':
            return vn(obj / 2 ** 20, d)
        if kind == 'kib2gib':
            return vn(obj / 2 ** 20, d)
        if kind == 'raw':
            return str(obj)
        if kind == 'short':
            return str(obj)[:d]
        return vn(obj, d)
    out = re.sub(r'\{\{([^}]+)\}\}', resolve, text)
    out = out.replace('@@BUILT@@', time.strftime('%d/%m/%Y %H:%M'))
    OUT.write_text(out, encoding='utf-8', newline='\n')
    print('written', OUT.name, len(out), 'characters')


if __name__ == '__main__':
    main()
