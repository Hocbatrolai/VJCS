import sys; sys.dont_write_bytecode = True
r"""U4 analysis: the four result files from the raw outputs (VM out/ and logs/, the Windows client files).

    python -I -B -X utf8 analyze_u4.py            all four
    python -I -B -X utf8 analyze_u4.py a|b|c|e9   one of them

Inputs (all under 04_u4_azure/work): vm_out/bundle/{out,logs} (pulled from the VM), vm_b/ (Scenario B client
files), azure_bundle/out_win/bench_frames_windows.jsonl, windows_scenario_a.json, tiers_offline.json,
e5/balana_load_*.json, prewindow.json, window.json.  U3 results are read (never written) for comparison.
Statistics: medians with percentile-bootstrap 95% CIs (4,000 resamples, fixed seed), ECDF quantiles
(inverted CDF), means for per-request costs (N requests cost N times the mean).
"""
import csv
import json
import math
import re
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
WORK = HERE / 'work'
RES = HERE / 'results'
VMO = WORK / 'vm_out' / 'bundle'
VMB = WORK / 'vm_b'
U3R = PROJECT / '03_u3_systems' / 'results'
U3W = PROJECT / '03_u3_systems' / 'work'
NBOOT = 4000
STORES11 = ['kmarket-hier', 'conference3', 'continue-a', 'gpms', 'itrust3-10', 'iam_identity_3_policies', 'iam_bundle',
            'iam_corpus_1729_identities', 'cedar_photoapp', 'uci_asof_first_150000_events', 'xacml_itrust3_40']
BASE8 = ['B0-batch@k16', 'S0@k2', 'S1H@k16', 'S2@k16', 'S1H@k16+root_inline', 'S2@k16+root_inline', 'one-shot@k16', 'one-shot@k16+root_inline']
E5 = ['itrust3-10', 'xacml_itrust3_40', 'gpms', 'continue-a', 'iam_bundle', 'iam_corpus_1729_identities']
E5_POLICY = {'itrust3-10': 'itrust3-10', 'xacml_itrust3_40': 'xacml_itrust3_40', 'gpms': 'gpms', 'continue-a': 'continue-a'}


def load(p):
    return json.loads(Path(p).read_text(encoding='utf-8'))


def jl(p):
    p = Path(p)
    return [json.loads(x) for x in p.read_text(encoding='utf-8').splitlines() if x.strip()] if p.exists() else []


def dump(p, obj):
    Path(p).write_text(json.dumps(obj, indent=1, ensure_ascii=False), encoding='utf-8')


def r(x, k=3):
    return None if x is None else round(float(x), k)


def rng():
    return np.random.default_rng(20261213)


def boot(x, fn, seed_rng):
    x = np.asarray(x, float)
    if len(x) < 2:
        return [r(fn(x)), r(fn(x))]
    idx = seed_rng.integers(0, len(x), size=(NBOOT, len(x)))
    s = fn(x[idx], axis=1)
    return [r(np.percentile(s, 2.5)), r(np.percentile(s, 97.5))]


def ecdf(x):
    x = np.asarray(x, float)
    return {f'p{q}': r(np.percentile(x, q, method='inverted_cdf')) for q in (1, 5, 10, 25, 50, 75, 90, 95, 99)}


def summary_ms(us, seed_rng):
    x = np.asarray(us, float) / 1000.0
    return {'n': int(len(x)), 'median_ms': r(np.median(x)), 'median_ci95_ms': boot(x, np.median, seed_rng), 'mean_ms': r(x.mean()),
            'mean_ci95_ms': boot(x, np.mean, seed_rng), 'min_ms': r(x.min()), 'max_ms': r(x.max()), 'ecdf_ms': ecdf(x)}


def base_store(cell_store):
    return re.sub(r'_k(2|16)$', '', cell_store)


# ====================================================================== A
def part_a():
    res = {'meta': {'experiment': 'U4.1 Scenario A: bit-for-bit Windows 11 == Ubuntu 24.04, and verifier speed on identical frames',
                    'built': time.strftime('%Y-%m-%d %H:%M:%S')}}
    pre = load(WORK / 'prewindow.json')
    win = load(WORK / 'window.json') if (WORK / 'window.json').exists() else {}
    vm = pre['vm_info']
    res['machines'] = {
        'windows': {'cpu': '13th Gen Intel(R) Core(TM) i5-13450HX (10 cores, 16 logical CPUs, hybrid P+E)', 'os': 'Windows 11 Home 10.0.26300',
                    'java': load(WORK / 'windows_scenario_a.json')['java'], 'rustc': load(WORK / 'windows_scenario_a.json')['rustc']},
        'linux': {'cpu': vm['cpu_model'], 'nproc': vm['nproc'], 'threads_per_core': vm.get('threads_per_core'), 'kernel': vm['uname'],
                  'java': vm['java'], 'rustc': vm['rustc'], 'gcc': vm['gcc'], 'go': vm['go'], 'avx_flags': vm['flags_avx'].split(),
                  'mem_total_kb': vm['mem_total_kb'], 'clocksource': vm.get('clocksource'),
                  'mem_available_kb_clean_lab': (win.get('vm_info_clean') or {}).get('mem_available_kb')}}
    la = load(VMO / 'out' / 'scenario_a.json')
    wa = load(WORK / 'windows_scenario_a.json')
    exp = '45e9ebf6423bf509323254e392ffcb91d45cfc4ceb8cb2033293be35a0b39223'
    setup = load(VMO / 'out' / 'setup.json') if (VMO / 'out' / 'setup.json').exists() else {}
    res['bit_for_bit'] = {
        'expected_verdict_sha256_from_windows_record': exp,
        'linux': {'sha256sums_ok': bool(la['sha256sums_ok']), 'java_sha256': la['java_sha256'], 'rust_sha256': la['rust_sha256'],
                  'java_lines': la['java_lines'], 'rust_lines': la['rust_lines'], 'java_identical': bool(la['java_identical']),
                  'rust_identical': bool(la['rust_identical']),
                  'accepted_lines': sum(1 for x in (VMO / 'out' / 'a_java.txt').read_text(encoding='utf-8').splitlines() if x.startswith('0')),
                  'accepted_rule': 'verdict lines starting with 0 (as U3 counted for BUNDLE_INFO)', 'stores': la['stores'],
                  'prover_lines': la['prover_lines'], 'prover_mismatches': la['prover_mismatches'], 'seconds': la['seconds'],
                  'rustc_seconds': setup.get('rustc_seconds'), 'run_under': 'nice 19, /opt/tutorhub running (correctness only)'},
        'windows_today': {'java_sha256': wa['java_sha256'], 'rust_sha256': wa['rust_sha256'], 'java_lines': wa['java_lines'],
                          'java_identical': wa['java_identical'], 'rust_identical': wa['rust_identical'], 'stores': wa['stores'],
                          'prover_lines': wa['prover_lines'], 'prover_mismatches': len(wa['prover_mismatches']), 'seconds': wa['seconds']},
    }
    bb = res['bit_for_bit']
    bb['all_equal'] = (bb['linux']['java_sha256'] == exp and bb['linux']['rust_sha256'] == exp and bb['windows_today']['java_sha256'] == exp
                       and bb['windows_today']['rust_sha256'] == exp and bb['linux']['prover_mismatches'] == 0
                       and bb['windows_today']['prover_mismatches'] == 0 and bb['linux']['sha256sums_ok'])
    bb['strategies'] = ['S0', 'S1', 'S1D', 'S2', 'B0']
    # ---- speed on identical frames
    idx = load(WORK / 'azure_bundle' / 'frames' / 'frames_index.json')

    def bench(path):
        out = {}
        for d in jl(path):
            rr = d['result']
            out[(d['file'], rr['impl'])] = rr
        return out
    bw, bl = bench(WORK / 'azure_bundle' / 'out_win' / 'bench_frames_windows.jsonl'), bench(VMO / 'out' / 'bench_frames_linux.jsonl')
    rows = []
    for f, meta in idx.items():
        row = {'frames': f, 'certificates': meta['certificates'], 'full_checks': meta['full_checks'],
               'mean_certificate_bytes': meta['mean_certificate_bytes'], 'bundle_bytes': meta['bundle_bytes']}
        for mach, b in (('windows', bw), ('linux', bl)):
            for impl in ('java', 'rust'):
                x = b.get((f, impl))
                if not x:
                    continue
                c, fu, bu = x['cached_ns'], x['full_ns'], x['bundle_ns']
                row[f'{mach}_{impl}'] = {'errors': x['errors'], 'cached_p50_us': r(c['p50'] / 1e3, 1), 'cached_p95_us': r(c['p95'] / 1e3, 1),
                                         'cached_p99_us': r(c['p99'] / 1e3, 1), 'cached_mean_us': r(c['mean'] / 1e3, 1), 'cached_n': c['n'],
                                         'full_p50_us': r(fu['p50'] / 1e3, 1), 'full_p99_us': r(fu['p99'] / 1e3, 1),
                                         'bundle_p50_us': r(bu['p50'] / 1e3, 1), 'full_n': fu['n']}
        for impl in ('java', 'rust'):
            w, lx = row.get(f'windows_{impl}'), row.get(f'linux_{impl}')
            if w and lx:
                row[f'{impl}_linux_over_windows_cached_p50'] = r(lx['cached_p50_us'] / w['cached_p50_us'], 2)
                row[f'{impl}_linux_over_windows_full_p50'] = r(lx['full_p50_us'] / w['full_p50_us'], 2)
        for mach in ('windows', 'linux'):
            j, ru = row.get(f'{mach}_java'), row.get(f'{mach}_rust')
            if j and ru:
                row[f'{mach}_rust_over_java_cached_p50'] = r(ru['cached_p50_us'] / j['cached_p50_us'], 2)
                row[f'{mach}_java_over_rust_full_p50'] = r(j['full_p50_us'] / ru['full_p50_us'], 2)
        rows.append(row)
    res['speed'] = {'method': 'one JVM per frames file; Java: 30 warm-up passes, 15 timed passes; Rust: 1 warm-up, 15 timed; '
                              'identical frames on both machines (U4Net frames: S1H certificates of 150 requests, 40 full checks)',
                    'clean_lab_linux': True, 'rows': rows}
    errs = sum(v.get('errors', 0) for row in rows for k, v in row.items() if isinstance(v, dict))
    res['speed']['verification_errors'] = errs

    def med(key):
        xs = [row[key] for row in rows if row.get(key) is not None]
        return {'median': r(np.median(xs), 2), 'min': r(min(xs), 2), 'max': r(max(xs), 2), 'n': len(xs)} if xs else None
    res['speed']['summary'] = {k: med(k) for k in ('java_linux_over_windows_cached_p50', 'rust_linux_over_windows_cached_p50',
                                                     'java_linux_over_windows_full_p50', 'rust_linux_over_windows_full_p50',
                                                     'windows_rust_over_java_cached_p50', 'linux_rust_over_java_cached_p50',
                                                     'windows_java_over_rust_full_p50', 'linux_java_over_rust_full_p50')}
    # U3's table (same machine as today's Windows run, other certificates): reproducibility of the Windows numbers
    try:
        u3 = load(U3R / 'u3_verifiers_and_transparency.json')['timing']
        mp = {'kmarket-hier_k16': 'kmarket-hier@k16/first', 'conference3_k16': 'conference3@k16', 'itrust3-10_k16': 'itrust3-10@k16',
              'continue-a_k16': 'continue-a@k16', 'continue-a_k16_ri': 'continue-a@k16 [root_inline]', 'gpms_k16': 'gpms@k16/first',
              'iam_identity_3_policies_k16': 'iam_identity_3_policies', 'iam_bundle_k16': 'iam_bundle', 'iam_bundle_k16_ri': 'iam_bundle [root_inline]',
              'iam_corpus_1729_identities_k16': 'iam_corpus_1729_identities', 'cedar_photoapp_k16': 'cedar_photoapp',
              'cedar_tax_preparer_k16': 'cedar_tax_preparer', 'cedar_streaming_service_k16': 'cedar_streaming_service',
              'uci_asof_first_150000_events_k16': 'uci_asof_first_150000_events',
              'uci_asof_first_150000_events_k16_ri': 'uci_asof_first_150000_events [root_inline]', 'xacml_itrust3_40_k16': 'xacml_itrust3_40'}
        rep = []
        for row in rows:
            u = u3.get(mp.get(row['frames'], ''))
            if u and row.get('windows_java'):
                rep.append({'frames': row['frames'], 'u3_java_cached_p50_us': u['java']['cached_epoch_us']['p50'],
                            'u4_windows_java_cached_p50_us': row['windows_java']['cached_p50_us'],
                            'u3_rust_cached_p50_us': u['rust']['cached_epoch_us']['p50'], 'u4_windows_rust_cached_p50_us': row['windows_rust']['cached_p50_us'],
                            'u3_java_full_p50_us': u['java']['full_with_transparency_us']['p50'], 'u4_windows_java_full_p50_us': row['windows_java']['full_p50_us']})
        res['speed']['u3_reproduction_windows'] = rep
    except Exception as e:  # noqa: BLE001
        res['speed']['u3_reproduction_windows'] = {'error': repr(e)}
    res['pass'] = bool(bb['all_equal'] and errs == 0 and len(rows) == len(idx))
    dump(RES / 'u4_scenario_a_cross_platform.json', res)
    print('A:', 'PASS' if res['pass'] else 'FAIL', '| speed rows', len(rows), '| summary', res['speed']['summary'].get('java_linux_over_windows_cached_p50'))
    return res


# ====================================================================== B
def wan_summary(path):
    if not Path(path).exists():
        return None
    w = load(path)
    keep = ('tcp_connect_ms', 'tls_cold_handshake_ms', 'tls_cold_handshake_bytes_in', 'tls_resumed_handshake_ms', 'tls_resumed_handshake_bytes_in',
            'tls_resumed_small_handshakes', 'https_ping_rtt_ms', 'jitter_ms_mean_abs_successive', 'rtt_stdev_ms', 'throughput_file',
            'throughput_file_bytes', 'fresh_connection_total_ms', 'fresh_connection_body_mbit_s', 'warm_connection_total_ms',
            'warm_connection_body_mbit_s', 'java')
    out = {k: w.get(k) for k in keep}
    x = np.asarray(w['https_ping_rtt_ms_raw'])
    out['https_ping_rtt_median_ci95_ms'] = boot(x, np.median, rng())
    out['tcp_connect_median_ci95_ms'] = boot(np.asarray(w['tcp_connect_ms_raw']), np.median, rng())
    return out


def part_b():
    pre = load(WORK / 'prewindow.json')
    win = load(WORK / 'window.json')
    bmeta = win.get('b', {})
    res = {'meta': {'experiment': 'U4.2 Scenario B: E4 / E5 over the real Internet, TLS 1.3, Windows 11 (Viet Nam) -> Azure East Asia (Hong Kong)',
                    'built': time.strftime('%Y-%m-%d %H:%M:%S'), 'server': 'U3Net (unchanged, u3.jar) on the VM, port 8443, all 26 stores, -Xmx2400m',
                    'client': 'U4Net (u4.jar over u3.jar) on Windows 11, Java ' + str((wan_summary(VMB / 'wan_start.json') or {}).get('java')),
                    'client_network': 'Wi-Fi 6 (Realtek RTL8852BE) with Cloudflare WARP connected: the route to 20.0.0.0/6 goes through the '
                                      'WARP tunnel interface, so packets cross Cloudflare\'s network before Azure (recorded, not changed)',
                    'rounds': len(bmeta.get('rounds', [])), 'threads': bmeta.get('threads'), 'requests_per_cell_per_round': bmeta.get('requests'),
                    'warm_up_per_cell': bmeta.get('warm'), 'pin_prefix': (bmeta.get('pin') or '')[:16],
                    'statistics': 'per configuration: requests of all rounds pooled; median with percentile-bootstrap 95% CI (4,000 resamples); '
                                  'ECDF quantiles; per-round medians; per-request costs as means for N*',
                    'tls': 'TLS 1.3 only (JSSE); cold = new SSLContext per request (empty session cache); resumed = shared context (PSK '
                           'resumption); keepalive = one connection per cell. 0-RTT early data: not available in JSSE (not measured).'},
           'rounds': bmeta.get('rounds')}
    res['wan'] = {'start': wan_summary(VMB / 'wan_start.json'), 'end': wan_summary(VMB / 'wan_end.json'),
                  'smoke_before_window': {k: (pre.get('smoke_b', {}).get('wan') or {}).get(k) for k in ('tcp_connect_ms', 'https_ping_rtt_ms')}}
    rtt = res['wan']['start']['https_ping_rtt_ms']['p50'] if res['wan']['start'] else None
    # ---------------- E4 cells
    rows = []
    for rnd in range(1, 4):
        for d in jl(VMB / f'e4_round{rnd}.jsonl'):
            d['round'] = rnd
            rows.append(d)
    errors = [d for d in rows if 'error' in d]
    good = [d for d in rows if 'error' not in d]
    groups = {}
    for d in good:
        key = (base_store(d['store']), d['label'], d['tls'], d['connect'], d['tiers'])
        groups.setdefault(key, []).append(d)
    cells = []
    sr = rng()
    for key in sorted(groups):
        ds = sorted(groups[key], key=lambda x: x['round'])
        lat = np.concatenate([np.asarray(d['per_request']['latency_us'], float) for d in ds])
        rts = np.concatenate([np.asarray(d['per_request']['round_trips'], float) for d in ds])
        con = np.concatenate([np.asarray(d['per_request']['connections'], float) for d in ds])
        loc = np.concatenate([np.asarray(d['per_request']['local'], float) for d in ds])
        win_ = np.concatenate([np.asarray(d['per_request']['wire_in'], float) for d in ds])
        s = summary_ms(lat, sr)
        cells.append({'store': key[0], 'label': key[1], 'tls': key[2], 'connect': key[3], 'tiers': key[4], 'strategy': ds[0]['strategy'],
                      'rounds': [d['round'] for d in ds], 'latency': s,
                      'per_round_median_ms': [r(np.median(np.asarray(d['per_request']['latency_us'], float) / 1000)) for d in ds],
                      'per_round_mean_ms': [r(np.mean(np.asarray(d['per_request']['latency_us'], float) / 1000)) for d in ds],
                      'round_trips_mean': r(rts.mean(), 3), 'zero_round_trip_share': r((rts == 0).mean(), 3), 'connections_per_request': r(con.mean(), 3),
                      'zero_connection_share': r((con == 0).mean(), 3), 'local_share': r(loc.mean(), 3), 'wire_bytes_in_mean': r(win_.mean(), 1),
                      'wrong': sum(d['wrong'] for d in ds), 'failed': sum(d['failed'] for d in ds), 'cert_rejected': sum(d['cert_rejected'] for d in ds),
                      'handshake_bytes_in_mean': r(np.mean([d['handshake_bytes_in'] for d in ds]), 1),
                      'pages_mean': r(np.mean([d['pages'] for d in ds]), 3), 'net_pages_mean': r(np.mean([d['net_pages'] for d in ds]), 3),
                      'epoch_in_cell_median': {k: r(np.median([d['epoch'][k] for d in ds]), 1) for k in ('connect_us', 'bundle_us', 'tiers_us', 'bundle_bytes', 'tier_bytes')},
                      'per_request_latency_us_by_round': [d['per_request']['latency_us'] for d in ds],
                      'per_request_connections_by_round': [d['per_request']['connections'] for d in ds]})
    res['e4'] = {'cells_written': len(rows), 'cell_errors': len(errors), 'error_examples': errors[:5],
                 'configurations': len(cells), 'requests_measured': int(sum(c['latency']['n'] for c in cells)),
                 'wrong_decisions': sum(c['wrong'] for c in cells), 'failed': sum(c['failed'] for c in cells),
                 'certificates_rejected': sum(c['cert_rejected'] for c in cells), 'cells': cells}
    look = {(c['store'], c['label'], c['tls']): c for c in cells}

    def get(st, label, tls):
        return look.get((st, label, tls))
    # ---------------- comparisons
    comp = {}
    # (1) strategy <= B0-batch by median, with the CI rule
    cnt = {}
    for tls in ('cold', 'resumed', 'keepalive'):
        row = {}
        for lab in BASE8[1:]:
            le = sig_faster = sig_slower = tot = 0
            for st in STORES11:
                a, b = get(st, lab, tls), get(st, 'B0-batch@k16', tls)
                if not a or not b:
                    continue
                tot += 1
                le += a['latency']['median_ms'] <= b['latency']['median_ms']
                sig_faster += a['latency']['median_ci95_ms'][1] < b['latency']['median_ci95_ms'][0]
                sig_slower += a['latency']['median_ci95_ms'][0] > b['latency']['median_ci95_ms'][1]
            row[lab] = {'not_slower_by_median': le, 'faster_ci_disjoint': sig_faster, 'slower_ci_disjoint': sig_slower, 'stores': tot}
        cnt[tls] = row
    comp['vs_B0_batch'] = cnt
    # (2) lazy connect against eager (same request sequence: paired)
    lazy = []
    for st in STORES11:
        for strat in ('S1H', 'S2'):
            for tls in ('cold', 'resumed'):
                e, l = get(st, f'{strat}@k16+root_inline', tls), get(st, f'{strat}@k16+root_inline+lazy', tls)
                if not e or not l:
                    continue
                pe = np.concatenate([np.asarray(x, float) for x in e['per_request_latency_us_by_round']]) / 1000
                pl = np.concatenate([np.asarray(x, float) for x in l['per_request_latency_us_by_round']]) / 1000
                n = min(len(pe), len(pl))
                diff = pe[:n] - pl[:n]
                lazy.append({'store': st, 'strategy': strat, 'tls': tls, 'eager_median_ms': e['latency']['median_ms'], 'lazy_median_ms': l['latency']['median_ms'],
                             'eager_mean_ms': e['latency']['mean_ms'], 'lazy_mean_ms': l['latency']['mean_ms'],
                             'mean_saving_ms': r(diff.mean()), 'mean_saving_ci95_ms': boot(diff, np.mean, sr),
                             'mean_saving_share': r(diff.mean() / max(1e-9, pe[:n].mean()), 3), 'zero_connection_share_lazy': l['zero_connection_share'],
                             'connections_per_request_eager': e['connections_per_request'], 'connections_per_request_lazy': l['connections_per_request'],
                             'paired_requests': int(n)})
    comp['lazy_connect'] = lazy
    # (3) tiers L = 0, 1, 2 for S2 and S1H (keep-alive and cold), and HYB
    tiers = []
    for st in STORES11:
        for strat in ('S2', 'S1H'):
            ka = {0: get(st, f'{strat}@k16', 'keepalive'), 1: get(st, f'{strat}@k16+root_inline', 'keepalive'), 2: get(st, f'{strat}@k16+L2', 'keepalive')}
            co = {0: get(st, f'{strat}@k16', 'cold'), 1: get(st, f'{strat}@k16+root_inline+lazy', 'cold'), 2: get(st, f'{strat}@k16+L2+lazy', 'cold')}
            tiers.append({'store': st, 'strategy': strat,
                          'keepalive': {L: ({'mean_ms': c['latency']['mean_ms'], 'median_ms': c['latency']['median_ms'], 'round_trips': c['round_trips_mean'],
                                             'zero_rt_share': c['zero_round_trip_share']} if c else None) for L, c in ka.items()},
                          'cold_lazy': {L: ({'mean_ms': c['latency']['mean_ms'], 'median_ms': c['latency']['median_ms'], 'round_trips': c['round_trips_mean'],
                                             'zero_connection_share': c['zero_connection_share']} if c else None) for L, c in co.items()}})
    comp['tiers'] = tiers
    hyb = []
    for st in STORES11:
        row = {'store': st}
        for lab, tls in (('one-shot@k16+root_inline', 'keepalive'), ('S2@k16+root_inline', 'keepalive'), ('HYB@k16+L1', 'keepalive'),
                         ('HYB@k16+L2', 'keepalive'), ('one-shot@k16+root_inline', 'cold'), ('HYB@k16+L1+lazy', 'cold'), ('HYB@k16+L2+lazy', 'cold'),
                         ('S2@k16+root_inline+lazy', 'cold')):
            c = get(st, lab, tls)
            if c:
                row[f'{lab}|{tls}'] = {'mean_ms': c['latency']['mean_ms'], 'median_ms': c['latency']['median_ms'], 'local_share': c['local_share'],
                                       'round_trips': c['round_trips_mean'], 'zero_connection_share': c['zero_connection_share']}
        hyb.append(row)
    comp['hybrid'] = hyb
    # best configuration per store and TLS mode by mean latency (all labels)
    best = {}
    for tls in ('keepalive', 'cold'):
        b = {}
        for st in STORES11:
            cand = [c for c in cells if c['store'] == st and c['tls'] == tls]
            if cand:
                c = min(cand, key=lambda x: x['latency']['mean_ms'])
                b[st] = {'label': c['label'], 'connect': c['connect'], 'mean_ms': c['latency']['mean_ms'], 'median_ms': c['latency']['median_ms']}
        best[tls] = b
    comp['best_by_mean'] = best
    res['comparisons'] = comp
    # offline prediction of the zero-packet share against the measurement
    off = load(WORK / 'tiers_offline.json')
    zp = []
    for st in STORES11:
        o = off.get(st + '_k16')
        if not o:
            continue
        byL = {x['L']: x for x in o['by_L']}
        for L, lab in ((1, 'S2@k16+root_inline+lazy'), (2, 'S2@k16+L2+lazy')):
            c = get(st, lab, 'cold')
            if c and L in byL:
                zp.append({'store': st, 'L': L, 'predicted_zero_rt_share_S2': byL[L]['S2_zero_rt_share'], 'measured_zero_connection_share': c['zero_connection_share'],
                           'measured_n': c['latency']['n']})
    res['zero_packet_decisions'] = zp
    # bytes are not free on the real path: one-shot keep-alive latency by response size (TLS bytes in), all stores and rounds
    ws, ls = [], []
    for d in good:
        if d['strategy'] == 'ONESHOT' and d['tls'] == 'keepalive':
            ws += d['per_request']['wire_in']
            ls += [x / 1000 for x in d['per_request']['latency_us']]
    ws, ls = np.asarray(ws, float), np.asarray(ls, float)
    bins = []
    for lo_, hi_ in ((0, 2000), (2000, 4000), (4000, 8000), (8000, 12000), (12000, 16000), (16000, 20000), (20000, 28000), (28000, 40000), (40000, 60000)):
        m = (ws >= lo_) & (ws < hi_)
        if m.sum():
            bins.append({'tls_bytes_in': [lo_, hi_], 'n': int(m.sum()), 'median_ms': r(np.median(ls[m])), 'p25_ms': r(np.percentile(ls[m], 25)),
                         'p75_ms': r(np.percentile(ls[m], 75)), 'p90_ms': r(np.percentile(ls[m], 90))})
    res['response_size_effect'] = {'what': 'one-shot over keep-alive connections, every request of every store and round, binned by TLS bytes received',
                                   'requests': int(len(ws)), 'bins': bins}
    # the tier identity (exhaustive, offline): round trips with L tiers inlined = batches whose deepest page is at level >= L
    ti = {st: {'depth': off[st + '_k16']['depth'], 'checks': off[st + '_k16']['tier_identity']['checks'],
               'mismatches': off[st + '_k16']['tier_identity']['mismatches'],
               'batch_level_profile': off[st + '_k16']['tier_identity']['batch_level_profile'],
               'level_bytes': [lv['bytes'] for lv in off[st + '_k16']['levels']], 'level_pages': [lv['pages'] for lv in off[st + '_k16']['levels']]}
          for st in STORES11 if st + '_k16' in off and 'tier_identity' in off[st + '_k16']}
    res['tier_identity'] = {'statement': 'A cached page passes the same hash check and feeds the same Select / frontier logic as a fetched one, so the '
                                         'batches a strategy opens do not depend on L; with the first L levels inlined (L >= 1) the network round trips '
                                         'of a request are exactly its batches whose deepest page is at level >= L, and all its batches at L = 0. Hence '
                                         'rt(L) - rt(L+1) = profile(L), the mean number of batches whose deepest page is at level L.',
                            'checks': sum(v['checks'] for v in ti.values()), 'mismatches': sum(v['mismatches'] for v in ti.values()), 'stores': ti}
    # marginal break-even of each tier from the identity and the measured path: inline level l when
    # N x RTT x profile(l) > bytes(l) / throughput  (one more batch at epoch time costs one RTT as well)
    if rtt and res['wan']['start']:
        bwf = res['wan']['start']['fresh_connection_body_mbit_s']['p50']
        marg = {}
        for st, v in ti.items():
            rows_ = []
            for lvl in range(1, v['depth'] + 1):
                prof = v['batch_level_profile']['S2'][lvl]
                cost = rtt + v['level_bytes'][lvl] * 8 / (bwf * 1e3)
                save = rtt * prof
                rows_.append({'level': lvl, 'level_bytes': v['level_bytes'][lvl], 'S2_profile': r(prof, 4), 'epoch_cost_ms': r(cost, 2),
                              'saving_per_request_ms': r(save, 3), 'pays_after_requests': r(cost / save, 2) if save > 0 else None})
            marg[st] = rows_
        res['tier_identity']['marginal_break_even'] = {'model': f'epoch cost of level l = RTT ({rtt} ms) + bytes(l) / {bwf} Mbit/s (fresh connection p50); '
                                                                f'saving per request = RTT x S2 profile(l)', 'stores': marg}
    # ---------------- epochs E(L)
    ep = {}
    for d in jl(VMB / 'epochs.jsonl'):
        st = base_store(d['store'])
        ep.setdefault(st, {})[str(d['L'])] = {'total_ms_p50': d['total_ms']['p50'], 'connect_ms_p50': d['connect_ms']['p50'], 'bundle_ms_p50': d['bundle_ms']['p50'],
                                             'tiers_ms_p50': d['tiers_ms']['p50'], 'bundle_bytes': d['bundle_bytes'], 'tier_pages': d['tier_pages'],
                                             'tier_bytes': d['tier_bytes'], 'wire_bytes_in': d['wire_bytes_in'], 'reps': d['reps']}
    res['epochs'] = ep
    # ---------------- E5 and N*
    e5rows = {}
    for d in jl(VMB / 'e5.jsonl'):
        e5rows.setdefault(d['store'], {})[d['file']] = d
    bal = {}
    for st, pol in E5_POLICY.items():
        p = WORK / 'e5' / f'balana_load_{pol}.json'
        if p.exists():
            x = load(p)
            bal[st] = {'load_ms_p50': r(x['load_us']['p50'] / 1000), 'eval_ms_mean': r(x['eval_ns']['mean'] / 1e6, 4), 'first_load_cold_jvm_ms': r(x['first_load_cold_jvm_us'] / 1000)}

    def mean_cost(st, lab, tls='keepalive'):
        c = get(st, lab, tls)
        return c['latency']['mean_ms'] if c else None
    e5 = {}
    for st in E5:
        fr = e5rows.get(st, {})
        if not fr:
            continue
        row = {'policy_bytes': fr.get('policy.bin', {}).get('bytes'), 'policy_gzip_bytes': fr.get('policy.bin.gz', {}).get('bytes')}
        for tag, fn in (('raw', 'policy.bin'), ('gzip', 'policy.bin.gz')):
            f = fr.get(fn)
            if f:
                row[f'pull_{tag}_total_ms_p50'] = f['total_ms']['p50']
                row[f'pull_{tag}_handshake_ms_p50'] = f['connect_and_handshake_ms']['p50']
                row[f'pull_{tag}_first_byte_ms_p50'] = f['first_byte_ms']['p50']
                row[f'pull_{tag}_body_ms_p50'] = f['body_ms']['p50']
                row[f'pull_{tag}_body_mbit_s_p50'] = f['body_mbit_s']['p50']
                row[f'pull_{tag}_total_ms_ci95'] = boot(np.asarray(f['total_ms_raw']), np.median, sr)
        b = bal.get(st)
        load_ms, eval_ms = (b['load_ms_p50'], b['eval_ms_mean']) if b else (0.0, 0.0)
        row['engine'] = 'WSO2 Balana 1.2.29 on the Windows PEP (measured today)' if b else 'none (IAM policy; load and evaluation counted as 0: N* is a lower bound)'
        row['balana'] = b
        epst = ep.get(st, {})
        costs = {'one-shot@k16+root_inline': ('1', mean_cost(st, 'one-shot@k16+root_inline')), 'one-shot@k16': ('0', mean_cost(st, 'one-shot@k16')),
                 'S2@k16': ('0', mean_cost(st, 'S2@k16')), 'S2@k16+root_inline': ('1', mean_cost(st, 'S2@k16+root_inline')),
                 'S2@k16+L2': ('2', mean_cost(st, 'S2@k16+L2')), 'HYB@k16+L1': ('1', mean_cost(st, 'HYB@k16+L1')), 'HYB@k16+L2': ('2', mean_cost(st, 'HYB@k16+L2'))}
        ns = {}
        for name, (L, c) in costs.items():
            E = epst.get(L)
            if c is None or E is None:
                continue
            out = {'epoch_total_ms': E['total_ms_p50'], 'per_request_mean_ms': c}
            for tag in ('raw', 'gzip'):
                pull = row.get(f'pull_{tag}_total_ms_p50')
                if pull is None:
                    continue
                gain = pull + load_ms - E['total_ms_p50']
                per = c - eval_ms
                out[f'N_star_{tag}'] = None if gain <= 0 else ('unbounded' if per <= 0 else r(gain / per, 2))
                # U3's convention: bundle fetch without the TCP / TLS handshake
                gain3 = pull + load_ms - E['bundle_ms_p50'] - E['tiers_ms_p50']
                out[f'N_star_{tag}_u3_convention'] = None if gain3 <= 0 else ('unbounded' if per <= 0 else r(gain3 / per, 2))
            ns[name] = out
        row['N_star'] = ns
        row['N_star_is_a_lower_bound'] = b is None
        # tier crossovers: requests per epoch above which one more inlined tier pays (S2 and HYB)
        cross = {}
        for fam, labs in (('S2', ['S2@k16', 'S2@k16+root_inline', 'S2@k16+L2']), ('HYB', [None, 'HYB@k16+L1', 'HYB@k16+L2'])):
            for L in (0, 1):
                a, bb_ = labs[L], labs[L + 1]
                if a is None:
                    continue
                Ea, Eb = epst.get(str(L)), epst.get(str(L + 1))
                ca, cb = mean_cost(st, a), mean_cost(st, bb_)
                if None in (Ea, Eb, ca, cb):
                    continue
                dE, dc = Eb['total_ms_p50'] - Ea['total_ms_p50'], ca - cb
                cross[f'{fam}: L{L}->L{L + 1}'] = {'extra_epoch_ms': r(dE), 'saving_per_request_ms': r(dc),
                                                    'pays_after_requests': (r(dE / dc, 2) if dc > 0 and dE > 0 else ('always' if dc > 0 else 'never'))}
        row['tier_crossover'] = cross
        e5[st] = row
    res['e5'] = e5
    # ---------------- N*(L): the measured points and the offline curve with the measured path
    curve = {}
    bw = (res['wan']['start'] or {}).get('fresh_connection_body_mbit_s', {}).get('p50')
    bww = (res['wan']['start'] or {}).get('warm_connection_body_mbit_s', {}).get('p50')
    for st in STORES11:
        o = off.get(st + '_k16')
        if not o or rtt is None:
            continue
        E1 = (ep.get(st) or {}).get('1')
        pts = []
        for x in o['by_L']:
            L = x['L']
            c_model = x['S2_round_trips'] * rtt + (x['S2_net_bytes'] * 8 / (bww * 1e3) if bww else 0)
            E_model = E_embed = None
            if E1:
                xfer = x['tier_bytes'] * 8 / (bw * 1e3) if bw else 0.0
                E_model = E1['total_ms_p50'] + (((L - 1) * rtt + xfer) if L >= 2 else 0.0)      # as implemented: one batch per level
                E_embed = E1['total_ms_p50'] + (xfer if L >= 2 else 0.0)                        # design: the levels inside the manifest
                if L == 0 and (ep.get(st) or {}).get('0'):
                    E_model = E_embed = ep[st]['0']['total_ms_p50']
            pts.append({'L': L, 'epoch_bytes': x['epoch_bytes'], 'S2_round_trips': x['S2_round_trips'], 'S2_zero_rt_share': x['S2_zero_rt_share'],
                        'HYB_local_share': x['HYB_local_share'], 'model_per_request_ms': r(c_model), 'model_epoch_ms': r(E_model),
                        'model_epoch_embedded_ms': r(E_embed)})
        # cheapest L for N requests per epoch: argmin E(L) + N c(L)
        opt, opt_e = {}, {}
        for N in (1, 3, 10, 30, 100, 1000, 10000):
            cand = [(p['model_epoch_ms'] + N * p['model_per_request_ms'], p['L']) for p in pts if p['model_epoch_ms'] is not None]
            if cand:
                opt[str(N)] = min(cand)[1]
            cand = [(p['model_epoch_embedded_ms'] + N * p['model_per_request_ms'], p['L']) for p in pts if p['model_epoch_embedded_ms'] is not None]
            if cand:
                opt_e[str(N)] = min(cand)[1]
        meas = {}
        for L, lab in ((0, 'S2@k16'), (1, 'S2@k16+root_inline'), (2, 'S2@k16+L2')):
            c = get(st, lab, 'keepalive')
            if c:
                meas[str(L)] = {'measured_mean_ms': c['latency']['mean_ms'], 'measured_round_trips': c['round_trips_mean']}
        m2 = (ep.get(st) or {}).get('2')
        p2 = next((p for p in pts if p['L'] == 2), None)
        curve[st] = {'depth': o['depth'], 'points': pts, 'cheapest_L_by_requests_per_epoch': opt, 'cheapest_L_if_levels_in_manifest': opt_e,
                     'measured_keepalive': meas, 'epoch_L2_measured_ms': m2['total_ms_p50'] if m2 else None,
                     'epoch_L2_model_ms': p2['model_epoch_ms'] if p2 else None}
    res['n_star_curve'] = {'model': f'per request: S2 round trips(L) x RTT ({rtt} ms, keep-alive /ping p50) + net bytes / warm throughput ({bww} Mbit/s); '
                                    f'per epoch as implemented: E(1) measured + (L - 1) RTT (one batch per level) + tier bytes / fresh-connection throughput '
                                    f'({bw} Mbit/s) for L >= 2; with the levels inside the manifest: E(1) + tier bytes / throughput; E(0) measured',
                           'bandwidth_delay_product_bytes': int(rtt * 1e-3 * bw * 1e6 / 8) if (rtt and bw) else None,
                           'stores': curve}
    # model check against the measured L = 0, 1, 2 points
    errs = []
    for st, cv in curve.items():
        for p in cv['points']:
            m = cv['measured_keepalive'].get(str(p['L']))
            if m and p['model_per_request_ms']:
                errs.append(abs(p['model_per_request_ms'] - m['measured_mean_ms']) / max(1e-9, m['measured_mean_ms']))
    res['n_star_curve']['model_vs_measured_relative_error'] = {'median': r(np.median(errs), 3), 'max': r(max(errs), 3), 'n': len(errs)} if errs else None
    res['pass'] = bool(res['e4']['cell_errors'] == 0 and res['e4']['wrong_decisions'] == 0 and res['e4']['failed'] == 0
                       and res['e4']['certificates_rejected'] == 0 and len(cells) > 0)
    # the per-request arrays stay in the file (bootstrap reproducible); drop them from the summary view only
    dump(RES / 'u4_scenario_b_wan_tls_e4_e5.json', res)
    print('B:', 'PASS' if res['pass'] else 'FAIL', '| configurations', len(cells), '| requests', res['e4']['requests_measured'],
          '| wrong', res['e4']['wrong_decisions'], '| RTT p50', rtt)
    return res


# ====================================================================== C
def read_sysmon(path):
    rows = []
    if not Path(path).exists():
        return rows
    with open(path, encoding='utf-8') as f:
        for d in csv.DictReader(f):
            try:
                rows.append({k: float(v) for k, v in d.items()})
            except ValueError:
                pass
    return rows


def window_stats(sm, t0, t1):
    seg = [x for x in sm if t0 <= x['epoch_s'] <= t1]
    if len(seg) < 2:
        return None
    a, b = seg[0], seg[-1]
    keys = ('user', 'nice', 'system', 'idle', 'iowait', 'irq', 'softirq', 'steal')
    tot = sum(b[k] - a[k] for k in keys) or 1.0
    return {'samples': len(seg), 'steal_pct': r(100 * (b['steal'] - a['steal']) / tot, 3),
            'cpu_busy_pct': r(100 * (tot - (b['idle'] - a['idle']) - (b['iowait'] - a['iowait'])) / tot, 1),
            'procs_running_mean': r(np.mean([x['procs_running'] for x in seg]), 2), 'procs_running_max': int(max(x['procs_running'] for x in seg)),
            'mem_available_kb_min': int(min(x['mem_available_kb'] for x in seg)), 'swap_free_kb_min': int(min(x['swap_free_kb'] for x in seg))}


def gc_stats(path):
    if not Path(path).exists():
        return None
    pauses = []
    for ln in Path(path).read_text(encoding='utf-8', errors='replace').splitlines():
        m = re.search(r'\] GC\(\d+\) Pause .* (\d+\.\d+)ms$', ln)
        if m:
            pauses.append(float(m.group(1)))
    if not pauses:
        return {'pauses': 0}
    return {'pauses': len(pauses), 'longest_ms': r(max(pauses)), 'total_ms': r(sum(pauses), 1), 'p50_ms': r(np.median(pauses))}


def sched_stats(path, seconds, completed):
    """Run-queue wait of the JVM's threads in the steady part of a run.  The samples are sums over the threads alive at
    that moment, so a delta is valid only between samples with the same set of threads: the longest stretch of
    consecutive samples with an unchanged thread count (in the last 70% of the run) is used, and a stretch with a
    decreasing sum is rejected."""
    if not Path(path).exists():
        return None
    rows = []
    with open(path, encoding='utf-8') as f:
        for d in csv.DictReader(f):
            try:
                rows.append({k: float(v) for k, v in d.items()})
            except ValueError:
                pass
    rows = rows[int(len(rows) * 0.3):]
    best, cur = [], []
    for x in rows:
        if cur and x['threads'] == cur[-1]['threads'] and x['cpu_ns'] >= cur[-1]['cpu_ns'] and x['wait_ns'] >= cur[-1]['wait_ns']:
            cur.append(x)
        else:
            cur = [x]
        if len(cur) > len(best):
            best = list(cur)
    if len(best) < 3:
        return {'valid': False, 'reason': 'no stretch of three samples with a stable thread set'}
    a, b = best[0], best[-1]
    dt = b['t'] - a['t']
    cpu, wait = (b['cpu_ns'] - a['cpu_ns']) / 1e9, (b['wait_ns'] - a['wait_ns']) / 1e9
    rate = completed / max(1e-9, seconds)
    return {'valid': True, 'steady_seconds': r(dt, 2), 'samples': len(best), 'threads': int(b['threads']), 'cpu_cores_used': r(cpu / dt, 3),
            'runnable_waiting_threads': r(wait / dt, 3), 'runqueue_wait_us_per_request': r(wait / dt / max(1e-9, rate) * 1e6, 2),
            'wait_share_of_thread_time': r(wait / max(1e-9, wait + cpu), 3)}


def part_c():
    out = VMO / 'out'
    runs = jl(out / 'scenario_c.jsonl')
    sm = read_sysmon(VMO / 'logs' / 'sysmon_c.csv')
    res = {'meta': {'experiment': 'U4.3 Scenario C (E6): readers 1..32 with a live epoch publisher on a 2-vCPU Azure VM (clean lab)',
                    'built': time.strftime('%Y-%m-%d %H:%M:%S'), 'store': 'xacml_itrust3_40_k16 (iTrust3-40, 2,833 index pages at k = 16)',
                    'jvm': '-Xms1g -Xmx1536m, G1 (default), one JVM per run', 'durations_s': {'1000': 10, '10000': 21, '60000': 62},
                    'run_queue_measure': '/proc/<pid>/task/*/schedstat sampled every 0.5 s (cpu ns, run-queue wait ns) over the last 70% of each run',
                    'cpu': load(WORK / 'prewindow.json')['vm_info']['cpu_model']}}
    rows = []
    for d in runs:
        tag = d['u4_tag']
        sysname, per, rd = d['system'], d['period_ms'], d['readers']
        lat = d['sojourn_ns']
        row = {'system': sysname, 'period_ms': per, 'readers': rd, 'seconds': d['seconds'], 'rc': d['rc'], 'throughput_per_s': d['throughput_per_s'],
               'completed': d['completed'], 'rejected': d.get('rejected', 0),
               'latency_us': {k: r(lat[k] / 1000, 1) for k in ('p50', 'p95', 'p99', 'p999', 'mean', 'max')}}
        if sysname == 'cert-hier':
            row['epochs_published'] = d['publishes']
            row['publish_ms_p50'] = r(d['publish_ns']['p50'] / 1e6) if d['publishes'] else None
            row['publish_cpu_ms_mean'] = r(d['publish_cpu_ns']['mean'] / 1e6) if d['publishes'] else None
        else:
            row['epochs_published'] = d['reloads']
            row['reload_ms_p50'] = r(d['reload_ns']['p50'] / 1e6) if d['reloads'] else None
            row['reload_cpu_ms_mean'] = r(d['reload_cpu_ns']['mean'] / 1e6) if d['reloads'] else None
        row['system_monitor'] = window_stats(sm, d['start_s'], d['end_s'])
        row['gc'] = gc_stats(VMO / 'logs' / f'gc_c_{tag}.log')
        row['run_queue'] = sched_stats(VMO / 'logs' / f'sched_c_{tag}.csv', d['seconds'], d['completed'])
        rows.append(row)
    res['runs'] = rows
    st = [x['system_monitor']['steal_pct'] for x in rows if x.get('system_monitor')]
    res['steal_check'] = {'runs_with_monitor': len(st), 'max_steal_pct': r(max(st), 3) if st else None, 'all_below_1pct': bool(st) and max(st) < 1.0}
    res['rejected_total'] = sum(x['rejected'] for x in rows)
    # publication on schedule: epochs published against the epochs the period allows in the run
    short = []
    for x in rows:
        due = int(x['seconds'] * 1000 // x['period_ms']) - (1 if x['period_ms'] == 1000 else 0)
        if x['epochs_published'] < max(1, due):
            short.append({'system': x['system'], 'period_ms': x['period_ms'], 'readers': x['readers'], 'epochs_published': x['epochs_published'],
                          'epochs_due': max(1, due), 'publish_or_reload_ms_p50': x.get('publish_ms_p50', x.get('reload_ms_p50'))})
    res['publication_shortfall'] = short
    res['cert_hier_on_schedule'] = all(x['epochs_published'] >= max(1, int(x['seconds'] * 1000 // x['period_ms']) - (1 if x['period_ms'] == 1000 else 0))
                                       for x in rows if x['system'] == 'cert-hier')
    # U3 (i5-13450HX, 16 logical CPUs) against U4 (Xeon 8370C, 2 vCPU)
    u3 = load(U3R / 'u3_e6_concurrency_and_mg1.json')['closed_loop']
    cmp_ = []
    for x in rows:
        u = next((y for y in u3 if y['system'] == x['system'] and y['readers'] == x['readers'] and y['period_ms'] == x['period_ms']), None)
        if u:
            cmp_.append({'system': x['system'], 'period_ms': x['period_ms'], 'readers': x['readers'], 'u3_throughput': u['throughput_per_s'],
                         'u4_throughput': x['throughput_per_s'], 'u4_over_u3_throughput': r(x['throughput_per_s'] / u['throughput_per_s'], 3),
                         'u3_p50_us': u['latency_us']['p50'], 'u4_p50_us': x['latency_us']['p50'], 'u3_p99_us': u['latency_us']['p99'],
                         'u4_p99_us': x['latency_us']['p99'], 'u3_max_ms': r(u['latency_us']['max'] / 1000, 2), 'u4_max_ms': r(x['latency_us']['max'] / 1000, 2)})
    res['u3_vs_u4'] = cmp_
    # saturation: readers at which throughput first reaches 95% of the system's best (period 1 s)
    sat = {}
    for sysname in ('cert-hier', 'balana-rwlock', 'balana-swap'):
        xs = sorted([x for x in rows if x['system'] == sysname and x['period_ms'] == 1000], key=lambda z: z['readers'])
        if xs:
            best = max(z['throughput_per_s'] for z in xs)
            first = next(z['readers'] for z in xs if z['throughput_per_s'] >= 0.95 * best)
            us = sorted([y for y in u3 if y['system'] == sysname and y['period_ms'] == 1000], key=lambda z: z['readers'])
            ubest = max(z['throughput_per_s'] for z in us) if us else None
            ufirst = next((z['readers'] for z in us if z['throughput_per_s'] >= 0.95 * ubest), None) if us else None
            one = xs[0]
            # processor sharing: with R runnable readers on C CPUs, a request's sojourn grows like max(1, R / C) x service
            ps = [{'readers': z['readers'], 'measured_p50_us': z['latency_us']['p50'],
                   'processor_sharing_p50_us': r(one['latency_us']['p50'] * max(1.0, z['readers'] / 2.0), 1),
                   'ratio': r(z['latency_us']['p50'] / (one['latency_us']['p50'] * max(1.0, z['readers'] / 2.0)), 2)} for z in xs]
            sat[sysname] = {'u4_best_throughput': best, 'u4_saturates_at_readers': first, 'u3_best_throughput': ubest, 'u3_saturates_at_readers': ufirst,
                            'u4_best_over_u3_best': r(best / ubest, 3) if ubest else None, 'processor_sharing_check': ps}
    res['saturation'] = sat
    # Cert-Hier against the two Balana baselines at the same readers / period
    vs = []
    for x in rows:
        if x['system'] != 'cert-hier':
            continue
        for b in ('balana-rwlock', 'balana-swap'):
            y = next((z for z in rows if z['system'] == b and z['readers'] == x['readers'] and z['period_ms'] == x['period_ms']), None)
            if y:
                vs.append({'period_ms': x['period_ms'], 'readers': x['readers'], 'baseline': b, 'throughput_ratio': r(x['throughput_per_s'] / y['throughput_per_s'], 2),
                           'p99_ratio_cert_over_baseline': r(x['latency_us']['p99'] / y['latency_us']['p99'], 3),
                           'max_ms_cert': r(x['latency_us']['max'] / 1000, 2), 'max_ms_baseline': r(y['latency_us']['max'] / 1000, 2)})
    res['cert_vs_baselines'] = vs
    fx = load(WORK / 'vm_extra_facts.json')
    res['topology'] = {k: fx.get(k) for k in ('threads_per_core', 'cores_per_socket', 'thread_siblings', 'base_slice_ns', 'config_hz', 'kernel')}
    res['topology']['note'] = 'the two vCPUs are the two hardware threads (SMT) of one physical core'
    ch = {x['readers']: x for x in rows if x['system'] == 'cert-hier' and x['period_ms'] == 1000}
    if 1 in ch and 2 in ch:
        res['smt'] = {'throughput_2_over_1': r(ch[2]['throughput_per_s'] / ch[1]['throughput_per_s'], 3),
                      'p50_2_over_1': r(ch[2]['latency_us']['p50'] / ch[1]['latency_us']['p50'], 3)}
    # time-slice reading of the tail: with R runnable readers on 2 CPUs a request that is preempted waits for about (R/2 - 1) slices
    res['slice_fit'] = [{'readers': rd, 'p99_ms': r(ch[rd]['latency_us']['p99'] / 1000, 2), 'effective_slice_ms': r(ch[rd]['latency_us']['p99'] / 1000 / (rd / 2 - 1), 2),
                         'runnable_waiting_threads': (ch[rd].get('run_queue') or {}).get('runnable_waiting_threads'),
                         'wait_share_of_thread_time': (ch[rd].get('run_queue') or {}).get('wait_share_of_thread_time')}
                        for rd in (4, 8, 16, 32) if rd in ch]
    res['pass'] = bool(rows) and res['rejected_total'] == 0 and all(x['rc'] == 0 for x in rows)
    dump(RES / 'u4_scenario_c_linux_concurrency.json', res)
    print('C:', 'PASS' if res['pass'] else 'FAIL', '| runs', len(rows), '| max steal %', res['steal_check']['max_steal_pct'], '| rejected', res['rejected_total'])
    return res


# ====================================================================== E9
def pir_results(path):
    if not Path(path).exists():
        return {}
    d = load(path)
    return {x['id']: x for x in d.get('results', [])}, d


def part_e9():
    out = VMO / 'out'
    runs = jl(out / 'e9_runs.jsonl')
    docs, metas = {}, {}
    for tag in ('default_main', 'default_corpus16', 'default_corpus2', 'g1_main', 'g1_corpus2', 'purego_hint', 'purego_g1', 'avx512_hint', 'avx512_g1'):
        p = out / f'e9_{tag}.json'
        if p.exists():
            rs, meta = pir_results(p)
            docs[tag] = rs
            metas[tag] = {k: meta.get(k) for k in ('go', 'goos', 'goarch', 'gomaxprocs', 'num_cpu', 'cgo_kernel', 'online_only', 'reps', 'clock')}
    cg = {}
    for t in ('default_main', 'default_corpus16', 'default_corpus2'):
        cg.update(docs.get(t, {}))
    g1 = {}
    for t in ('g1_main', 'g1_corpus2'):
        g1.update(docs.get(t, {}))
    pg_h, pg_1 = docs.get('purego_hint', {}), docs.get('purego_g1', {})
    ax_h, ax_1 = docs.get('avx512_hint', {}), docs.get('avx512_g1', {})
    u3d = {x['id']: x for x in load(U3W / 'pir' / 'out_default.json')['results']}
    u31 = {x['id']: x for x in load(U3W / 'pir' / 'out_gomaxprocs1.json')['results']}
    # the upstream Go files carry CRLF (Windows checkout), so the grepped `#cgo CFLAGS` line ends in a raw CR inside the JSON string
    pb = json.loads((out / 'pir_build.json').read_bytes().decode('utf-8').replace('\r', '')) if (out / 'pir_build.json').exists() else {}

    def ans(x):
        return (x or {}).get('times', {}).get('answer_ms', {}).get('median') if x else None

    def hint_rate(x):
        h = (x or {}).get('times', {}).get('hint')
        return h.get('mult_adds_per_s') if isinstance(h, dict) else None

    def hint_wall(x):
        h = (x or {}).get('times', {}).get('hint')
        if not isinstance(h, dict):
            return None
        return h.get('wall_seconds_measured', h.get('seconds_measured'))
    table = []
    for sid in u3d:
        a, u = cg.get(sid), u3d[sid]
        row = {'id': sid, 'status_u4': (a or {}).get('status', 'not run'), 'records': (a or u).get('records'), 'record_bytes': (a or u).get('record_bytes'),
               'hint_mib': r(((a or u).get('sizes') or {}).get('hint_bytes', 0) / 2 ** 20, 2), 'db_matrix_gb': r(((a or u).get('memory') or {}).get('db_matrix_bytes_one_word_each', 0) / 1e9, 3)}
        if a and a.get('status') == 'ok':
            row['u4_c_answer_ms_default'] = r(ans(a), 4)
            row['u4_c_hint_mult_adds_per_s_one_thread'] = r(hint_rate(a), 0)
            row['u4_c_hint_wall_s'] = r(hint_wall(a), 3)
            row['u4_c_hint_path'] = (a['times']['hint'] or {}).get('path') if isinstance(a['times'].get('hint'), dict) else a['times'].get('hint')
            rq = a.get('request_with_c_queries') or {}
            row['u4_c_request_server_ms'] = r(rq.get('server_answer_ms_measured'), 3)
            row['u4_c_request_client_ms'] = r((rq.get('client_query_ms_measured') or 0) + (rq.get('client_recover_ms_measured') or 0), 3)
            row['u4_correct'] = bool((a.get('correctness') or {}).get('ok')) and bool(rq.get('recovered_ok', True))
        row['u3_go_answer_ms_default'] = r(ans(u), 4)
        row['u3_go_hint_mult_adds_per_s_one_thread'] = r(hint_rate(u), 0)
        row['u3_go_hint_wall_s'] = r(hint_wall(u), 3)
        rq3 = u.get('request_with_c_queries') or {}
        row['u3_go_request_server_ms'] = r(rq3.get('server_answer_ms_measured'), 3)
        g = g1.get(sid)
        row['u4_c_answer_ms_gomaxprocs1'] = r(ans(g), 4)
        row['u3_go_answer_ms_gomaxprocs1'] = r(ans(u31.get(sid)), 4)
        row['u4_purego_answer_ms_gomaxprocs1'] = r(ans(pg_1.get(sid)), 4)
        row['u4_avx512_answer_ms_gomaxprocs1'] = r(ans(ax_1.get(sid)), 4)
        row['u4_purego_hint_mult_adds_per_s'] = r(hint_rate(pg_h.get(sid)), 0)
        row['u4_avx512_hint_mult_adds_per_s'] = r(hint_rate(ax_h.get(sid)), 0)
        if row.get('u4_c_answer_ms_gomaxprocs1') and row.get('u3_go_answer_ms_gomaxprocs1'):
            row['speedup_answer_c_xeon_over_go_i5'] = r(row['u3_go_answer_ms_gomaxprocs1'] / row['u4_c_answer_ms_gomaxprocs1'], 2)
        if row.get('u4_c_answer_ms_gomaxprocs1') and row.get('u4_purego_answer_ms_gomaxprocs1'):
            row['speedup_answer_c_over_go_same_xeon'] = r(row['u4_purego_answer_ms_gomaxprocs1'] / row['u4_c_answer_ms_gomaxprocs1'], 2)
        if row.get('u4_c_answer_ms_gomaxprocs1') and row.get('u4_avx512_answer_ms_gomaxprocs1'):
            row['avx512_over_avx2_answer_speedup'] = r(row['u4_c_answer_ms_gomaxprocs1'] / row['u4_avx512_answer_ms_gomaxprocs1'], 3)
        if row.get('u4_purego_answer_ms_gomaxprocs1') and row.get('u3_go_answer_ms_gomaxprocs1'):
            row['go_xeon_over_go_i5_answer_time'] = r(row['u4_purego_answer_ms_gomaxprocs1'] / row['u3_go_answer_ms_gomaxprocs1'], 2)
        if row.get('u4_c_hint_mult_adds_per_s_one_thread') and row.get('u3_go_hint_mult_adds_per_s_one_thread'):
            row['speedup_hint_c_xeon_over_go_i5'] = r(row['u4_c_hint_mult_adds_per_s_one_thread'] / row['u3_go_hint_mult_adds_per_s_one_thread'], 2)
        if row.get('u4_c_hint_mult_adds_per_s_one_thread') and row.get('u4_purego_hint_mult_adds_per_s'):
            row['speedup_hint_c_over_go_same_xeon'] = r(row['u4_c_hint_mult_adds_per_s_one_thread'] / row['u4_purego_hint_mult_adds_per_s'], 2)
        if row.get('u4_c_hint_mult_adds_per_s_one_thread') and row.get('u4_avx512_hint_mult_adds_per_s'):
            row['avx512_over_avx2_hint_speedup'] = r(row['u4_avx512_hint_mult_adds_per_s'] / row['u4_c_hint_mult_adds_per_s_one_thread'], 3)
        table.append(row)

    def agg(key, min_ms=None):
        xs = [x[key] for x in table if x.get(key) is not None and (min_ms is None or (x.get('u4_c_answer_ms_gomaxprocs1') or 0) >= min_ms)]
        return {'median': r(np.median(xs), 2), 'geomean': r(math.exp(np.mean(np.log(xs))), 2), 'min': r(min(xs), 2), 'max': r(max(xs), 2), 'n': len(xs)} if xs else None
    res = {'meta': {'experiment': 'U4.4 E9: SimplePIR with the upstream C kernels (gcc -O3 -march=native, cgo) on the Azure Xeon Platinum 8370C',
                    'built': time.strftime('%Y-%m-%d %H:%M:%S'), 'runs': runs, 'go_runtime': metas, 'build_and_tests': pb,
                    'note': 'Answer in SimplePIR is one thread (matMulVecPacked); the GOMAXPROCS=1 online-only pass is the clean comparison. '
                            'The hint rate is single-thread mult-adds per second (library Setup, or one row block before the parallel pass). '
                            'U3 numbers: pure-Go port on the i5-13450HX (Windows). Controls on the same Xeon: the U3 pure-Go port (CGO_ENABLED=0) and the '
                            'C kernels rebuilt with -mprefer-vector-width=512 (gcc keeps 256-bit vectors on this CPU by default: 0 zmm instructions).'},
           'table': table,
           'summary': {'answer_c_xeon_over_go_i5 (>= 0.1 ms)': agg('speedup_answer_c_xeon_over_go_i5', 0.1),
                       'answer_c_over_go_same_xeon (>= 0.1 ms)': agg('speedup_answer_c_over_go_same_xeon', 0.1),
                       'answer_go_xeon_over_go_i5_time (>= 0.1 ms)': agg('go_xeon_over_go_i5_answer_time', 0.1),
                       'answer_avx512_over_avx2 (>= 0.1 ms)': agg('avx512_over_avx2_answer_speedup', 0.1),
                       'hint_c_xeon_over_go_i5': agg('speedup_hint_c_xeon_over_go_i5'), 'hint_c_over_go_same_xeon': agg('speedup_hint_c_over_go_same_xeon'),
                       'hint_avx512_over_avx2': agg('avx512_over_avx2_hint_speedup')}}
    measured = [x for x in table if x['status_u4'] == 'ok']
    res['shapes_measured'] = len(measured)
    res['shapes_total'] = len(table)
    res['all_recovered_byte_for_byte'] = all(x.get('u4_correct') for x in measured) and all(
        ((v.get('correctness') or {}).get('ok', True)) for d in docs.values() for v in d.values() if v.get('status') == 'ok')
    rss = {}
    for t in ('default_main', 'default_corpus16', 'default_corpus2', 'g1_main', 'g1_corpus2'):
        p = VMO / 'logs' / f'rss_e9_{t}.csv'
        if p.exists():
            vals = []
            with open(p, encoding='utf-8') as f:
                for d in csv.DictReader(f):
                    try:
                        vals.append((float(d['vmhwm_kb'] or 0), float(d['vmswap_kb'] or 0)))
                    except ValueError:
                        pass
            if vals:
                rss[t] = {'peak_rss_mib': r(max(v[0] for v in vals) / 1024, 1), 'max_swap_mib': r(max(v[1] for v in vals) / 1024, 1)}
    res['memory'] = rss
    fx = load(WORK / 'vm_extra_facts.json')
    res['binary_vector_width'] = {k: fx.get(k) for k in ('zmm_cgo', 'ymm_cgo', 'zmm_cgo512', 'ymm_cgo512', 'zmm_purego', 'zmm_matvec_cgo', 'ymm_matvec_cgo',
                                                        'zmm_matvec_cgo512')}
    res['binary_vector_width']['note'] = ('objdump of the three pirbench binaries: gcc -O3 -march=native on this Ice Lake server CPU emits 256-bit (ymm) code '
                                          'only; CGO_CFLAGS=-mprefer-vector-width=512 is needed for 512-bit (zmm) code')
    res['upstream_sources_crlf'] = {'go_files': fx.get('pir_go_files'), 'with_crlf': fx.get('pir_go_files_crlf')}
    sm = read_sysmon(VMO / 'logs' / 'sysmon_e9.csv')
    res['system_monitor'] = window_stats(sm, sm[0]['epoch_s'], sm[-1]['epoch_s']) if sm else None
    res['pass'] = bool(pb.get('tests_passed') == 15 and pb.get('tests_failed') == 0 and res['all_recovered_byte_for_byte'] and len(measured) >= 26)
    dump(RES / 'u4_e9_simplepir_cgo_linux.json', res)
    print('E9:', 'PASS' if res['pass'] else 'FAIL', '| shapes', len(measured), '/', len(table), '| summary', res['summary']['answer_c_over_go_same_xeon (>= 0.1 ms)'])
    return res


def main():
    RES.mkdir(exist_ok=True)
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if what in ('a', 'all'):
        part_a()
    if what in ('b', 'all'):
        part_b()
    if what in ('c', 'all'):
        part_c()
    if what in ('e9', 'all'):
        part_e9()


if __name__ == '__main__':
    main()
