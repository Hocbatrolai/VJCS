import sys; sys.dont_write_bytecode = True
r"""U4 test suite: result files, raw-data re-checks, the state of the VM, and the seal.

    python -I -B -X utf8 test_u4_all.py            all tests (T01-T13); writes results/u4_test_report.json
    python -I -B -X utf8 test_u4_all.py T05,T10    selected tests
    python -I -B -X utf8 test_u4_all.py offline    everything except the live look at the VM (T10 uses window.json only)

T10 logs in to the VM read-only (docker ps, ss, ps) to confirm that /opt/tutorhub runs again and port 8443 is closed.
"""
import hashlib
import json
import re
import subprocess
import time
import zipfile
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
WORK = HERE / 'work'
RES = HERE / 'results'
VMO = WORK / 'vm_out' / 'bundle'
VMB = WORK / 'vm_b'
BUNDLE = WORK / 'azure_bundle'
EXP = '45e9ebf6423bf509323254e392ffcb91d45cfc4ceb8cb2033293be35a0b39223'
TUTORHUB = ['tutorhub-worker', 'tutorhub-core-api', 'tutorhub-caddy', 'tutorhub-whiteboard-runtime', 'tutorhub-postgres']
KEY = r'C:\Users\BA SANG\.ssh\azure_vps.pem'
ARGS = sys.argv[1:]
OFFLINE = 'offline' in ARGS


def load(p):
    return json.loads(Path(p).read_text(encoding='utf-8'))


def jl(p):
    return [json.loads(x) for x in Path(p).read_text(encoding='utf-8').splitlines() if x.strip()]


class T:
    def __init__(self):
        self.n, self.fail = 0, []

    def ok(self, cond, what):
        self.n += 1
        if not cond:
            self.fail.append(what)


def t01_seal(t):
    r = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', str(PROJECT / '00_u0_strategic_architecture' / 'probes' / 'p0_seal_snapshot.py'), 'compare',
                        str(PROJECT / '00_u0_strategic_architecture' / 'evidence' / 'seal_baseline_manifest.tsv')],
                       capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=600)
    out = r.stdout
    (WORK / 'seal_check_output.txt').write_text(out[:4000], encoding='utf-8')
    t.ok('SEAL_CHECK PASS' in out, 'seal check of the conference tree')
    m = re.search(r'files now=(\d+) base=(\d+) added=(\d+) removed=(\d+) changed=(\d+)', out)
    t.ok(bool(m) and m.group(1) == m.group(2) == '6505' and m.group(3) == m.group(4) == m.group(5) == '0', 'sealed tree 6505/6505, 0 added/removed/changed')
    m2 = re.search(r'created/modified since baseline=(\d+)', out)
    t.ok(bool(m2) and m2.group(1) == '0', '0 __pycache__ created since the U0 baseline')
    r = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', str(HERE / 'src' / 'u4_guard.py'), 'compare'], capture_output=True, text=True,
                       encoding='utf-8', errors='replace', timeout=600)
    (WORK / 'readonly_check_output.txt').write_text(r.stdout[:4000], encoding='utf-8')
    t.ok('READONLY_CHECK PASS' in r.stdout, 'read-only trees 00_u0, 01_u1, 02_u2, 03_u3, 01_external_data unchanged; 0 new __pycache__')
    t.ok(not list(HERE.rglob('__pycache__')), 'no __pycache__ under 04_u4_azure')
    return {'seal': out.strip().splitlines()[-1] if out.strip() else '', 'readonly': r.stdout.strip().splitlines()[:2]}


def t02_hygiene(t):
    pys = [p for p in HERE.rglob('*.py') if 'azure_bundle' not in p.parts and 'vm_out' not in p.parts]
    for p in pys:
        t.ok(p.read_text(encoding='utf-8').startswith('import sys; sys.dont_write_bytecode = True'), f'{p.name} starts with dont_write_bytecode')
    for p in (HERE / 'src' / 'vm').glob('*.sh'):
        s = p.read_text(encoding='utf-8')
        t.ok('\r' not in s and 'D:\\' not in s and 'Tài liệu' not in s, f'{p.name}: LF only, no Windows path')
    with zipfile.ZipFile(BUNDLE / 'u4.jar') as z:
        majors = {int.from_bytes(z.read(n)[6:8], 'big') for n in z.namelist() if n.endswith('.class')}
    t.ok(majors == {65}, 'u4.jar classes are Java 21 (major 65)')
    t.ok((HERE / 'src' / 'java' / 'U4Net.java').exists(), 'U4Net.java source kept')
    sums = {ln.split()[1]: ln.split()[0] for ln in (BUNDLE / 'SHA256SUMS').read_text().splitlines()}
    for name in ('u3.jar', 'src/java/U3Net.java', 'src/java/StandaloneVerifier.java', 'src/rust/verifier.rs'):
        t.ok(hashlib.sha256((BUNDLE / name).read_bytes()).hexdigest() == sums[name], f'{name} identical to the U3 bundle (server and verifiers unchanged)')
    return {'python_files': len(pys)}


def t03_scenario_a(t):
    a = load(RES / 'u4_scenario_a_cross_platform.json')
    b = a['bit_for_bit']
    t.ok(a['pass'], 'Scenario A pass flag')
    for side in ('linux', 'windows_today'):
        t.ok(b[side]['java_sha256'] == EXP and b[side]['rust_sha256'] == EXP, f'{side}: both verifiers give the recorded SHA-256')
        t.ok(b[side]['java_lines'] == 29213, f'{side}: 29,213 verdict lines')
        t.ok(b[side]['stores'] == 26 and b[side]['prover_mismatches'] == 0, f'{side}: Java provers identical on 26 stores')
    t.ok(b['linux']['sha256sums_ok'], 'bundle SHA256SUMS verified on Linux')
    t.ok(b['linux']['accepted_lines'] == 9920, '9,920 accepted verdicts (as in BUNDLE_INFO)')
    rows = a['speed']['rows']
    t.ok(len(rows) == 16, '16 speed configurations')
    for row in rows:
        for k in ('windows_java', 'windows_rust', 'linux_java', 'linux_rust'):
            t.ok(k in row and row[k]['errors'] == 0, f'{row["frames"]} {k} present, 0 errors')
            if k in row:
                t.ok(row[k]['cached_p50_us'] <= row[k]['cached_p95_us'] <= row[k]['cached_p99_us'], f'{row["frames"]} {k} quantiles ordered')
    return {'rows': len(rows), 'summary': a['speed']['summary']}


def t04_scenario_a_raw(t):
    for impl in ('java', 'rust'):
        p = VMO / 'out' / f'a_{impl}.txt'
        data = p.read_bytes()
        t.ok(hashlib.sha256(data).hexdigest() == EXP, f'raw Linux {impl} verdict file hashes to the record')
        t.ok(data == (BUNDLE / 'streams' / 'scenario_a.expected').read_bytes(), f'raw Linux {impl} verdict file equals the expected stream byte for byte')
    n = 0
    for d in sorted((BUNDLE / 'stores').iterdir()):
        if d.is_dir():
            lx = (VMO / 'out' / f'provers_{d.name}.txt').read_bytes()
            t.ok(lx == (d / 'provers_expected.txt').read_bytes(), f'Linux prover lines of {d.name} equal the Windows record')
            n += 1
    t.ok(n == 26, '26 prover files compared')
    return {'stores_compared': n}


def cell_key(d):
    return (re.sub(r'_k(2|16)$', '', d['store']), d['label'], d['tls'], d['connect'], d['tiers'])


def t05_scenario_b(t):
    b = load(RES / 'u4_scenario_b_wan_tls_e4_e5.json')
    t.ok(b['pass'], 'Scenario B pass flag')
    e4 = b['e4']
    t.ok(e4['cell_errors'] == 0, 'no E4 cell failed')
    t.ok(e4['wrong_decisions'] == 0 and e4['failed'] == 0 and e4['certificates_rejected'] == 0, '0 wrong decisions, 0 failed proofs, 0 rejected certificates over the WAN')
    t.ok(e4['configurations'] == 11 * 36, '396 configurations (11 stores x 36)')
    rounds = b['meta']['rounds']
    t.ok(rounds >= 3, 'at least three independent rounds')
    for c in e4['cells']:
        t.ok(len(c['rounds']) == rounds, f'{c["store"]} {c["label"]} {c["tls"]}: one cell per round')
        lo, hi = c['latency']['median_ci95_ms']
        t.ok(lo <= c['latency']['median_ms'] <= hi, f'{c["store"]} {c["label"]} {c["tls"]}: median inside its CI')
        q = [c['latency']['ecdf_ms'][f'p{k}'] for k in (1, 5, 10, 25, 50, 75, 90, 95, 99)]
        t.ok(all(q[i] <= q[i + 1] for i in range(len(q) - 1)), f'{c["store"]} {c["label"]} {c["tls"]}: ECDF quantiles ordered')
    w = b['wan']['start']
    t.ok(w and w['https_ping_rtt_ms']['n'] >= 100 and w['tcp_connect_ms']['n'] >= 50, 'WAN baseline sampled (ping and TCP connect)')
    t.ok(w['tls_resumed_handshake_bytes_in'] < w['tls_cold_handshake_bytes_in'], 'TLS resumption works over the WAN (fewer handshake bytes)')
    t.ok(b['wan']['end'] is not None, 'WAN baseline repeated at the end')
    return {'configurations': e4['configurations'], 'requests': e4['requests_measured'], 'rtt_p50_ms': w['https_ping_rtt_ms']['p50']}


def t06_scenario_b_raw(t):
    b = load(RES / 'u4_scenario_b_wan_tls_e4_e5.json')
    by = {(c['store'], c['label'], c['tls'], c['connect'], c['tiers']): c for c in b['e4']['cells']}
    raw = {}
    for rnd in (1, 2, 3):
        p = VMB / f'e4_round{rnd}.jsonl'
        if p.exists():
            for d in jl(p):
                if 'error' not in d:
                    raw.setdefault(cell_key(d), []).append(d)
    det = checked = 0
    for k, ds in raw.items():
        lat = np.concatenate([np.asarray(d['per_request']['latency_us'], float) for d in ds]) / 1000
        c = by.get(k)
        t.ok(c is not None and abs(np.median(lat) - c['latency']['median_ms']) < 1e-3, f'{k}: median recomputed from the raw rows')
        checked += 1
        if len(ds) >= 2:
            # network-independent per request: decision, round trips, connection opened (same request order every round)
            same = all(d['per_request']['decision'] == ds[0]['per_request']['decision'] and d['per_request']['round_trips'] == ds[0]['per_request']['round_trips']
                       and d['per_request']['connections'] == ds[0]['per_request']['connections'] for d in ds[1:])
            t.ok(same, f'{k}: decisions, round trips and connections identical in every round')
            det += same
    lz = b['comparisons']['lazy_connect']
    t.ok(len(lz) == 11 * 4, '44 lazy-connect comparisons')
    for x in lz:
        t.ok(x['connections_per_request_eager'] == 1.0, f'{x["store"]} {x["strategy"]} {x["tls"]}: eager opens a connection for every request')
        t.ok(x['connections_per_request_lazy'] <= 1.0, f'{x["store"]} {x["strategy"]} {x["tls"]}: lazy never opens more')
    return {'cells_rechecked': checked, 'deterministic_cells': det}


def t07_e5(t):
    b = load(RES / 'u4_scenario_b_wan_tls_e4_e5.json')
    e5 = b['e5']
    t.ok(len(e5) == 6, 'E5 on six stores')
    for st, row in e5.items():
        d = BUNDLE / 'stores' / f'{st}_k16'
        t.ok(row['policy_bytes'] == (d / 'policy.bin').stat().st_size and row['policy_gzip_bytes'] == (d / 'policy.bin.gz').stat().st_size,
             f'{st}: pulled sizes equal the store files')
        t.ok(row.get('pull_raw_total_ms_p50') and row.get('pull_gzip_total_ms_p50'), f'{st}: raw and gzip pulls measured')
        t.ok(len(row['N_star']) >= 5, f'{st}: N* for at least five certificate options')
    t.ok(len(b['epochs']) == 11 and all(len(v) == 3 for v in b['epochs'].values()), 'E(L) measured for 11 stores x L = 0, 1, 2')
    for st, v in b['epochs'].items():
        t.ok(v['2']['tier_bytes'] >= v['1']['tier_bytes'] == 0, f'{st}: tier bytes grow with L')
    return {'stores': list(e5)}


def t08_tiers_offline(t):
    off = load(WORK / 'tiers_offline.json')
    t.ok(len(off) == 11, 'offline tier analysis on 11 stores')
    for st, o in off.items():
        byL = o['by_L']
        t.ok(all(x['wrong_or_failed'] == 0 for x in byL), f'{st}: 0 wrong decisions for every L (cached tiers are sound)')
        t.ok(all(byL[i]['epoch_bytes'] <= byL[i + 1]['epoch_bytes'] for i in range(len(byL) - 1)), f'{st}: epoch bytes non-decreasing in L')
        t.ok(all(byL[i]['S2_round_trips'] >= byL[i + 1]['S2_round_trips'] - 1e-9 for i in range(len(byL) - 1)), f'{st}: S2 round trips non-increasing in L')
        t.ok(byL[-1]['S2_round_trips'] == 0 and byL[-1]['HYB_local_share'] == 1.0, f'{st}: every tier inlined -> 0 round trips, all local')
        ti = o.get('tier_identity') or {}
        t.ok(ti.get('checks', 0) > 0 and ti.get('mismatches') == 0, f'{st}: tier identity holds request by request ({ti.get("checks")} checks)')
        prof = ti.get('batch_level_profile', {}).get('S2', [])
        for x in byL:
            if x['L'] >= 1 and prof:
                t.ok(abs(sum(prof[x['L']:]) - x['S2_round_trips']) < 1e-3, f'{st}: S2 round trips at L={x["L"]} equal the tail sum of the profile')
    return {'stores': len(off), 'identity_checks': sum((o.get('tier_identity') or {}).get('checks', 0) for o in off.values())}


def t09_scenario_c(t):
    c = load(RES / 'u4_scenario_c_linux_concurrency.json')
    t.ok(c['pass'], 'Scenario C pass flag')
    t.ok(len(c['runs']) == 32, '32 runs (18 at 1 s, 12 at 10 s, 2 at 60 s)')
    t.ok(c['rejected_total'] == 0, '0 rejected certificates under live epochs')
    t.ok(c['cert_hier_on_schedule'] is True, 'Cert-Hier publishes every due epoch at every reader count')
    t.ok(c['steal_check']['runs_with_monitor'] == len(c['runs']), 'system monitor covers every run')
    t.ok(c['steal_check']['max_steal_pct'] is not None and c['steal_check']['max_steal_pct'] < 1.0, 'steal time below 1% in every run')
    for x in c['runs']:
        t.ok(x['gc'] is not None and x['gc'].get('pauses', 0) >= 0, f'{x["system"]} {x["period_ms"]} {x["readers"]}: GC log parsed')
        t.ok(x['run_queue'] is not None, f'{x["system"]} {x["period_ms"]} {x["readers"]}: run-queue samples present')
        due = max(1, x['seconds'] * 1000 // x['period_ms'] - (1 if x['period_ms'] == 1000 else 0))
        if x['system'] != 'balana-swap':
            t.ok(x['epochs_published'] >= due, f'{x["system"]} {x["period_ms"]} {x["readers"]}: every due epoch published')
        else:
            t.ok(x['epochs_published'] >= 1, f'balana-swap {x["period_ms"]} {x["readers"]}: at least one epoch published')
            t.ok(x['epochs_published'] >= due or any(s['system'] == 'balana-swap' and s['readers'] == x['readers'] and s['period_ms'] == x['period_ms']
                                                     for s in c['publication_shortfall']), f'balana-swap {x["period_ms"]} {x["readers"]}: a missed period is reported')
    t.ok((VMO / 'logs' / 'sysmon_c.csv').exists() and 'steal' in (VMO / 'logs' / 'sysmon_c.csv').read_text().splitlines()[0], 'sysmon_c.csv with a steal column')
    t.ok(len(list((VMO / 'logs').glob('gc_c_*.log'))) == 32, '32 GC logs')
    return {'runs': len(c['runs']), 'max_steal_pct': c['steal_check']['max_steal_pct']}


def t10_vm_state(t):
    w = load(WORK / 'window.json')
    rs = w['restore']
    t.ok(rs.get('all_five_up') is True, 'restore: five tutorhub containers Up (window.json)')
    pw = load(WORK / 'post_window_check.json')
    t.ok('PORT_8443_CLOSED' in rs.get('port_8443', '') or 'PORT_8443_CLOSED' in pw.get('port_8443', ''),
         'port 8443 closed after the window (window.json, else the read-only post-window check)')
    t.ok(pw.get('u4_processes') == 'NO_U4_PROCESS' and all(pw['containers'].get(n, '').startswith('Up') for n in TUTORHUB),
         'post-window check: five containers Up, no U4 process left')
    t.ok(pw.get('failsafe_log_bytes') == 0, 'the failsafe never had to fire')
    t.ok(rs.get('failsafe_removed') is True, 'restore: failsafe removed')
    t.ok(w['state'].get('compose_stop_rc') == 0 and rs.get('compose_start_rc') == 0, 'docker compose stop / start returned 0')
    live = {}
    if not OFFLINE:
        args = ['ssh', '-o', 'BatchMode=yes', '-o', 'ConnectTimeout=20', '-i', KEY, 'azureuser@20.205.110.97',
                "sudo -n docker ps --format '{{.Names}}|{{.Status}}'; echo ===; ss -tlnp 2>/dev/null | grep ':8443 ' || echo PORT_8443_CLOSED; echo ===; "
                "pgrep -fa '[U]3Net|[U]3Live|[U]3Balana|[p]irbench|[S]tandaloneVerifier|[u]4_vm.sh' || echo NO_U4_PROCESS"]
        r = subprocess.run(args, capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=90)
        parts = r.stdout.split('===')
        st = {}
        for ln in parts[0].splitlines():
            if '|' in ln:
                n, s = ln.split('|', 1)
                st[n.strip()] = s.strip()
        live = {'containers': st, 'port': parts[1].strip() if len(parts) > 1 else '', 'processes': parts[2].strip() if len(parts) > 2 else ''}
        t.ok(all(st.get(n, '').startswith('Up') for n in TUTORHUB), 'live: five tutorhub containers Up now')
        t.ok('PORT_8443_CLOSED' in live['port'], 'live: nothing listens on 8443')
        t.ok('NO_U4_PROCESS' in live['processes'], 'live: no U4 process left on the VM')
    paused = w['state'].get('tutorhub_paused_seconds')
    t.ok(paused is not None and paused < 3000, 'tutorhub paused less than the failsafe delay')
    return {'paused_seconds': paused, 'live': live}


def t11_e9(t):
    e = load(RES / 'u4_e9_simplepir_cgo_linux.json')
    pb = e['meta']['build_and_tests']
    t.ok(pb.get('tests_passed') == 15 and pb.get('tests_failed') == 0, '15/15 upstream SimplePIR tests with the C kernels')
    t.ok(e['all_recovered_byte_for_byte'], 'every measured shape recovered byte for byte')
    t.ok(e['shapes_measured'] >= 26, 'at least the 26 store configurations measured')
    rt = e['meta']['go_runtime']
    t.ok(rt.get('default_main', {}).get('cgo_kernel') is True and rt.get('g1_main', {}).get('cgo_kernel') is True, 'C kernels in use (cgo)')
    t.ok(rt.get('purego_g1', {}).get('cgo_kernel') is False, 'pure-Go control really is pure Go')
    t.ok(rt.get('g1_main', {}).get('gomaxprocs') == 1 and rt.get('default_main', {}).get('gomaxprocs') == 2, 'GOMAXPROCS 1 and 2 passes')
    bv = e['binary_vector_width']
    t.ok(bv['zmm_cgo'] == 0 and bv['ymm_cgo'] > 0 and bv['zmm_cgo512'] > 0 and bv['zmm_purego'] == 0, 'vector width of the binaries recorded (-march=native: ymm only)')
    s = e['summary']
    t.ok(s['answer_c_over_go_same_xeon (>= 0.1 ms)'] is not None and s['answer_c_xeon_over_go_i5 (>= 0.1 ms)'] is not None, 'speed-up factors computed')
    return {'shapes': e['shapes_measured'], 'summary': s}


def t12_report_inputs(t):
    for f in ('u4_scenario_a_cross_platform.json', 'u4_scenario_b_wan_tls_e4_e5.json', 'u4_scenario_c_linux_concurrency.json', 'u4_e9_simplepir_cgo_linux.json'):
        t.ok((RES / f).exists() and (RES / f).stat().st_size > 1000, f'results/{f} written')
    t.ok((VMO / 'logs' / 'sysmon_c.csv').exists() and (VMO / 'logs' / 'sysmon_e9.csv').exists() and (VMO / 'logs' / 'sysmon_a.csv').exists(),
         'sysmon logs of the clean-lab phases pulled')
    return {}


def t13_brief_numbers(t):
    """Facts the brief states, checked against the measurement (a mismatch is reported, not hidden)."""
    pre = load(WORK / 'prewindow.json')
    w = load(WORK / 'window.json')
    vm = pre['vm_info']
    t.ok('Xeon(R) Platinum 8370C' in vm['cpu_model'] and vm['nproc'] == 2, 'VM is 2 vCPU Xeon Platinum 8370C')
    t.ok('21.0.13' in vm['java'] and '1.75.0' in vm['rustc'] and '13.3.0' in vm['gcc'] and 'go1.22.2' in vm['go'], 'toolchain versions as briefed')
    t.ok('avx512f' in vm['flags_avx'], 'AVX-512 present on the VM CPU')
    clean = (w.get('vm_info_clean') or {}).get('mem_available_kb')
    t.ok(clean is not None, 'MemAvailable recorded in the clean lab')
    return {'mem_available_kb_clean': clean, 'brief_said_gib': 3.75, 'measured_gib': round(clean / 2 ** 20, 2) if clean else None}


TESTS = [('T01', 'seal and read-only trees', t01_seal), ('T02', 'hygiene', t02_hygiene), ('T03', 'Scenario A result', t03_scenario_a),
         ('T04', 'Scenario A raw files', t04_scenario_a_raw), ('T05', 'Scenario B result', t05_scenario_b), ('T06', 'Scenario B raw rows', t06_scenario_b_raw),
         ('T07', 'E5 and E(L)', t07_e5), ('T08', 'offline tiers', t08_tiers_offline), ('T09', 'Scenario C', t09_scenario_c),
         ('T10', 'VM restored', t10_vm_state), ('T11', 'E9 SimplePIR C kernels', t11_e9), ('T12', 'result files', t12_report_inputs),
         ('T13', 'brief facts', t13_brief_numbers)]


def main():
    sel = [a for a in ARGS if re.match(r'^T\d', a)]
    sel = set(','.join(sel).split(',')) if sel else None
    report = {'when': time.strftime('%Y-%m-%d %H:%M:%S'), 'offline': OFFLINE, 'tests': []}
    allok, total = True, 0
    for code, name, fn in TESTS:
        if sel and code not in sel:
            continue
        t = T()
        t0 = time.time()
        try:
            info = fn(t)
        except Exception as e:  # noqa: BLE001
            info = {'exception': repr(e)}
            t.fail.append('exception: ' + repr(e))
        ok = not t.fail
        allok &= ok
        total += t.n
        report['tests'].append({'code': code, 'name': name, 'pass': ok, 'checks': t.n, 'seconds': round(time.time() - t0, 1), 'failures': t.fail[:20], 'info': info})
        print(f'{code} {name:28s} {"PASS" if ok else "FAIL"} {t.n:6d} checks {time.time() - t0:6.1f} s' + ('' if ok else '  <- ' + '; '.join(t.fail[:3])), flush=True)
    report['checks'] = total
    report['pass'] = allok
    if not sel:
        (RES / 'u4_test_report.json').write_text(json.dumps(report, indent=1, ensure_ascii=False), encoding='utf-8')
    print(f'TOTAL {"PASS" if allok else "FAIL"} {sum(1 for x in report["tests"] if x["pass"])}/{len(report["tests"])} tests, {total} checks')
    return 0 if allok else 1


if __name__ == '__main__':
    sys.exit(main())
