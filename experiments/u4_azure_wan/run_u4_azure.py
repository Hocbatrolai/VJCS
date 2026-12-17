import sys; sys.dont_write_bytecode = True
r"""U4 orchestrator, Windows 11 side (Viet Nam) <-> Azure VM 20.205.110.97 (East Asia, Hong Kong).

    python -I -B -X utf8 run_u4_azure.py upload        pack the bundle + SimplePIR, copy to ~/u4_vjcs_bench, unpack
    python -I -B -X utf8 run_u4_azure.py prewindow     /opt/tutorhub still running: machine facts, Rust build,
                                                       Scenario A (correctness only, nice 19), SimplePIR build and
                                                       upstream tests (nice 19), smoke tests of C and of B over the WAN
    python -I -B -X utf8 run_u4_azure.py window        clean lab: failsafe, `docker compose stop`, verifier speed,
                                                       Scenario C, E9, Scenario B (server on the VM, client here),
                                                       and in `finally`: port 8443 closed, `docker compose start`,
                                                       five tutorhub containers Up, failsafe removed
    python -I -B -X utf8 run_u4_azure.py pull          copy out/ and logs/ of the VM to work/vm_out
    python -I -B -X utf8 run_u4_azure.py restore       the `finally` part alone (emergency use)

Only `docker compose stop` / `start` are used on /opt/tutorhub (never `down`, nothing is deleted).
Everything of U4 on the VM lives in ~/u4_vjcs_bench; every local file in 04_u4_azure/work.
"""
import io
import json
import os
import random
import re
import shutil
import subprocess
import tarfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
WORK = HERE / 'work'
BUNDLE = WORK / 'azure_bundle'
VMOUT = WORK / 'vm_out'
VMB = WORK / 'vm_b'
LOG = WORK / 'orchestrator_log.txt'
HOST, USER = '20.205.110.97', 'azureuser'
KEY = r'C:\Users\BA SANG\.ssh\azure_vps.pem'
REMOTE = '/home/azureuser/u4_vjcs_bench'
RB = REMOTE + '/bundle'
JAVA = r'C:\Program Files\Java\jdk-24\bin\java.exe'
SSH, SCP = shutil.which('ssh'), shutil.which('scp')
TUTORHUB = ['tutorhub-worker', 'tutorhub-core-api', 'tutorhub-caddy', 'tutorhub-whiteboard-runtime', 'tutorhub-postgres']
FAILSAFE_S = 3000            # the VM starts /opt/tutorhub by itself 50 minutes after the stop, whatever happens here
WINDOW_CAP_S = 2820          # 47 minutes: no new measurement starts after this

STORES11 = ['kmarket-hier', 'conference3', 'continue-a', 'gpms', 'itrust3-10', 'iam_identity_3_policies', 'iam_bundle',
            'iam_corpus_1729_identities', 'cedar_photoapp', 'uci_asof_first_150000_events', 'xacml_itrust3_40']
CONFIGS = [('B0-batch@k16', 'B0', '_k16', ''), ('S0@k2', 'S0', '_k2', ''), ('S1H@k16', 'S1H', '_k16', ''), ('S2@k16', 'S2', '_k16', ''),
           ('S1H@k16+root_inline', 'S1H', '_k16', '_ri'), ('S2@k16+root_inline', 'S2', '_k16', '_ri'),
           ('one-shot@k16', 'ONESHOT', '_k16', ''), ('one-shot@k16+root_inline', 'ONESHOT', '_k16', '_ri')]
E5 = ['itrust3-10', 'xacml_itrust3_40', 'gpms', 'continue-a', 'iam_bundle', 'iam_corpus_1729_identities']
N_KEEP, W_KEEP, N_COLD, W_COLD, ROUNDS, THREADS = 60, 5, 30, 3, 3, 12
EST_RT = {'B0': 4.5, 'S0': 11.0, 'S1H': 4.5, 'S2': 3.6, 'ONESHOT': 1.0, 'HYB': 0.7}


def say(*a):
    line = time.strftime('%H:%M:%S ') + ' '.join(str(x) for x in a)
    print(line, flush=True)
    with open(LOG, 'a', encoding='utf-8') as f:
        f.write(line + '\n')


def ssh(cmd, timeout=120, check=False):
    args = [SSH, '-o', 'BatchMode=yes', '-o', 'StrictHostKeyChecking=accept-new', '-o', 'ConnectTimeout=20',
            '-o', 'ServerAliveInterval=15', '-o', 'ServerAliveCountMax=8', '-i', KEY, f'{USER}@{HOST}', cmd]
    r = subprocess.run(args, capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=timeout)
    if check and r.returncode != 0:
        raise RuntimeError(f'ssh failed ({r.returncode}): {cmd}\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}')
    return r


def scp(src, dst, timeout=1800, recursive=False):
    args = [SCP, '-q', '-o', 'BatchMode=yes', '-o', 'StrictHostKeyChecking=accept-new', '-o', 'ConnectTimeout=20', '-i', KEY]
    if recursive:
        args.append('-r')
    r = subprocess.run(args + [src, dst], capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f'scp failed: {src} -> {dst}\n{r.stderr[-2000:]}')


def kill_tree(p):
    try:
        subprocess.run(['taskkill', '/T', '/F', '/PID', str(p.pid)], capture_output=True, timeout=30)
    except Exception:
        pass


def java_local(args, timeout, out_file=None):
    """U4Net on this machine: cwd = the bundle copy, relative ASCII paths only (non-ASCII project path)."""
    cmd = [JAVA, '-Xms512m', '-Xmx3g', '-cp', 'u3.jar;u4.jar', 'U4Net'] + [str(a) for a in args]
    p = subprocess.Popen(cmd, cwd=BUNDLE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        so, se = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        kill_tree(p)
        so, se = p.communicate()
        say('TIMEOUT local java', args[0], 'after', timeout, 's')
        return None, se.decode('utf-8', 'replace')
    if out_file is not None:
        Path(out_file).write_bytes(so)
    return so.decode('utf-8', 'replace'), se.decode('utf-8', 'replace')


# ------------------------------------------------------------------ upload
def tar_add_bytes(t, name, data, mode=0o644):
    ti = tarfile.TarInfo(name)
    ti.size = len(data)
    ti.mode = mode
    ti.mtime = int(time.time())
    t.addfile(ti, io.BytesIO(data))


def pack():
    shutil.copyfile(HERE / 'src' / 'vm' / 'u4_vm.sh', BUNDLE / 'u4_vm.sh')
    shutil.copyfile(HERE / 'src' / 'vm' / 'bench_frames.sh', BUNDLE / 'bench_frames.sh')
    keep = ['BUNDLE_INFO.json', 'README_AZURE_VI.md', 'SHA256SUMS', 'e6.tar.gz', 'run_azure_scenarios.sh', 'run_wan_client_windows.py',
            'stores.tar.gz', 'u3.jar', 'u3_balana.jar', 'u4.jar', 'bench_frames.sh', 'u4_vm.sh']
    dirs = ['engines', 'golden', 'src', 'streams', 'frames']
    bpath = WORK / 'upload_bundle.tar.gz'
    with tarfile.open(bpath, 'w:gz', compresslevel=6) as t:
        for f in keep:
            data = (BUNDLE / f).read_bytes()
            if f.endswith('.sh'):
                data = data.replace(b'\r\n', b'\n')
            tar_add_bytes(t, 'bundle/' + f, data, 0o755 if f.endswith('.sh') else 0o644)
        for d in dirs:
            for p in sorted((BUNDLE / d).rglob('*')):
                if p.is_file():
                    tar_add_bytes(t, 'bundle/' + p.relative_to(BUNDLE).as_posix(), p.read_bytes())
    # SimplePIR: upstream tree (read-only source, .git left out), pirbench of U3, the shapes of U3's run
    U3 = PROJECT / '03_u3_systems'
    SRC = PROJECT / '01_external_data' / 'pir' / 'simplepir'
    ppath = WORK / 'upload_pir.tar'
    rows = json.loads((U3 / 'work' / 'pir' / 'in_default.json').read_text(encoding='utf-8'))
    g1 = json.loads((U3 / 'work' / 'pir' / 'in_gomaxprocs1.json').read_text(encoding='utf-8'))
    split = {'in_default_main.json': [r for r in rows if not r['id'].startswith('iam_corpus_1729@')],
             'in_default_corpus16.json': [r for r in rows if r['id'] == 'iam_corpus_1729@k16'],
             'in_default_corpus2.json': [r for r in rows if r['id'] == 'iam_corpus_1729@k2'],
             'in_g1_main.json': [r for r in g1 if r['id'] != 'iam_corpus_1729@k2'],
             'in_g1_corpus2.json': [r for r in g1 if r['id'] == 'iam_corpus_1729@k2']}
    assert sum(len(v) for k, v in split.items() if k.startswith('in_default')) == len(rows)
    assert sum(len(v) for k, v in split.items() if k.startswith('in_g1')) == len(g1)
    with tarfile.open(ppath, 'w') as t:
        for p in sorted(SRC.rglob('*')):
            rel = p.relative_to(SRC).as_posix()
            if p.is_file() and not rel.startswith('.git/') and rel != '.git':
                tar_add_bytes(t, 'pir_cgo/simplepir/' + rel, p.read_bytes(), 0o755 if rel.endswith('.sh') else 0o644)
        pb = U3 / 'src' / 'go' / 'pirbench'
        for p in sorted(pb.glob('*.go')):
            tar_add_bytes(t, 'pir_cgo/pirbench/' + p.name, p.read_bytes())
        gomod = (pb / 'go.mod').read_text(encoding='utf-8')
        gomod = re.sub(r'replace github.com/ahenzinger/simplepir => \S+', 'replace github.com/ahenzinger/simplepir => ../simplepir', gomod)
        tar_add_bytes(t, 'pir_cgo/pirbench/go.mod', gomod.encode('utf-8'))
        for name, v in split.items():
            tar_add_bytes(t, 'pir_cgo/' + name, json.dumps(v, indent=1).encode('utf-8'))
    return bpath, ppath


def upload():
    bpath, ppath = pack()
    say('packed', bpath.name, bpath.stat().st_size, 'bytes;', ppath.name, ppath.stat().st_size, 'bytes')
    ssh(f'mkdir -p {REMOTE}', check=True)
    t0 = time.time()
    scp(str(bpath), f'{USER}@{HOST}:{REMOTE}/upload_bundle.tar.gz')
    t1 = time.time()
    scp(str(ppath), f'{USER}@{HOST}:{REMOTE}/upload_pir.tar')
    say('uploaded in', round(t1 - t0, 1), 's (bundle,', round(bpath.stat().st_size * 8 / (t1 - t0) / 1e6, 1), 'Mbit/s scp upstream)')
    r = ssh(f'cd {REMOTE} && tar -xzf upload_bundle.tar.gz && tar -xf upload_pir.tar && rm -f upload_bundle.tar.gz upload_pir.tar && '
            f'cd bundle && chmod +x u4_vm.sh bench_frames.sh run_azure_scenarios.sh && ls | tr "\\n" " " && du -sh {REMOTE}', check=True)
    say('unpacked:', r.stdout.strip())
    (WORK / 'upload.json').write_text(json.dumps({'bundle_tar_bytes': bpath.stat().st_size, 'pir_tar_bytes': ppath.stat().st_size,
                                                  'scp_seconds_bundle': round(t1 - t0, 1), 'when': time.strftime('%Y-%m-%d %H:%M:%S')},
                                                 indent=1), encoding='utf-8')


# ------------------------------------------------------------------ phases on the VM
def remote_phase(name, cmd, budget, kill_pattern=None):
    """Start `cmd` detached on the VM (setsid nohup; it survives a dropped SSH session), wait for it up to
    `budget` seconds, and return (rc, tail of its log).  On overrun the phase is killed."""
    start = (f"cd {RB} && rm -f out/phase_{name}.rc && (setsid nohup bash -c '{cmd} > logs/phase_{name}.log 2>&1; "
             f"echo $? > out/phase_{name}.rc' > /dev/null 2>&1 < /dev/null &) ; echo started")
    ssh(start, check=True)
    say('phase', name, 'started on the VM:', cmd)
    t0 = time.time()
    while True:
        left = budget - (time.time() - t0)
        if left <= 0:
            break
        try:
            r = ssh(f"cd {RB}; for i in $(seq 1 {int(min(left, 300) // 2)}); do [ -f out/phase_{name}.rc ] && break; sleep 2; done; "
                    f"cat out/phase_{name}.rc 2>/dev/null", timeout=int(min(left, 300)) + 60)
            if r.stdout.strip():
                rc = int(r.stdout.strip().split()[-1])
                tail = ssh(f'tail -n 60 {RB}/logs/phase_{name}.log').stdout
                say('phase', name, 'rc', rc, 'in', round(time.time() - t0, 1), 's')
                return rc, tail
        except subprocess.TimeoutExpired:
            say('phase', name, 'wait: ssh timeout, retrying')
        except Exception as e:  # noqa: BLE001
            say('phase', name, 'wait error', e)
            time.sleep(5)
    say('phase', name, 'OVER BUDGET', budget, 's: stopping it')
    if kill_pattern:
        ssh(f"pkill -f '{kill_pattern}'; pkill -f '[u]4_vm.sh {name}'")     # patterns are bracketed at the call sites
    return None, ssh(f'tail -n 60 {RB}/logs/phase_{name}.log').stdout


def tutorhub_status():
    r = ssh("sudo -n docker ps -a --format '{{.Names}}|{{.Status}}'")
    st = {}
    for ln in r.stdout.splitlines():
        if '|' in ln:
            n, s = ln.split('|', 1)
            st[n.strip()] = s.strip()
    return st


def all_up(st):
    return all(st.get(n, '').startswith('Up') for n in TUTORHUB)


# ------------------------------------------------------------------ pre-window (tutorhub running)
def smoke_b():
    r = ssh(f'cd {RB} && ./u4_vm.sh smoke_b 75', timeout=120, check=True)
    m = re.search(r'PIN ([0-9a-f]{64})', r.stdout)
    if not m:
        raise RuntimeError('smoke server gave no pin:\n' + r.stdout + r.stderr)
    pin = m.group(1)
    say('smoke server ready, pin', pin[:16], '...')
    VMB.mkdir(parents=True, exist_ok=True)
    out, err = java_local(['wan', HOST, 8443, pin, 4, '/file?s=kmarket-hier_k16&f=policy.bin'], 120, VMB / 'smoke_wan.json')
    cells = ['kmarket-hier_k16|S2|_ri|cold|5|1|smoke|lazy|1|smoke', 'cedar_photoapp_k16|ONESHOT||keepalive|5|1|smoke|eager|0|smoke',
             'iam_identity_3_policies_k16|HYB|_ri|keepalive|5|1|smoke|eager|2|smoke', 'kmarket-hier_k16|B0||resumed|5|1|smoke|eager|0|smoke']
    (VMB / 'smoke.cells').write_text('\n'.join(cells) + '\n', encoding='utf-8')
    shutil.copyfile(VMB / 'smoke.cells', BUNDLE / 'smoke.cells')
    java_local(['e4x', 'stores', HOST, 8443, pin, 'smoke.cells', 'smoke_wan_e4.out', 4], 180)
    rows = [json.loads(x) for x in (BUNDLE / 'smoke_wan_e4.out').read_text(encoding='utf-8').splitlines() if x.strip()]
    (BUNDLE / 'smoke.cells').unlink()
    shutil.move(str(BUNDLE / 'smoke_wan_e4.out'), VMB / 'smoke_wan_e4.jsonl')
    errs = [r for r in rows if 'error' in r or r.get('wrong') or r.get('failed') or r.get('cert_rejected')]
    w = json.loads(out) if out else {}
    say('smoke B over the WAN: cells', len(rows), 'problems', len(errs), '| ping p50 ms', w.get('https_ping_rtt_ms', {}).get('p50'),
        '| TCP connect p50 ms', w.get('tcp_connect_ms', {}).get('p50'))
    ssh(f'cd {RB} && [ -f out/smoke_b.pid ] && kill $(cat out/smoke_b.pid) 2>/dev/null; sleep 1; ./u4_vm.sh port8443')
    return {'cells': len(rows), 'problems': len(errs), 'wan': w, 'rows': [{k: v for k, v in r.items() if k != 'per_request'} for r in rows]}


def prewindow():
    res = {'when': time.strftime('%Y-%m-%d %H:%M:%S'), 'tutorhub_before': tutorhub_status()}
    say('tutorhub before:', res['tutorhub_before'])
    r = ssh(f'cd {RB} && ./u4_vm.sh info', check=True)
    res['vm_info'] = json.loads(r.stdout)
    say('VM:', res['vm_info']['cpu_model'], res['vm_info']['java'], res['vm_info']['rustc'], '| AVX:', res['vm_info']['flags_avx'][:80])
    rc, tail = remote_phase('setup', './u4_vm.sh setup', 600)
    res['setup'] = {'rc': rc, 'tail': tail}
    rc, tail = remote_phase('scenario_a', './u4_vm.sh scenario_a', 1800)
    res['scenario_a'] = {'rc': rc, 'tail': tail}
    say('Scenario A:', tail.strip().splitlines()[-1] if tail.strip() else '?')
    rc, tail = remote_phase('pir_build', './u4_vm.sh pir_build', 1500)
    res['pir_build'] = {'rc': rc, 'tail': tail}
    say('SimplePIR build/tests:', tail.strip().splitlines()[-2:] if tail.strip() else '?')
    r = ssh(f'cd {RB} && ./u4_vm.sh smoke_c', timeout=180)
    res['smoke_c'] = r.stdout.strip()[:600]
    say('smoke C:', res['smoke_c'][:160])
    res['smoke_b'] = smoke_b()
    res['tutorhub_after'] = tutorhub_status()
    (WORK / 'prewindow.json').write_text(json.dumps(res, indent=1), encoding='utf-8')
    say('prewindow done; tutorhub after:', res['tutorhub_after'])


# ------------------------------------------------------------------ Scenario B (client here)
def e4_specs(rnd):
    specs = []
    for st in STORES11:
        for label, strat, kdir, var in CONFIGS:
            for tls in ('cold', 'resumed', 'keepalive'):
                n, w = (N_KEEP, W_KEEP) if tls == 'keepalive' else (N_COLD, W_COLD)
                specs.append((st + kdir, strat, var, tls, n, w, label, 'eager', 1 if var == '_ri' else 0))
        for strat in ('S1H', 'S2'):                                   # lazy connect (U3, line 435)
            for tls in ('cold', 'resumed'):
                specs.append((st + '_k16', strat, '_ri', tls, N_COLD, W_COLD, f'{strat}@k16+root_inline+lazy', 'lazy', 1))
        for strat in ('S1H', 'S2'):                                   # two inlined tiers
            specs.append((st + '_k16', strat, '_ri', 'keepalive', N_KEEP, W_KEEP, f'{strat}@k16+L2', 'eager', 2))
            specs.append((st + '_k16', strat, '_ri', 'cold', N_COLD, W_COLD, f'{strat}@k16+L2+lazy', 'lazy', 2))
        for L in (1, 2):                                              # hybrid: local first, else one-shot
            specs.append((st + '_k16', 'HYB', '_ri', 'keepalive', N_KEEP, W_KEEP, f'HYB@k16+L{L}', 'eager', L))
            specs.append((st + '_k16', 'HYB', '_ri', 'cold', N_COLD, W_COLD, f'HYB@k16+L{L}+lazy', 'lazy', L))
    rng = random.Random(4000 + rnd)
    rng.shuffle(specs)

    def est(s):            # longest first (fewer idle threads at the end of a round)
        return s[4] * (EST_RT[s[1]] + (0 if s[3] == 'keepalive' else 2))

    specs.sort(key=est, reverse=True)
    return ['|'.join(str(x) for x in s + (f'R{rnd}',)) for s in specs], sum(est(s) for s in specs)


def scenario_b(deadline):
    res = {'host': HOST, 'port': 8443, 'threads': THREADS, 'requests': {'keepalive': N_KEEP, 'cold_resumed': N_COLD},
           'warm': {'keepalive': W_KEEP, 'cold_resumed': W_COLD}}
    r = ssh(f'cd {RB} && ./u4_vm.sh server_b 1800', timeout=180, check=True)
    m = re.search(r'PIN ([0-9a-f]{64})', r.stdout)
    if not m or 'READY' not in r.stdout:
        raise RuntimeError('server gave no pin / READY:\n' + r.stdout + r.stderr)
    pin = m.group(1)
    res['pin'] = pin
    res['server_ready_line'] = [x for x in r.stdout.splitlines() if 'READY' in x][0]
    say('B server ready:', res['server_ready_line'][:90])
    VMB.mkdir(parents=True, exist_ok=True)
    big = '/file?s=iam_corpus_1729_identities_k16&f=policy.bin'
    out, err = java_local(['wan', HOST, 8443, pin, 60, big], 600, VMB / 'wan_start.json')
    res['wan_start_ok'] = out is not None
    say('WAN start: done' if out else 'WAN start: FAILED ' + (err or '')[-300:])
    ep_args = [f'{s}_k16:0,1,2' for s in STORES11]
    out, err = java_local(['epochs', 'stores', HOST, 8443, pin, '../vm_b/epochs.jsonl', 5] + ep_args, 900)
    say('epochs E(L):', 'done' if out is not None else 'FAILED ' + (err or '')[-300:])
    res['rounds'] = []
    for rnd in range(1, ROUNDS + 1):
        if time.time() > deadline - 360:
            say('round', rnd, 'not started: window cap')
            break
        specs, est = e4_specs(rnd)
        cf = BUNDLE / f'e4_round{rnd}.cells'
        cf.write_text('\n'.join(specs) + '\n', encoding='utf-8')
        t0 = time.time()
        say('E4 round', rnd, 'cells', len(specs), 'estimated', round(est * 0.036 / THREADS), 's at 36 ms')
        out, err = java_local(['e4x', 'stores', HOST, 8443, pin, cf.name, f'../vm_b/e4_round{rnd}.jsonl', THREADS],
                              max(240, int(deadline - time.time() - 200)))
        cf.unlink()
        rows = [json.loads(x) for x in (VMB / f'e4_round{rnd}.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()] \
            if (VMB / f'e4_round{rnd}.jsonl').exists() else []
        bad = sum(1 for x in rows if 'error' in x)
        wrong = sum(x.get('wrong', 0) + x.get('failed', 0) for x in rows)
        res['rounds'].append({'round': rnd, 'cells_planned': len(specs), 'cells_written': len(rows), 'errors': bad, 'wrong_or_failed': wrong,
                              'seconds': round(time.time() - t0, 1), 'completed': out is not None, 'stderr_tail': (err or '')[-800:]})
        say('E4 round', rnd, 'cells', len(rows), 'errors', bad, 'wrong/failed', wrong, 'in', round(time.time() - t0, 1), 's')
    with open(VMB / 'e5.jsonl', 'w', encoding='utf-8') as f:
        for st in E5:
            for fn in ('policy.bin', 'policy.bin.gz'):
                if time.time() > deadline - 120:
                    break
                out, err = java_local(['fetch', HOST, 8443, pin, f'/file?s={st}_k16&f={fn}', 10], 300)
                if out:
                    d = json.loads(out.strip().splitlines()[-1])
                    d['store'], d['file'] = st, fn
                    f.write(json.dumps(d) + '\n')
                    say('E5', st, fn, 'p50 ms', d['total_ms']['p50'], 'body Mbit/s p50', d['body_mbit_s']['p50'])
    out, err = java_local(['wan', HOST, 8443, pin, 60, big], 600, VMB / 'wan_end.json')
    res['wan_end_ok'] = out is not None
    say('WAN end:', 'done' if out else 'FAILED')
    r = ssh(f'cd {RB} && ./u4_vm.sh stop_b', timeout=60)
    res['stop_b'] = r.stdout.strip()
    return res


# ------------------------------------------------------------------ the clean-lab window
def restore(state):
    """The `finally` of the window: port 8443 closed, tutorhub started, five containers Up, failsafe removed."""
    rec = {'started': time.strftime('%Y-%m-%d %H:%M:%S')}
    for attempt in range(3):
        try:
            ssh(f'cd {RB} && ./u4_vm.sh stop_b', timeout=60)
            # bracketed first letters: a pattern must not match the command line of the shell that runs it
            r = ssh("pkill -f '[U]3Net server'; pkill -f '[U]3Live closed'; pkill -f '[U]3Balana closed'; pkill -f '[p]irbench'; "
                    "pkill -f '[S]tandaloneVerifier bench'; sleep 1; ss -tlnp 2>/dev/null | grep ':8443 ' || echo PORT_8443_CLOSED", timeout=60)
            rec['port_8443'] = r.stdout.strip()
            t0 = time.time()
            r = ssh('cd /opt/tutorhub && sudo -n docker compose start', timeout=300)
            rec['compose_start_rc'] = r.returncode
            rec['compose_start_output'] = (r.stdout + r.stderr)[-1500:]
            rec['compose_start_s'] = round(time.time() - t0, 1)
            state['docker_started_at'] = time.time()
            time.sleep(15)
            for _ in range(8):
                st = tutorhub_status()
                if all_up(st):
                    break
                time.sleep(10)
            rec['tutorhub'] = st
            rec['all_five_up'] = all_up(st)
            break
        except Exception as e:  # noqa: BLE001
            rec.setdefault('errors', []).append(repr(e))
            time.sleep(10)
    try:
        fs = state.get('failsafe_pid')
        if fs:
            ssh(f'kill -TERM -- -{fs} 2>/dev/null; sleep 0.5; ps -o pid,cmd -g {fs} 2>/dev/null | tail -n +2 || true', timeout=30)
            r = ssh(f'ps -o pid,cmd -g {fs} 2>/dev/null | tail -n +2', timeout=30)
            rec['failsafe_removed'] = r.stdout.strip() == ''
    except Exception as e:  # noqa: BLE001
        rec.setdefault('errors', []).append('failsafe: ' + repr(e))
    rec['finished'] = time.strftime('%Y-%m-%d %H:%M:%S')
    say('RESTORE:', 'all five Up' if rec.get('all_five_up') else 'NOT ALL UP', rec.get('tutorhub'), '|', rec.get('port_8443'))
    return rec


def window():
    state = {'window_started': time.strftime('%Y-%m-%d %H:%M:%S')}
    res = {'state': state}
    st = tutorhub_status()
    res['tutorhub_before'] = st
    if not all_up(st):
        raise SystemExit('tutorhub is not fully Up before the window; nothing done: ' + json.dumps(st))
    r = ssh(f"(setsid nohup bash -c 'sleep {FAILSAFE_S}; cd /opt/tutorhub && sudo -n docker compose start; date' > {REMOTE}/failsafe.log 2>&1 "
            f"< /dev/null & echo $! > {REMOTE}/failsafe.pid); sleep 0.3; cat {REMOTE}/failsafe.pid", check=True)
    state['failsafe_pid'] = r.stdout.strip().splitlines()[-1]
    say('failsafe armed on the VM: pid', state['failsafe_pid'], f'(starts tutorhub after {FAILSAFE_S} s)')
    t_window = time.time()
    deadline = t_window + WINDOW_CAP_S
    try:
        t0 = time.time()
        r = ssh('cd /opt/tutorhub && sudo -n docker compose stop', timeout=300)
        state['docker_stopped_at'] = time.time()
        state['compose_stop_s'] = round(time.time() - t0, 1)
        state['compose_stop_rc'] = r.returncode
        state['compose_stop_output'] = (r.stdout + r.stderr)[-1500:]
        res['tutorhub_stopped'] = tutorhub_status()
        say('docker compose stop rc', r.returncode, 'in', state['compose_stop_s'], 's; now:', res['tutorhub_stopped'])
        time.sleep(20)
        res['vm_info_clean'] = json.loads(ssh(f'cd {RB} && ./u4_vm.sh info', check=True).stdout)
        say('clean lab: MemAvailable', res['vm_info_clean']['mem_available_kb'], 'kB; load', res['vm_info_clean']['loadavg'])
        rc, tail = remote_phase('bench', './u4_vm.sh bench', 480, '[S]tandaloneVerifier bench')
        res['bench'] = {'rc': rc, 'tail': tail[-1500:]}
        rc, tail = remote_phase('scenario_c', './u4_vm.sh scenario_c', 1020, '[U]3Live closed|[U]3Balana closed')
        res['scenario_c'] = {'rc': rc, 'tail': tail[-3000:]}
        rc, tail = remote_phase('e9', './u4_vm.sh e9', 720, '[p]irbench')
        res['e9'] = {'rc': rc, 'tail': tail[-2000:]}
        if time.time() < deadline - 420:
            res['b'] = scenario_b(deadline)
        else:
            res['b'] = {'skipped': 'window cap reached before Scenario B'}
            say('Scenario B skipped: window cap')
    except Exception as e:  # noqa: BLE001
        res['exception'] = repr(e)
        say('EXCEPTION in the window:', repr(e))
    finally:
        res['restore'] = restore(state)
        if state.get('docker_stopped_at') and state.get('docker_started_at'):
            state['tutorhub_paused_seconds'] = round(state['docker_started_at'] - state['docker_stopped_at'], 1)
        state['window_seconds'] = round(time.time() - t_window, 1)
        (WORK / 'window.json').write_text(json.dumps(res, indent=1, default=str), encoding='utf-8')
        say('window finished: tutorhub paused', state.get('tutorhub_paused_seconds'), 's; window', state['window_seconds'], 's')


def pull():
    VMOUT.mkdir(parents=True, exist_ok=True)
    r = ssh(f'cd {REMOTE} && tar -czf /tmp/u4_vm_out.tgz bundle/out bundle/logs pir_cgo/build_log.txt pir_cgo/upstream_tests_cgo_log.txt '
            f'failsafe.log 2>/dev/null; ls -la /tmp/u4_vm_out.tgz', timeout=300)
    say(r.stdout.strip())
    scp(f'{USER}@{HOST}:/tmp/u4_vm_out.tgz', str(VMOUT / 'u4_vm_out.tgz'))
    ssh('rm -f /tmp/u4_vm_out.tgz')
    with tarfile.open(VMOUT / 'u4_vm_out.tgz') as t:
        for m in t.getmembers():
            if m.name.startswith('/') or '..' in Path(m.name).parts:
                raise RuntimeError('unsafe member ' + m.name)
        t.extractall(VMOUT, filter='data')
    (VMOUT / 'u4_vm_out.tgz').unlink()
    say('pulled to', VMOUT)


def main():
    WORK.mkdir(exist_ok=True)
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'upload':
        upload()
    elif cmd == 'prewindow':
        prewindow()
    elif cmd == 'window':
        window()
    elif cmd == 'pull':
        pull()
    elif cmd == 'restore':
        st = {}
        if (Path(REMOTE).name and (WORK / 'window.json').exists()):
            st['failsafe_pid'] = json.loads((WORK / 'window.json').read_text(encoding='utf-8')).get('state', {}).get('failsafe_pid')
        print(json.dumps(restore(st), indent=1))
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
