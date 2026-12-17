import sys; sys.dont_write_bytecode = True
r"""U3.2 / Checkpoint 2b -- E6: concurrent readers with a live epoch publisher, against a
monolithic PDP that reloads its policy, and the M/G/1 comparison.

Policy: iTrust3-40 (2,560 rules, 2.2 MB of XACML).  Epoch e flips the effect of one rule (a
synthetic edit stream: the policy has no real history).

  cert-hier       U3Live: readers prove (S1H) and verify against an immutable page store; the publisher adds
                  the dirty pages of the epoch, signs the manifest, extends the RFC 9162 log, has the checkpoint
                  cosigned and swaps one reference.  Readers take no lock.
  balana-rwlock   WSO2 Balana 1.2.29 behind a fair read-write lock; a reload parses the edited policy under the
                  write lock (the "server vacation").
  balana-swap     the same engine, the new PDP built beside the old one and swapped atomically (no vacation;
                  kept to be fair to a well-engineered monolithic PDP).

Closed loop: 1..32 readers, publisher period 1 s, 10 s, 60 s.  Open loop: one server thread, Poisson
arrivals at utilisation 0.2 / 0.5 / 0.8, compared with the Pollaczek-Khinchine mean, with the M/G/1
queue under non-preemptive server interruptions (periodic reloads), with a discrete-event simulation
of that model, and with the classical multiple-vacation decomposition.

Output: results/u3_e6_concurrency_and_mg1.json
Run:    python -I -B -X utf8 run_u32_e6_concurrency.py [quick]      (needs build_u3_stores.py first)
"""
import collections
import json
import math
import os
import random
import re
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u3_common as U  # noqa: E402
import u3_harness as H  # noqa: E402
import u3_net as N  # noqa: E402
import u3_stores as ST  # noqa: E402
import u3_wire as W  # noqa: E402

C, K, A = U.C, U.K, U.A
QUICK = 'quick' in sys.argv[1:]
OUT = U.RESULTS / ('u3_e6_concurrency_and_mg1_quick.json' if QUICK else 'u3_e6_concurrency_and_mg1.json')
E6 = U.WORK / 'e6'
EPOCHS = 8 if QUICK else 42
ENGINES = U.WORK / 'java' / 'engines'
ENG_REL = '../../../Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027/CLAUDE_PRO_KIT/22_VJCS_Q1_UPGRADE/03_engines'
BALANA_CP = ENG_REL + '/balana_jars/*' + os.pathsep + 'java/engines'
STORE = 'xacml_itrust3_40_k16'
JVM = ['-Xms2g', '-Xmx6g']


def say(*a):
    print(*a, flush=True)


def build_epochs():
    """Epoch files for both systems from one cumulative edit stream."""
    import u1_engines as G
    import u2_workloads as WL
    E6.mkdir(parents=True, exist_ok=True)
    path = C.DATA / 'xacml_policies_xpa' / 'itrust3-40.xml'
    text = path.read_text(encoding='utf-8')
    ids = re.findall(r'<Rule Effect="Permit" RuleId="(rule_\d+)">', text)
    cnt = collections.Counter(ids)
    uniq = [i for i in ids if cnt[i] == 1]
    rng = random.Random(U.SEED + 61)
    picks = rng.sample(uniq, EPOCHS)
    edits = [(f'<Rule Effect="Permit" RuleId="{r}">', f'<Rule Effect="Deny" RuleId="{r}">') for r in picks]
    (E6 / 'edits.txt').write_text('\n'.join(a + '\t' + b for a, b in edits) + '\n', encoding='utf-8')
    (E6 / 'policy_base.xml').write_text(text, encoding='utf-8', newline='')
    tree = C.compile_files([path], name='itrust3-40')
    xi = frozenset(k for k in tree.keys if not k.selector and k.attr_id.endswith(('subject-id', 'action-id')))
    reqs = C.requests(tree, xi, 150) + WL.W3(tree, xi).requests(150)
    (E6 / 'requests.txt').write_text('\n'.join(G.xml_of(r, tree) for r in reqs) + '\n', encoding='utf-8')
    s1d = U.load(U.RESULTS / 'u3_stores_built.json')['stores'][STORE]['s1h_bit_is_s1d']
    recs, seen, stats = [], set(), []
    cur = text
    for e in range(EPOCHS + 1):
        if e:
            assert edits[e - 1][0] in cur
            cur = cur.replace(*edits[e - 1])
            p = E6 / 'policy_epoch.xml'
            p.write_text(cur, encoding='utf-8', newline='')
            tree = C.compile_files([p], name='itrust3-40')
        t0 = time.perf_counter()
        eng = C.Engine(tree, xi, 16, 'ii')
        st = ST.Store2.of_engine(eng, 'itrust3-40@k16', 'xacml-3.0', s1d=s1d)
        man = st.manifest(epoch=e + 1, recorded_at=ST.RECORDED_AT + e)
        new = [h for h in st.pages if h not in seen]
        recs.append(b'M' + man)
        if e:
            recs += [b'P' + h + st.pages[h] for h in sorted(new)]
            stats.append({'epoch': e + 1, 'dirty_pages': len(new), 'dirty_bytes': sum(len(st.pages[h]) for h in new),
                          'pages': len(st.pages), 'manifest_bytes': len(man), 'python_rebuild_seconds': round(time.perf_counter() - t0, 3)})
        else:
            base = {h for h, _ in ((r[:32], r[32:]) for r in W.records(N.STORES / STORE / 'pages.bin'))}
            assert base == set(st.pages), 'the store on disk is not epoch 1 of this edit stream'
        seen |= set(st.pages)
    W.write_records(E6 / 'epochs.bin', recs)
    d = [s['dirty_pages'] for s in stats]
    return {'epochs': EPOCHS, 'edit': 'the effect of one rule (unique RuleId, seeded choice) flips from Permit to Deny',
            'policy_bytes': len(text.encode('utf-8')), 'index_pages': stats[-1]['pages'],
            'dirty_pages_per_epoch': {'mean': round(sum(d) / len(d), 2), 'min': min(d), 'max': max(d)},
            'dirty_bytes_per_epoch_mean': round(sum(s['dirty_bytes'] for s in stats) / len(stats), 1),
            'manifest_bytes': stats[-1]['manifest_bytes'], 'pages_accumulated_after_all_epochs': len(seen),
            'requests': len(reqs)}


def run(system, mode, x, period_ms, seconds):
    """One JVM run; x = readers (closed) or arrival rate per second (open)."""
    if system == 'cert-hier':
        cmd = ['java', *JVM, '-cp', 'java/net', 'U3Live', mode, 'stores/' + STORE, 'e6/epochs.bin', str(x), str(period_ms), str(seconds)]
    else:
        cmd = ['java', *JVM, '-Dfile.encoding=UTF-8', '-cp', BALANA_CP, 'U3Balana', mode, 'e6/policy_base.xml', 'e6/requests.txt',
               'e6/edits.txt', 'e6/scratch_policy.xml', system.split('-')[1], str(x), str(period_ms), str(seconds)]
    r = subprocess.run(cmd, cwd=U.WORK, capture_output=True, timeout=seconds + 300)
    js = [ln for ln in r.stdout.decode('utf-8', 'replace').split('\n') if ln.startswith('{')]
    if r.returncode or not js:
        raise RuntimeError(f'{system} {mode} failed: ' + r.stderr.decode('utf-8', 'replace')[-1500:])
    return json.loads(js[-1])


def us(d, keys=('p50', 'p95', 'p99', 'p999', 'mean', 'max')):
    return None if d is None else {k: round(d[k] / 1000.0, 2) for k in keys if k in d}


def closed_row(j):
    return {'system': j['system'], 'readers': j['readers'], 'period_ms': j['period_ms'], 'seconds': j['seconds'],
            'throughput_per_s': j['throughput_per_s'], 'completed': j['completed'], 'rejected': j.get('rejected', 0),
            'latency_us': us(j['sojourn_ns']), 'epochs_published': j.get('publishes', j.get('reloads')),
            'publish_or_reload_ms': None if (j.get('publish_ns') or j.get('reload_ns')) is None else
            {k: round(v / 1e6, 3) for k, v in (j.get('publish_ns') or j.get('reload_ns')).items() if k in ('p50', 'mean', 'max')},
            'publish_or_reload_cpu_ms_mean': None if (j.get('publish_cpu_ns') or j.get('reload_cpu_ns')) is None else
            round((j.get('publish_cpu_ns') or j.get('reload_cpu_ns'))['mean'] / 1e6, 3),
            'pages_added_per_epoch_mean': (j.get('pages_added') or {}).get('mean'),
            'bundle_verify_ms_mean': None if j.get('bundle_verify_ns') is None else round(j['bundle_verify_ns']['mean'] / 1e6, 3)}


# ------------------------------------------------------------------ M/G/1
def simulate(lam, s_mean, s_m2, v, period, n, seed):
    """Lindley recursion of an M/G/1 queue whose server is taken, every `period`, for a time v as soon as
    the job in service ends (non-preemptive).  Service times: log-normal with the measured two moments."""
    rng = random.Random(seed)
    sigma2 = math.log(max(s_m2 / (s_mean * s_mean), 1.0000001))
    mu = math.log(s_mean) - sigma2 / 2
    sg = math.sqrt(sigma2)
    t, free, k, waits = 0.0, 0.0, 1, []
    for _ in range(n):
        t += rng.expovariate(lam)
        # reloads that become due before this job can start take the server first
        while period and k * period <= max(t, free):
            free = max(free, k * period) + v
            k += 1
        start = max(t, free)
        waits.append(start - t)
        free = start + rng.lognormvariate(mu, sg)
    waits.sort()
    return {'mean': sum(waits) / n, 'p50': waits[n // 2], 'p95': waits[int(0.95 * n)], 'p99': waits[int(0.99 * n)]}


def model_row(j, period_ms):
    lam = j['completed'] / j['seconds'] / 1e9                      # per ns
    s1, s2 = j['service_ns']['mean'], j['service_ns']['second_moment']
    rho = lam * s1
    w = j['wait_ns']
    row = {'system': j['system'], 'period_ms': period_ms, 'arrival_rate_per_s': round(lam * 1e9, 1), 'utilisation': round(rho, 4),
           'service_us': {'mean': round(s1 / 1000, 2), 'cv2': round(s2 / (s1 * s1) - 1, 3), 'p99': round(j['service_ns']['p99'] / 1000, 2)},
           'measured_wait_us': us(w, ('mean', 'p50', 'p95', 'p99', 'max')), 'completed': j['completed']}
    pk = lam * s2 / (2 * (1 - rho))
    row['pollaczek_khinchine_mean_wait_us'] = round(pk / 1000, 3)
    rl = j.get('reload_ns')
    if rl:
        v1, v2, T = rl['mean'], rl['second_moment'], period_ms * 1e6
        rv = v1 / T
        row['reload_ms'] = {'mean': round(v1 / 1e6, 3), 'max': round(rl['max'] / 1e6, 3), 'count': rl['n']}
        row['vacation_share_of_time'] = round(rv, 5)
        w_int = (lam * s2 + v2 / T) / (2 * (1 - rv) * (1 - rv - rho))
        row['interruption_model_mean_wait_us'] = round(w_int / 1000, 3)
        row['multiple_vacation_model_mean_wait_us'] = round((pk + v2 / (2 * v1)) / 1000, 3)
        sim = simulate(lam, s1, s2, v1, T, 400000 if not QUICK else 60000, 7)
    else:
        sim = simulate(lam, s1, s2, 0.0, 0.0, 400000 if not QUICK else 60000, 7)
    row['simulation_wait_us'] = {k: round(v / 1000, 3) for k, v in sim.items()}
    m = w['mean']
    row['measured_over_model'] = {
        'pollaczek_khinchine': round(m / pk, 3) if pk > 0 else None,
        'interruption': round(m / (row['interruption_model_mean_wait_us'] * 1000), 3) if rl else None,
        'multiple_vacation': round(m / (row['multiple_vacation_model_mean_wait_us'] * 1000), 4) if rl else None,
        'simulation_mean': round(m / sim['mean'], 3) if sim['mean'] > 0 else None,
        'simulation_p99': round(w['p99'] / sim['p99'], 3) if sim['p99'] > 0 else None}
    return row


def cpu_model():
    """Processor name, physical cores, logical processors (the scaling of the closed loop depends on it)."""
    try:
        if os.name == 'nt':
            r = subprocess.run(['powershell', '-NoProfile', '-Command',
                                "Get-CimInstance Win32_Processor | Select-Object -First 1 | ForEach-Object "
                                "{ $_.Name.Trim() + '|' + $_.NumberOfCores + '|' + $_.NumberOfLogicalProcessors }"],
                               capture_output=True, text=True, timeout=60)
            name, cores, logical = r.stdout.strip().split('|')
            return {'name': name, 'physical_cores': int(cores), 'logical_processors': int(logical)}
        text = Path('/proc/cpuinfo').read_text(encoding='utf-8', errors='replace')
        return {'name': re.search(r'model name\s*:\s*(.+)', text).group(1).strip(), 'physical_cores': None,
                'logical_processors': os.cpu_count()}
    except Exception as ex:                                   # the name is documentation, never a reason to stop
        return {'name': 'unknown (%s)' % type(ex).__name__, 'physical_cores': None, 'logical_processors': os.cpu_count()}


def gc_check():
    """Where the tail of the certificate side comes from: the same closed-loop run with a GC log."""
    out = []
    (U.WORK / 'e6').mkdir(parents=True, exist_ok=True)
    for readers in (8, 32):
        log = f'e6/gc_check_{readers}.log'
        r = subprocess.run(['java', *JVM, f'-Xlog:gc:file={log}', '-cp', 'java/net', 'U3Live', 'closed', 'stores/' + STORE, 'e6/epochs.bin',
                            str(readers), '1000', '8'], cwd=U.WORK, capture_output=True, timeout=300)
        j = json.loads([ln for ln in r.stdout.decode('utf-8', 'replace').split('\n') if ln.startswith('{')][-1])
        text = (U.WORK / log).read_text(encoding='utf-8', errors='replace')
        pauses = [float(x) for x in re.findall(r'Pause[^\n]*?(\d+\.\d+)ms', text)]
        out.append({'readers': readers, 'seconds': 8, 'completed': j['completed'], 'rejected': j['rejected'],
                    'latency_ms': {k: round(j['sojourn_ns'][k] / 1e6, 3) for k in ('p50', 'p99', 'p999', 'max')},
                    'gc_pauses': len(pauses), 'gc_longest_pause_ms': round(max(pauses), 3) if pauses else None,
                    'gc_total_pause_ms': round(sum(pauses), 1), 'collector': 'G1 (JVM default)'})
        say('gc check', out[-1])
    return out


def main():
    t0 = time.time()
    H.build_java(N.SOURCES + ('U3Live.java',), N.NET)
    if 'gc-only' in sys.argv[1:]:
        res = U.load(OUT)
        res['meta']['cpu'] = cpu_model()
        res['gc_check'] = gc_check()
        U.dump(OUT, res)
        return
    src = HERE / 'src' / 'java_engines'
    H.build_java(('U3Balana.java',), ENGINES, os.path.relpath(U.WORK, src).replace('\\', '/') + '/' + ENG_REL + '/balana_jars/*', src)
    res = {'meta': {'quick': QUICK, 'store': STORE, 'cpu_count': os.cpu_count(), 'jvm': JVM,
                    'java': subprocess.run(['java', '-version'], capture_output=True, text=True).stderr.split('\n')[0],
                    'model_note': 'Pollaczek-Khinchine: W = lambda E[S^2] / (2 (1 - rho)).  Interruption model: reloads as a '
                                  'non-preemptive priority class of rate 1/T (Poisson approximation of the periodic reload): '
                                  'W = (lambda E[S^2] + E[V^2]/T) / (2 (1 - rho_v) (1 - rho_v - rho)), rho_v = E[V]/T.  '
                                  'Multiple-vacation decomposition (server leaves whenever idle): W = W_PK + E[V^2] / (2 E[V]).  '
                                  'Simulation: Lindley recursion with periodic reloads, log-normal service fitted to the two '
                                  'measured moments.  These are textbook results; the paper the brief names '
                                  '(Madkaikar et al., Computers & Security 2025) was not available offline, so no formula is '
                                  'attributed to it.'},
           'epochs': build_epochs()}
    say('epochs', res['epochs'])
    closed = []
    plan = [(1000, 6, (1, 4)), (10000, 12, (1, 4))] if QUICK else [(1000, 12, (1, 2, 4, 8, 16, 32)), (10000, 32, (1, 2, 4, 8, 16, 32))]
    for period, seconds, readers in plan:
        for system in ('cert-hier', 'balana-rwlock', 'balana-swap'):
            for n in readers:
                closed.append(closed_row(run(system, 'closed', n, period, seconds)))
                r = closed[-1]
                say('closed', system, 'T', period, 'readers', n, 'tput', r['throughput_per_s'], 'p50/p99/max us', r['latency_us']['p50'],
                    r['latency_us']['p99'], r['latency_us']['max'], 'publish ms', r['publish_or_reload_ms'])
    if not QUICK:
        for system in ('cert-hier', 'balana-rwlock'):
            for n in (1, 16):
                closed.append(closed_row(run(system, 'closed', n, 60000, 125)))
                r = closed[-1]
                say('closed', system, 'T 60000 readers', n, 'tput', r['throughput_per_s'], 'p99/max us', r['latency_us']['p99'], r['latency_us']['max'])
    res['closed_loop'] = closed
    U.dump(OUT, res)
    # open loop: rates from the single-reader service times
    svc = {s: next(1e6 / r['throughput_per_s'] for r in closed if r['system'] == s and r['readers'] == 1 and r['period_ms'] == 10000)
           for s in ('cert-hier', 'balana-rwlock')}
    opens = []
    for system in ('cert-hier', 'balana-rwlock'):
        for period, seconds in ((1000, 12 if QUICK else 30), (10000, 22 if QUICK else 40)):
            for rho in ((0.5,) if QUICK else (0.2, 0.5, 0.8)):
                rate = round(rho / (svc[system] / 1e6), 1)
                j = run(system, 'open', rate, period, seconds)
                opens.append(model_row(j, period))
                r = opens[-1]
                say('open', system, 'T', period, 'rho', r['utilisation'], 'wait mean/p99 us', r['measured_wait_us']['mean'],
                    r['measured_wait_us']['p99'], 'ratios', r['measured_over_model'])
    res['open_loop'] = opens
    res['gc_check'] = gc_check()
    res['meta']['cpu'] = cpu_model()
    res['meta']['seconds'] = round(time.time() - t0, 1)
    U.dump(OUT, res)
    say('written', OUT.name, res['meta']['seconds'], 's')


if __name__ == '__main__':
    main()
