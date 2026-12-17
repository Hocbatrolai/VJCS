import sys; sys.dont_write_bytecode = True
r"""U3.2 / Checkpoint 2a -- Profile V over TLS 1.3: E4 (latency, round trips, bytes), A1 (padding
and pacing, empirical leakage), E5 (shipping the whole policy against certificates, N*).

Three JVMs: the page store / one-shot prover (TLS 1.3 only), a round-trip-time emulator per
RTT (0 = direct; 1, 20, 50 ms), and the enforcement-point client.  The client counts the HTTP
bytes it writes and reads and, on the socket under the TLS engine, the TLS record bytes.

Output: results/u3_e4_e5_tls_and_crossover.json
Run:    python -I -B -X utf8 run_u32_tls_e4_e5_a1.py [quick]      (needs build_u3_stores.py first)
"""
import collections
import json
import math
import os
import random
import shutil
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u3_common as U  # noqa: E402
import u3_harness as H  # noqa: E402
import u3_net as N  # noqa: E402

C, K = U.C, U.K
QUICK = 'quick' in sys.argv[1:]
OUT = U.RESULTS / ('u3_e4_e5_tls_and_crossover_quick.json' if QUICK else 'u3_e4_e5_tls_and_crossover.json')
BUILT = U.load(U.RESULTS / 'u3_stores_built.json')
E4_STORES = ['kmarket-hier', 'conference3', 'continue-a', 'gpms', 'itrust3-10', 'iam_identity_3_policies', 'iam_bundle',
             'iam_corpus_1729_identities', 'cedar_photoapp', 'uci_asof_first_150000_events', 'xacml_itrust3_40']
if QUICK:
    E4_STORES = ['kmarket-hier', 'conference3', 'iam_identity_3_policies', 'cedar_photoapp']
CONFIGS = [('B0-batch@k16', 'B0', '_k16', ''), ('S0@k2', 'S0', '_k2', ''), ('S1H@k16', 'S1H', '_k16', ''), ('S2@k16', 'S2', '_k16', ''),
           ('S1H@k16+root_inline', 'S1H', '_k16', '_ri'), ('S2@k16+root_inline', 'S2', '_k16', '_ri'),
           ('one-shot@k16', 'ONESHOT', '_k16', ''), ('one-shot@k16+root_inline', 'ONESHOT', '_k16', '_ri')]
TLS_MODES = ('cold', 'resumed', 'keepalive')
PLAN = {0: (200, 40, 3), 1: (120, 10, 4), 20: (50, 3, 12), 50: (30, 2, 16)}       # rtt: requests, warm-up, client threads
if QUICK:
    PLAN = {0: (40, 10, 3), 20: (12, 2, 12)}
ENGINES = U.WORK / 'java' / 'engines'
ENG_REL = '../../../Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027/CLAUDE_PRO_KIT/22_VJCS_Q1_UPGRADE/03_engines'
JARS = {'balana': ENG_REL + '/balana_jars/*', 'authzforce': ENG_REL + '/authzforce_jars/lib/*'}
E5DIR = U.WORK / 'e5'


def say(*a):
    print(*a, flush=True)


def part_e4(net):
    rows, calib = [], {}
    for rtt, (n, warm, threads) in PLAN.items():
        t0 = time.time()
        ping = net.cells('e4', [N.spec(E4_STORES[0] + '_k16', 'PING', '', 'keepalive', 200 if rtt < 20 else 40, 10, 'ping')], rtt, 1, 'ping')[0]
        calib[str(rtt)] = {'nominal_rtt_ms': rtt, 'measured_round_trip_us': ping['latency_us']}
        specs = []
        for st in E4_STORES:
            for label, strategy, kdir, variant in CONFIGS:
                for tls in TLS_MODES:
                    specs.append(N.spec(st + kdir, strategy, variant, tls, n, warm, label))
        out = net.cells('e4', specs, rtt, threads, f'e4_{rtt}')
        for r in out:
            if 'error' in r:
                raise RuntimeError(r)
            r['rtt_ms'] = rtt
            r['set'] = r['store'].rsplit('_k', 1)[0]
        rows += out
        say('E4 rtt', rtt, 'cells', len(out), 'wrong', sum(r['wrong'] for r in out), 'failed', sum(r['failed'] for r in out),
            round(time.time() - t0, 1), 's')
    return rows, calib


def summarise_e4(rows):
    by = collections.defaultdict(dict)
    for r in rows:
        by[(r['set'], r['rtt_ms'], r['tls'])][r['label']] = r
    table, wins = {}, collections.defaultdict(lambda: collections.Counter())
    for (st, rtt, tls), cfg in sorted(by.items()):
        row = {}
        for label, r in cfg.items():
            row[label] = {'p50_ms': round(r['latency_us']['p50'] / 1000, 3), 'p95_ms': round(r['latency_us']['p95'] / 1000, 3),
                          'p99_ms': round(r['latency_us']['p99'] / 1000, 3), 'mean_ms': round(r['latency_us']['mean'] / 1000, 3),
                          'round_trips': r['round_trips'], 'pages': r['pages'], 'app_bytes': round(r['app_bytes_up'] + r['app_bytes_down'], 1),
                          'tls_record_bytes': round(r['wire_bytes_up'] + r['wire_bytes_down'], 1)}
        table.setdefault(st, {}).setdefault(str(rtt), {})[tls] = row
        b0 = row['B0-batch@k16']['p50_ms']
        key = f'rtt{rtt}_{tls}'
        for label in row:
            if label != 'B0-batch@k16':
                wins[key][label + ' <= B0-batch'] += row[label]['p50_ms'] <= b0
        wins[key]['sets'] += 1
        best = min(row, key=lambda x: row[x]['p50_ms'])
        wins[key]['fastest: ' + best] += 1
        lazy = {x: v for x, v in row.items() if not x.startswith('one-shot')}
        wins[key]['fastest lazy: ' + min(lazy, key=lambda x: lazy[x]['p50_ms'])] += 1
    return table, {k: dict(v) for k, v in wins.items()}


def tls_handshakes(rows):
    """Bytes of a full and of a resumed TLS 1.3 handshake as the client socket saw them, and the cost in time."""
    out = {}
    for rtt in sorted({r['rtt_ms'] for r in rows}):
        sel = [r for r in rows if r['rtt_ms'] == rtt and r['strategy'] == 'ONESHOT' and r['variant'] == '']
        d = {}
        for tls in TLS_MODES:
            x = [r for r in sel if r['tls'] == tls]
            d[tls] = {'handshake_bytes_received_mean': round(sum(r['handshake_bytes_in'] for r in x) / len(x), 1),
                      'one_shot_p50_ms_mean_over_sets': round(sum(r['latency_us']['p50'] for r in x) / len(x) / 1000, 3),
                      'tls_record_bytes_mean': round(sum(r['wire_bytes_up'] + r['wire_bytes_down'] for r in x) / len(x), 1),
                      'app_bytes_mean': round(sum(r['app_bytes_up'] + r['app_bytes_down'] for r in x) / len(x), 1)}
        out[str(rtt)] = d
    return out


# ------------------------------------------------------------------ A1
def entropy(xs):
    n = len(xs)
    return -sum(c / n * math.log2(c / n) for c in collections.Counter(xs).values())


def mi(xs, ys):
    return entropy(xs) + entropy(ys) - entropy(list(zip(xs, ys)))


def mi_corrected(xs, ys, rng, perms=200):
    """Plug-in mutual information in bits, and the same minus its mean under label permutations.
    The correction is only meaningful when the observable takes few values (padded profiles); for
    an observable that is almost unique per request the plug-in value equals H(X) and is the honest
    reading: the observable identifies the request."""
    raw = mi(xs, ys)
    xs = list(xs)
    null = 0.0
    for _ in range(perms):
        rng.shuffle(xs)
        null += mi(xs, ys)
    return round(raw, 4), round(max(0.0, raw - null / perms), 4)


def guess_accuracy(labels, obs, k=15):
    """Leave-one-out guess of the label of a request from the k requests whose observation is
    nearest (majority vote), against always guessing the most frequent label."""
    n = len(labels)
    order = sorted(range(n), key=lambda i: obs[i])
    pos = {i: r for r, i in enumerate(order)}
    hit = 0
    for i in range(n):
        lo, hi, near = pos[i] - 1, pos[i] + 1, []
        while len(near) < k and (lo >= 0 or hi < n):
            dl = abs(obs[order[lo]] - obs[i]) if lo >= 0 else None
            dh = abs(obs[order[hi]] - obs[i]) if hi < n else None
            if dh is None or (dl is not None and dl <= dh):
                near.append(labels[order[lo]])
                lo -= 1
            else:
                near.append(labels[order[hi]])
                hi += 1
        hit += collections.Counter(near).most_common(1)[0][0] == labels[i]
    base = collections.Counter(labels).most_common(1)[0][1] / n
    return round(hit / n, 4), round(base, 4)


def part_a1(net):
    stores = ['uci_asof_first_150000_events', 'iam_corpus_1729_identities', 'xacml_itrust3_40', 'gpms', 'kmarket-hier']
    if QUICK:
        stores = ['kmarket-hier', 'cedar_photoapp']
    rng = random.Random(U.SEED + 51)
    out = {}
    n, pace = (80 if QUICK else 300), 20
    for st in stores:
        meta = BUILT['stores'][st + '_k16']
        bmax = meta['b_max']
        specs = [N.spec(st + '_k16', 'ONESHOT', '', 'keepalive', n, 30, 'plain'),
                 N.spec(st + '_k16', 'ONESHOT', '', 'keepalive', n, 30, 'padded', pad=bmax, req_pad=2048),
                 N.spec(st + '_k16', 'ONESHOT', '', 'keepalive', n, 30, 'padded+paced', pad=bmax, pace=pace, req_pad=2048),
                 # ablation: the same with decimal diagnostic headers of varying length (what the first run sent)
                 N.spec(st + '_k16', 'ONESHOT', '', 'keepalive', n, 30, 'padded+paced, variable-width headers', pad=bmax, pace=pace,
                        req_pad=2048, var_headers=True)]
        rows = net.cells('a1', specs, 0, 1, 'a1')
        res = {'b_max': bmax, 'pace_ms': pace, 'requests': n, 'decision_entropy_bits': None, 'profiles': {},
               'padded_response_headers': 'fixed width; the fourth profile sends the decimal diagnostic headers of the first run, whose '
                                          'length varies with the digit count of the proving time and of the page count'}
        for r in rows:
            if 'error' in r:
                raise RuntimeError(r)
            pr = r['per_request']
            dec, size, up, lat, pages = pr['decision'], pr['wire_down'], pr['wire_up'], pr['latency_us'], pr['pages']
            res['decision_entropy_bits'] = round(entropy(dec), 4)
            res['page_count_entropy_bits'] = round(entropy(pages), 4)
            tbin = [x // 500 for x in lat]
            app = pr.get('app_down', size)
            row = {'wrong': r['wrong'], 'failed': r['failed'], 'mean_tls_bytes_down': round(sum(size) / n, 1),
                   'mean_tls_bytes_up': round(sum(up) / n, 1), 'distinct_response_sizes': len(set(size)),
                   'distinct_request_sizes': len(set(up)), 'theorem2_bound_bits': round(math.log2(max(1, len(set(size)))), 4),
                   'latency_ms': {k: round(v / 1000, 3) if isinstance(v, (int, float)) else v for k, v in r['latency_us'].items()},
                   'distinct_latency_bins_500us': len(set(tbin)),
                   # the application-layer size is what Theorem 2 pads; TLS framing adds its own variation
                   'distinct_app_response_sizes': len(set(app)),
                   'theorem2_bound_bits_app': round(math.log2(max(1, len(set(app)))), 4),
                   'I_decision_app_size_bits_plugin': round(mi(dec, app), 4),
                   'tls_minus_app_bytes': sorted(collections.Counter(a - b for a, b in zip(size, app)).items())[:12]}
            if len(set(size)) <= 12:
                row['tls_size_histogram'] = sorted(collections.Counter(size).items())
                row['app_size_histogram'] = sorted(collections.Counter(app).items())
            for name, xs, ys in (('I_decision_size', dec, size), ('I_pages_size', pages, size), ('I_decision_time', dec, tbin),
                                 ('I_decision_request_size', dec, up)):
                raw, cor = mi_corrected(xs, ys, rng)
                row[name + '_bits_plugin'] = raw
                row[name + '_bits_minus_permutation_null'] = cor
            # what the time adds once the size is known: I(decision; time | size)
            row['I_decision_time_given_size_bits_plugin'] = round(mi(dec, list(zip(size, tbin))) - mi(dec, size), 4)
            acc, base = guess_accuracy(dec, size)
            row['guess_decision_from_size'] = {'accuracy': acc, 'majority_baseline': base}
            acc, base = guess_accuracy(dec, lat)
            row['guess_decision_from_time'] = {'accuracy': acc, 'majority_baseline': base}
            res['profiles'][r['label']] = row
        out[st] = res
        say('A1', st, {k: (v['mean_tls_bytes_down'], v['distinct_response_sizes'], v['I_decision_size_bits_plugin'],
                           v['guess_decision_from_size']['accuracy'], v['guess_decision_from_time']['accuracy'])
                       for k, v in res['profiles'].items()})
    return out


# ------------------------------------------------------------------ E5
def engine_load():
    """Balana (and AuthzForce where it loads) on the policy a PDP would pull every epoch."""
    import u1_engines as G
    import u2_workloads as WL
    E5DIR.mkdir(parents=True, exist_ok=True)
    G.WORK.mkdir(parents=True, exist_ok=True)
    src = HERE / 'src' / 'java_engines'
    for kind, f in (('balana', 'U3Balana.java'), ('authzforce', 'U3Authz.java')):
        H.build_java((f,), ENGINES, os.path.relpath(U.WORK, src).replace('\\', '/') + '/' + JARS[kind], src)
    out = {}
    sets = ['itrust3-10', 'xacml_itrust3_40', 'gpms', 'continue-a'] if not QUICK else ['itrust3-10']
    for name in sets:
        if name == 'xacml_itrust3_40':
            path = C.DATA / 'xacml_policies_xpa' / 'itrust3-40.xml'
            tree = C.compile_files([path], name='itrust3-40')
            xi = frozenset(k for k in tree.keys if not k.selector and k.attr_id.endswith(('subject-id', 'action-id')))
            reqs = C.requests(tree, xi, 150) + WL.W3(tree, xi).requests(150)
        else:
            tree, path, xi = C.load_set(name)
            reqs = C.requests(tree, xi, 150) + (WL.W3(tree, xi).requests(150) if name == 'gpms' else [])
        pol = E5DIR / (name + '.xml')
        shutil.copyfile(path, pol)
        rq = E5DIR / (name + '_req.txt')
        rq.write_text('\n'.join(G.xml_of(r, tree) for r in reqs) + '\n', encoding='utf-8')
        row = {'policy_bytes': pol.stat().st_size, 'requests': len(reqs)}
        r = subprocess.run(['java', '-Xms1g', '-Xmx4g', '-Dfile.encoding=UTF-8', '-cp', JARS['balana'] + os.pathsep + 'java/engines', 'U3Balana',
                            'load', 'e5/' + pol.name, 'e5/' + rq.name, '5' if QUICK else '15'], cwd=U.WORK, capture_output=True)
        txt = r.stdout.decode('utf-8', 'replace')
        js = [x for x in txt.split('\n') if x.startswith('{')]
        row['balana'] = json.loads(js[-1]) if js else {'refused': (r.stderr.decode('utf-8', 'replace')[-400:])}
        try:
            conf = G._pdp_conf('u3_' + name, pol, False)
            r = subprocess.run(['java', '-Xms1g', '-Xmx4g', '-Dfile.encoding=UTF-8', '-cp', JARS['authzforce'] + os.pathsep + 'java/engines',
                                'U3Authz', 'load', os.path.relpath(conf, U.WORK).replace('\\', '/'), 'e5/' + rq.name, '5' if QUICK else '15'],
                               cwd=U.WORK, capture_output=True, timeout=600)
            js = [x for x in r.stdout.decode('utf-8', 'replace').split('\n') if x.startswith('{')]
            row['authzforce'] = json.loads(js[-1]) if js else {'refused': G.refusal(RuntimeError(r.stderr.decode('utf-8', 'replace')))}
        except Exception as ex:                                   # AuthzForce does not read every set (U1, U2)
            row['authzforce'] = {'refused': str(ex)[:300]}
        out[name] = row
        say('E5 engines', name, 'balana load p50 ms', row['balana'].get('load_us', {}).get('p50', 0) / 1000,
            'eval p50 us', row['balana'].get('eval_ns', {}).get('p50', 0) / 1000, 'authzforce', list(row['authzforce'])[:2])
    return out


def n_star(row, one, s2, balana, meta, lower_bound):
    """Break-even number of requests per epoch.  One-off costs (pulling the policy, loading it, fetching
    and checking the epoch bundle) are medians of a single operation; per-request costs are MEANS, since
    N requests cost N times the mean (the median of a strategy that often needs no round trip is 0)."""
    row.update(bundle_fetch_and_verify_ms=round(one['bundle_fetch_and_verify_us'] / 1000, 3), bundle_bytes=one['bundle_bytes'],
               certificate_one_shot_p50_ms=round(one['latency_us']['p50'] / 1000, 4),
               certificate_s2_root_inline_p50_ms=round(s2['latency_us']['p50'] / 1000, 4),
               certificate_one_shot_mean_ms=round(one['latency_us']['mean'] / 1000, 4),
               certificate_s2_root_inline_mean_ms=round(s2['latency_us']['mean'] / 1000, 4))
    load_ms = eval_ms = None
    if 'load_us' in balana:
        load_ms, eval_ms = balana['load_us']['p50'] / 1000, balana['eval_ns']['mean'] / 1e6
        row.update(balana_load_ms=round(load_ms, 3), balana_eval_ms=round(balana['eval_ns']['p50'] / 1e6, 5), balana_eval_mean_ms=round(eval_ms, 5))

    def star(c_policy, c_cert):
        gain = c_policy - row['bundle_fetch_and_verify_ms']
        per = c_cert - (eval_ms or 0.0)
        return None if gain <= 0 else 'unbounded' if per <= 0 else round(gain / per, 1)

    for tag in ('raw', 'gzip'):
        for cname in ('one_shot', 's2_root_inline'):
            row[f'N_star_{tag}_{cname}'] = star(row[f'transfer_{tag}_ms'] + (load_ms or 0.0), row[f'certificate_{cname}_mean_ms'])
    row['N_star_is_a_lower_bound'] = lower_bound          # no engine: load and local evaluation counted as zero
    row['N_star_uses'] = 'mean cost per request; median cost of the one-off operations'
    # model only: the same transfer on a 10 / 100 Mbit/s path (the loopback has no bandwidth limit)
    for bw in (10, 100):
        extra = (meta.get('policy_gzip_bytes') or 0) * 8 / (bw * 1e6) * 1000
        row[f'MODEL_N_star_gzip_one_shot_at_{bw}Mbps'] = star(row['transfer_gzip_ms'] + extra + (load_ms or 0.0), row['certificate_one_shot_mean_ms'])


def e5_recompute(res):
    """N* again from the measurements already in the result file (no new measurement)."""
    for st, r in res['e5'].items():
        eng = st if st in res['e5_engines'] else None
        for rtt, row in r['by_rtt'].items():
            sel = {c['label']: c for c in res['e4']['cells'] if c['set'] == st and c['rtt_ms'] == int(rtt) and c['tls'] == 'keepalive'}
            n_star(row, sel['one-shot@k16'], sel['S2@k16+root_inline'], res['e5_engines'].get(eng, {}).get('balana', {}) if eng else {},
                   BUILT['stores'][st + '_k16'], eng is None)
        say('E5', st, {rtt: (v['N_star_gzip_one_shot'], v['N_star_gzip_s2_root_inline']) for rtt, v in r['by_rtt'].items()})


def part_e5(net, e4rows, engines):
    stores = {'itrust3-10': 'itrust3-10', 'xacml_itrust3_40': 'xacml_itrust3_40', 'gpms': 'gpms', 'continue-a': 'continue-a',
              'iam_bundle': None, 'iam_corpus_1729_identities': None}
    if QUICK:
        stores = {'itrust3-10': 'itrust3-10'} if 'itrust3-10' in E4_STORES else {'kmarket-hier': None}
    out = {}
    for st, eng in stores.items():
        meta = BUILT['stores'][st + '_k16']
        res = {'policy_bytes': meta.get('policy_bytes'), 'policy_gzip_bytes': meta.get('policy_gzip_bytes'), 'by_rtt': {}}
        for rtt in PLAN:
            reps = {0: 15, 1: 15, 20: 8, 50: 5}[rtt]
            raw = net.fetch(f'/file?s={st}_k16&f=policy.bin', reps, rtt)
            gzp = net.fetch(f'/file?s={st}_k16&f=policy.bin.gz', reps, rtt)
            sel = {r['label']: r for r in e4rows if r['set'] == st and r['rtt_ms'] == rtt and r['tls'] == 'keepalive'}
            one, s2 = sel['one-shot@k16'], sel['S2@k16+root_inline']
            row = {'transfer_raw_ms': round(raw['us']['p50'] / 1000, 3), 'transfer_gzip_ms': round(gzp['us']['p50'] / 1000, 3),
                   'transfer_raw_tls_bytes': raw['wire_bytes_in'], 'transfer_gzip_tls_bytes': gzp['wire_bytes_in']}
            n_star(row, one, s2, engines.get(eng, {}).get('balana', {}) if eng else {}, meta, eng is None)
            res['by_rtt'][str(rtt)] = row
        out[st] = res
        say('E5', st, {r: (v['transfer_gzip_ms'], v.get('balana_load_ms'), v['certificate_one_shot_p50_ms'], v['N_star_gzip_one_shot'])
                       for r, v in res['by_rtt'].items()})
    return out


def main():
    t0 = time.time()
    dirs = sorted({st + kdir for st in E4_STORES for _, _, kdir, _ in CONFIGS} |
                  {st + '_k16' for st in ('uci_asof_first_150000_events', 'iam_corpus_1729_identities', 'xacml_itrust3_40', 'gpms',
                                          'kmarket-hier', 'iam_bundle', 'continue-a', 'itrust3-10') if (N.STORES / (st + '_k16')).exists()})
    res = {'meta': {'quick': QUICK, 'stores': E4_STORES, 'configurations': [c[0] for c in CONFIGS], 'tls_modes': list(TLS_MODES),
                    'plan_requests_warmup_threads_by_rtt': {str(k): v for k, v in PLAN.items()},
                    'tls': 'TLS 1.3 only (JSSE), self-signed P-256 test certificate, pinned by SHA-256',
                    'rtt_emulation': 'a relay JVM delays every TCP chunk by RTT/2 each way; the first client chunk of a connection '
                                     'waits one more RTT (TCP handshake); RTT 0 is a direct loopback connection',
                    'bytes': 'app = HTTP/1.1 request and response bytes; tls_record = bytes on the client socket under the TLS engine '
                             '(handshake included for cold and resumed; TCP/IP headers not included)',
                    'latency': 'cold / resumed: from before connect() to the verified decision; keepalive: one persistent connection',
                    'keys_read': 'derived locally from the raw request: no round trip',
                    'certificates': 'decision certificates (obligation-complete certificates are checked in U3.1)',
                    'java': subprocess.run(['java', '-version'], capture_output=True, text=True).stderr.split('\n')[0],
                    'cpu_count': os.cpu_count()}}
    if 'e5-recompute' in sys.argv[1:]:                   # derive N* again from the stored measurements
        res = U.load(OUT)
        e5_recompute(res)
        U.dump(OUT, res)
        say('E5 N* recomputed in', OUT.name)
        return
    if 'a1-only' in sys.argv[1:]:                        # recompute the A1 part only, keep everything else
        res = U.load(OUT)
        with N.Net(dirs, []) as net:
            res['a1'] = part_a1(net)
        U.dump(OUT, res)
        say('A1 rewritten in', OUT.name)
        return
    with N.Net(dirs, [r for r in PLAN if r]) as net:
        res['meta']['server'] = net.ready
        rows, calib = part_e4(net)
        res['rtt_calibration'] = calib
        res['e4'] = {'cells': rows, 'wrong_decisions': sum(r['wrong'] for r in rows), 'failed': sum(r['failed'] for r in rows),
                     'b0_fallback_steps': sum(r['b0_fallback_steps'] for r in rows)}
        res['e4']['table'], res['e4']['comparison'] = summarise_e4(rows)
        res['e4']['tls_handshake'] = tls_handshakes(rows)
        U.dump(OUT, res)
        res['a1'] = part_a1(net)
        U.dump(OUT, res)
        res['e5_engines'] = engine_load()
        res['e5'] = part_e5(net, rows, res['e5_engines'])
    res['a1_header_token_cap'] = BUILT.get('header_token_cap_ablation', {})
    res['meta']['seconds'] = round(time.time() - t0, 1)
    U.dump(OUT, res)
    say('written', OUT.name, res['meta']['seconds'], 's')


if __name__ == '__main__':
    main()
