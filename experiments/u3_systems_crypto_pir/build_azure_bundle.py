import sys; sys.dont_write_bytecode = True
r"""U3.4 -- the self-contained cloud bundle 03_u3_systems/azure_bundle/ for U4, and its local smoke test.

  python -I -B -X utf8 build_azure_bundle.py            build the bundle, then smoke-test a copy of it
  python -I -B -X utf8 build_azure_bundle.py smoke      smoke-test only (the bundle as it is on disk)

Bundle (no absolute path of this machine anywhere in it):
  u3.jar                 StandaloneVerifier, U3Prover, U3Net, U3Live -- javac --release 21
  u3_balana.jar, engines/balana/*.jar      the monolithic baseline of Scenario C (WSO2 Balana 1.2.29, Apache-2.0)
  src/                   the Java and Rust sources (verifier.rs: rustc -O, std only), WIRE_SPEC.md
  golden/u1_golden_vectors.json
  streams/scenario_a.frames + .expected    verdict lines recorded on Windows (Python reference = Java = Rust)
  stores.tar.gz          26 stores (pages, requests, trust anchors, bundles, policy sources, expected prover output)
  e6.tar.gz              the live-epoch data of Scenario C
  run_azure_scenarios.sh, run_wan_client_windows.py, README_AZURE_VI.md, SHA256SUMS, BUNDLE_INFO.json

Smoke test: the bundle is copied to work/azure_smoke/ and driven only through its own scripts
(Git Bash stands in for the Linux shell): Scenario A in full, Scenario B with the WAN client against
127.0.0.1, Scenario C in its short form.  Output: results/u3_azure_bundle_smoke.json
"""
import concurrent.futures as cf
import gzip
import hashlib
import io
import json
import os
import random
import re
import shutil
import socket
import subprocess
import tarfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
sys.path.insert(1, str(HERE))                         # the cross-check runner, for its case generators
import u3_common as U  # noqa: E402
import u3_crypto as X  # noqa: E402
import u3_wire as W  # noqa: E402
import u3_stores as ST  # noqa: E402
import u3_harness as H  # noqa: E402
import u3_mutate as M  # noqa: E402

A = U.A
BUNDLE = U.U3 / 'azure_bundle'
SMOKE = U.WORK / 'azure_smoke'
OUT = U.RESULTS / 'u3_azure_bundle_smoke.json'
CLASSES = U.WORK / 'java' / 'bundle_classes'
BALANA_CLASSES = U.WORK / 'java' / 'bundle_balana'
BALANA_JARS = U.SEALED / 'CLAUDE_PRO_KIT' / '22_VJCS_Q1_UPGRADE' / '03_engines' / 'balana_jars'
ABS = re.compile(r'(?<![A-Za-z])[A-Za-z]:(\\\\|\\|/(?!/))|BA SANG|Tài liệu|/Users/|\\\\Users\\\\')


def say(*a):
    print(*a, flush=True)


def tar_gz(path, folder, names):
    """A deterministic tar.gz of folder/<names> (sorted members, zero times, no owner)."""
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w', format=tarfile.PAX_FORMAT) as t:
        for name in sorted(names):
            p = folder.parent / name
            for f in [p] + sorted(x for x in p.rglob('*')) if p.is_dir() else [p]:
                ti = tarfile.TarInfo(str(f.relative_to(folder.parent)).replace('\\', '/'))
                ti.mtime, ti.uid, ti.gid, ti.uname, ti.gname = 0, 0, 0, '', ''
                if f.is_dir():
                    ti.type, ti.mode = tarfile.DIRTYPE, 0o755
                    t.addfile(ti)
                else:
                    data = f.read_bytes()
                    ti.size, ti.mode = len(data), 0o644
                    t.addfile(ti, io.BytesIO(data))
    import gzip
    with open(path, 'wb') as fh:
        with gzip.GzipFile(filename='', mode='wb', fileobj=fh, mtime=0, compresslevel=6) as g:
            g.write(buf.getvalue())
    return path.stat().st_size


def scenario_a_stream():
    """Frames of Scenario A in parts, with the verdict lines of the three implementations on this machine."""
    import run_u31_build_and_crosscheck as X31
    rng = random.Random(U.SEED + 71)
    parts = [[W.frame('S', pk, msg, sig) for _, pk, msg, sig in X31.ed_vectors(rng)]]
    # transparency: inclusion, consistency, pins, a forked history
    e, st, rows = ST.u1_set('kmarket-hier', 16, 4)
    honest, fork = ST.Log(), ST.Log()
    mans = [st.manifest(epoch=i + 1) for i in range(16)]
    for i, man in enumerate(mans):
        honest.append(man)
        fork.append(man if i < 3 else st.manifest(epoch=1000 + i))
    fr = [W.frame('T', ST.trust())]

    def bundle(log, i, size, old=None, wit=ST.WITNESSES):
        return W.enc_bundle(mans[i], X.ed_sign(ST.PUB_SEED, W.SIGN_CONTEXT + mans[i]), log.evidence(i, size, old, wit))

    for n in range(1, 17):
        fr += [H.pin_frame(None), W.frame('B', bundle(honest, n - 1, n))]
        for m in range(1, n + 1):
            fr += [H.pin_frame((m, honest.tree.root(m))), W.frame('B', bundle(honest, n - 1, n, m))]
            if m > 3:
                fr += [H.pin_frame((m, fork.tree.root(m))), W.frame('B', bundle(honest, n - 1, n, m))]
        if n > 3:
            fr += [H.pin_frame(None), W.frame('B', bundle(honest, n - 1, n, wit=ST.WITNESSES[:1]))]
    fr.append(H.pin_frame(None))
    parts.append(fr)
    # honest certificates and mutants
    X31.N_SET = 24
    cases = list(X31.golden_cases()) + list(X31.u1_cases())
    for name, kind, engs, items, pol in ST.u2_rebuilt({'iam_identity_3_policies', 'iam_bundle', 'cedar_photoapp', 'cedar_tax_preparer',
                                                       'cedar_streaming_service'}, k2=False):
        idx, prow = ST.packaged(name)
        s2 = ST.Store2.of_engine(engs[16], name, kind)
        for variant in X31.VARIANTS:
            cs = X31.Case(name, 'u2_packaged', s2, ST.Log(), variant)
            for (n, raw, req, want_d), pr in list(zip(items, prow))[:40 if name == 'iam_bundle' else None]:
                cs.add(pr['decision'], pr['certificate']['pages'], pr['certificate']['support'], raw)
            cases.append(cs)
    cur, size = [], 0
    for cs in cases:
        fr = cs.frames() + [W.frame('C', c, rq) for c, rq, *_ in cs.items]
        if cs.items:
            fr.append(W.frame('F', cs.bundle, cs.items[0][0], cs.items[0][1]))
        fr += [W.frame('C', fb, cs.items[0][1]) for _, fb in getattr(cs, 'forged', ())]
        light = cs.variant == '' and cs.items and len(cs.items[0][0]) < 6000
        if light:
            for cert, raw, *_ in cs.items[:8]:
                attrs, parents = W.dec_request(raw)
                entries = {i: en for i, en in enumerate(cs.st.entries[:200])}
                fr += [W.frame('C', b, raw) for _, b in M.byte_mutants(rng, cert, 6)]
                fr += [W.frame('C', b, raw) for _, b in M.cert_mutants(rng, cert, 6, attrs, parents, entries, list(cs.st.pages.values())[:20])]
            if len(cs.bundle) < 20000 and cs.group != 'fixed_cases':
                for _, b in M.bundle_mutants(rng, cs.bundle, 12, cs.st, cs.log, ST.PUB_SEED):
                    fr += [W.frame('B', b), W.frame('C', cs.items[0][0], cs.items[0][1])]
        cur += fr
        size += sum(len(x) for x in fr)
        if size > 4_000_000:
            parts.append(cur)
            cur, size = [], 0
    if cur:
        parts.append(cur)
    H.STREAMS.mkdir(parents=True, exist_ok=True)
    paths = []
    for i, p in enumerate(parts):
        path = H.STREAMS / f'bundle_part_{i:03d}.frames'
        W.write_frames(path, p)
        paths.append(path)
    with cf.ProcessPoolExecutor(max(2, (os.cpu_count() or 4) - 4)) as pool:
        py = list(pool.map(H.ref_file, [str(p) for p in paths]))
    lines, data = [], b''
    for path, a in zip(paths, py):
        jv, rs = H.run_all(path)
        assert jv == a and rs == a, f'{path.name}: the three verifiers disagree'
        lines += a
        data += path.read_bytes()
        path.unlink()
    return data, lines


def build():
    t0 = time.time()
    if BUNDLE.exists():
        shutil.rmtree(BUNDLE)
    for d in ('src/java', 'src/java_engines', 'src/rust', 'golden', 'streams', 'engines/balana'):
        (BUNDLE / d).mkdir(parents=True)
    # classes and jars
    for d in (CLASSES, BALANA_CLASSES):
        if d.exists():
            shutil.rmtree(d)
    H.build_java(('StandaloneVerifier.java', 'U3Prover.java', 'U3Net.java', 'U3Live.java'), CLASSES)
    src_e = U.HERE / 'java_engines'
    H.build_java(('U3Balana.java',), BALANA_CLASSES, os.path.relpath(BALANA_JARS, src_e).replace('\\', '/') + '/*', src_e)
    majors = {f.name: int.from_bytes(f.read_bytes()[6:8], 'big') for f in list(CLASSES.glob('*.class')) + list(BALANA_CLASSES.glob('*.class'))}
    assert set(majors.values()) == {65}, majors           # class file version 65 = Java 21
    for jar, classes in (('u3.jar', CLASSES), ('u3_balana.jar', BALANA_CLASSES)):
        r = subprocess.run(['jar', '--create', '--date=2026-12-13T00:00:00Z', '--file', 'azure_bundle/' + jar, '-C',
                            os.path.relpath(classes, U.U3).replace('\\', '/'), '.'], cwd=U.U3, capture_output=True)
        if r.returncode:
            raise RuntimeError('jar failed: ' + (r.stdout + r.stderr).decode('utf-8', 'replace'))
    for f in BALANA_JARS.glob('*.jar'):
        shutil.copyfile(f, BUNDLE / 'engines' / 'balana' / f.name)
    for f in ('StandaloneVerifier.java', 'U3Prover.java', 'U3Net.java', 'U3Live.java'):
        shutil.copyfile(U.HERE / 'java' / f, BUNDLE / 'src' / 'java' / f)
    shutil.copyfile(src_e / 'U3Balana.java', BUNDLE / 'src' / 'java_engines' / 'U3Balana.java')
    shutil.copyfile(H.RUST_SRC, BUNDLE / 'src' / 'rust' / 'verifier.rs')
    shutil.copyfile(U.U3 / 'WIRE_SPEC.md', BUNDLE / 'src' / 'WIRE_SPEC.md')
    shutil.copyfile(U.U1 / 'results' / 'u1_golden_vectors.json', BUNDLE / 'golden' / 'u1_golden_vectors.json')
    # Scenario A stream
    H.build_java()
    H.build_rust()
    data, lines = scenario_a_stream()
    (BUNDLE / 'streams' / 'scenario_a.frames').write_bytes(data)
    (BUNDLE / 'streams' / 'scenario_a.expected').write_bytes(('\n'.join(lines) + '\n').encode('ascii'))
    say('scenario A stream', len(lines), 'verdict lines,', len(data), 'bytes; accepted', sum(x.startswith('0') for x in lines))
    # stores and E6 data
    stores = sorted(p.name for p in (U.WORK / 'stores').iterdir() if p.is_dir())
    sb = tar_gz(BUNDLE / 'stores.tar.gz', U.WORK / 'stores', ['stores/' + s for s in stores])
    e6 = U.WORK / 'e6'
    eb = tar_gz(BUNDLE / 'e6.tar.gz', e6, ['e6/' + n for n in ('epochs.bin', 'policy_base.xml', 'requests.txt', 'edits.txt')])
    for f in ('run_azure_scenarios.sh', 'run_wan_client_windows.py', 'README_AZURE_VI.md'):
        (BUNDLE / f).write_bytes((U.U3 / 'templates' / f).read_bytes().replace(b'\r\n', b'\n'))
    info = {'built_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), 'javac': '--release 21 -encoding UTF-8',
            'class_file_major_version': 65, 'classes': len(majors), 'stores': stores, 'stores_tar_gz_bytes': sb, 'e6_tar_gz_bytes': eb,
            'scenario_a': {'verdict_lines': len(lines), 'frames_bytes': len(data), 'accepted': sum(x.startswith('0') for x in lines),
                           'expected_sha256': hashlib.sha256(('\n'.join(lines) + '\n').encode('ascii')).hexdigest()},
            'test_keys': 'derived from public labels (experiment data only); the TLS keystore is generated on the VM'}
    (BUNDLE / 'BUNDLE_INFO.json').write_text(json.dumps(info, indent=1), encoding='utf-8', newline='\n')
    files = sorted(p for p in BUNDLE.rglob('*') if p.is_file() and p.name != 'SHA256SUMS')
    with open(BUNDLE / 'SHA256SUMS', 'w', encoding='ascii', newline='\n') as fh:
        for p in files:
            fh.write('%s  %s\n' % (hashlib.sha256(p.read_bytes()).hexdigest(), str(p.relative_to(BUNDLE)).replace('\\', '/')))
    info.update(files=len(files) + 1, bytes=sum(p.stat().st_size for p in BUNDLE.rglob('*') if p.is_file()), absolute_paths=scan_paths(BUNDLE),
                seconds=round(time.time() - t0, 1))
    say('bundle', info['files'], 'files', info['bytes'], 'bytes', 'absolute paths found:', len(info['absolute_paths']), info['seconds'], 's')
    return info


def scan_paths(folder):
    """Text files of the bundle that mention an absolute path of this machine (must be none)."""
    hits = []
    for p in sorted(folder.rglob('*')):
        if p.is_file() and p.suffix in ('.sh', '.py', '.md', '.json', '.txt', '.java', '.rs', '.expected', '') and p.stat().st_size < 30_000_000:
            try:
                text = p.read_text(encoding='utf-8')
            except UnicodeDecodeError:
                continue
            m = ABS.search(text)
            if m:
                hits.append({'file': str(p.relative_to(folder)).replace('\\', '/'), 'match': text[max(0, m.start() - 20):m.end() + 30]})
    return hits


def git_bash():
    """Git for Windows' bash by its full path.  A bare `bash` on Windows is usually the WSL launcher
    in System32, which is another machine as far as this smoke test is concerned."""
    cands = [Path(os.environ['U3_BASH'])] if os.environ.get('U3_BASH') else []
    g = shutil.which('git')
    if g:
        for up in list(Path(g).resolve().parents)[:4]:
            cands += [up / 'bin' / 'bash.exe', up / 'usr' / 'bin' / 'bash.exe']
    for var in ('ProgramFiles', 'ProgramFiles(x86)', 'LocalAppData'):
        if os.environ.get(var):
            cands.append(Path(os.environ[var]) / 'Git' / 'bin' / 'bash.exe')
            cands.append(Path(os.environ[var]) / 'Programs' / 'Git' / 'bin' / 'bash.exe')
    for cand in cands:
        if cand.is_file() and 'system32' not in str(cand).lower():
            return str(cand)
    raise SystemExit('Git Bash not found: set U3_BASH to the full path of bash.exe of Git for Windows')


def free_port():
    s = socket.socket()
    s.bind(('127.0.0.1', 0))
    p = s.getsockname()[1]
    s.close()
    return p


def smoke(info=None):
    """Drive a copy of the bundle through its own scripts."""
    t0 = time.time()
    if SMOKE.exists():
        shutil.rmtree(SMOKE)
    shutil.copytree(BUNDLE, SMOKE)
    bash = git_bash() if os.name == 'nt' else 'bash'
    res = {'bundle': info or json.loads((BUNDLE / 'BUNDLE_INFO.json').read_text(encoding='utf-8')), 'shell': 'Git for Windows bash' if os.name == 'nt' else 'bash',
           'platform': sys.platform, 'absolute_paths_in_bundle': scan_paths(BUNDLE)}
    on_disk = [p for p in BUNDLE.rglob('*') if p.is_file()]        # counted on the bundle as it is, also when only the smoke test runs
    res['bundle'].update(files=len(on_disk), bytes=sum(p.stat().st_size for p in on_disk))
    env = dict(os.environ, LC_ALL='C')

    def sh(args, extra=None, timeout=1800):
        r = subprocess.run([bash, 'run_azure_scenarios.sh', *args], cwd=SMOKE, capture_output=True, env=dict(env, **(extra or {})), timeout=timeout)
        return r.returncode, r.stdout.decode('utf-8', 'replace').replace('\r', ''), r.stderr.decode('utf-8', 'replace')[-800:]

    code, out, err = sh(['A'])
    res['scenario_a'] = {'exit': code, 'pass': 'SCENARIO_A PASS' in out, 'output': out.strip().split('\n')[-8:], 'stderr': err if code else ''}
    say('smoke A', res['scenario_a']['pass'], round(time.time() - t0, 1), 's')
    port = free_port()
    srv = subprocess.Popen([bash, 'run_azure_scenarios.sh', 'B'], cwd=SMOKE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           env=dict(env, PORT=str(port), DURATION='75', BIND='127.0.0.1'))
    pin, t1 = None, time.time()
    while time.time() - t1 < 60:
        f = SMOKE / 'out' / 'server_pin.txt'
        if f.exists():
            pin = f.read_text().strip()
            try:
                socket.create_connection(('127.0.0.1', port), timeout=1).close()
                break
            except OSError:
                pass
        time.sleep(0.5)
    r = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', 'run_wan_client_windows.py', '--host', '127.0.0.1', '--port', str(port),
                        '--pin', pin or '0' * 64, '--quick'], cwd=SMOKE, capture_output=True, timeout=600)
    cout = r.stdout.decode('utf-8', 'replace')
    sout = srv.communicate(timeout=180)[0].decode('utf-8', 'replace').replace('\r', '')
    wan = sorted((SMOKE / 'out').glob('wan_*.json'))
    wj = json.loads(wan[-1].read_text(encoding='utf-8')) if wan else {}
    res['scenario_b'] = {'server_started': pin is not None, 'client_exit': r.returncode, 'pass': 'WAN_CLIENT PASS' in cout,
                         'cells': len(wj.get('e4', [])), 'errors': wj.get('e4_errors'), 'wrong_or_failed': wj.get('e4_wrong_decisions'),
                         'round_trip_us_p50': (wj.get('round_trip_us') or {}).get('p50'), 'server_output': sout.strip().split('\n')[-4:],
                         'client_output': cout.strip().split('\n')[-3:], 'client_stderr': r.stderr.decode('utf-8', 'replace')[-600:] if r.returncode else ''}
    say('smoke B', res['scenario_b']['pass'], round(time.time() - t0, 1), 's')
    code, out, err = sh(['C'], {'QUICK': '1'})
    runs = [json.loads(x) for x in (SMOKE / 'out' / 'scenario_c.jsonl').read_text(encoding='utf-8').split('\n') if x.startswith('{')] \
        if (SMOKE / 'out' / 'scenario_c.jsonl').exists() else []
    res['scenario_c'] = {'exit': code, 'pass': 'SCENARIO_C PASS' in out, 'runs': len(runs),
                         'systems': sorted({x['system'] for x in runs}), 'rejected': sum(x.get('rejected', 0) for x in runs),
                         'output': out.strip().split('\n')[-8:], 'stderr': err if code else ''}
    say('smoke C', res['scenario_c']['pass'], round(time.time() - t0, 1), 's')
    res['sysmon_summary'] = (SMOKE / 'out' / 'sysmon_summary.txt').read_text(encoding='utf-8', errors='replace').strip().split('\n') \
        if (SMOKE / 'out' / 'sysmon_summary.txt').exists() else []
    res['gc_logs'] = len(list((SMOKE / 'logs').glob('gc_*.log')))
    res['pass'] = bool(res['scenario_a']['pass'] and res['scenario_b']['pass'] and res['scenario_c']['pass'] and not res['absolute_paths_in_bundle'])
    res['seconds'] = round(time.time() - t0, 1)
    U.dump(OUT, res)
    say('AZURE_BUNDLE_SMOKE', 'PASS' if res['pass'] else 'FAIL', res['seconds'], 's')
    return res


if __name__ == '__main__':
    info = None
    if 'smoke' not in sys.argv[1:]:
        info = build()
    smoke(info)
