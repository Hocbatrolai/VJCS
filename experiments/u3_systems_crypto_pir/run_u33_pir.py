import sys; sys.dont_write_bytecode = True
r"""U3.3 / E9 part 2 -- SimplePIR measured on the page stores of the paper (Profile P).

What runs
  1. work/simplepir_bench/simplepir : a copy of 01_external_data/pir/simplepir (read-only source).
       default   cgo off: the three files that call C are re-emitted for `!cgo` by textual
                 substitution (C.Elem -> Elem, pointer casts -> slices, C.f(...) -> f(...)) and
                 src/go/pirbench/purego_kernels/kernels_purego.go.txt (a literal Go port of
                 pir.c) is added; pir.c / pir.h are kept aside as reference.
       --cgo     the untouched upstream tree, built with CGO_ENABLED=1 (needs gcc; Linux / U4).
  2. the upstream correctness tests of the package (go test -run 'TestDB|TestSimplePir'), once.
  3. src/go/pirbench on every store shape (N index pages, each padded to B_max bytes) at
     k = 2 and k = 16: parameters picked by SimplePIR.PickParams, hint, query, answer, client
     and server CPU, three planted records recovered byte for byte.  A second, online-only
     pass runs with GOMAXPROCS=1.
  4. the profile table  V (plain) | A1 (padded) | P (SimplePIR, measured) | Path ORAM (model).

Shapes: work/store_shapes_v2.json when it exists (v2 binary pages, written by the store
builder of U3.1); otherwise provisional shapes from the JSON pages of the U1 / U2 engines
(rebuilt here read-only; cached in work/pir/shapes_provisional.json).

Everything Go writes (build cache, module cache, temp files, telemetry, binary) is under
work/go_cache.     Output: results/u3_e9_pir_and_leakage_profiles.json

Run:  python -I -B -X utf8 run_u33_pir.py [quick] [--cgo] [--reshape] [--retest] [--reuse]
        quick      small stores only, few repetitions, writes ..._quick.json (well under a minute once built)
        --cgo      upstream C kernels (gcc);  --reshape  recompute provisional shapes;  --retest  rerun upstream tests
        --reuse    assemble the tables again from the benchmark output of the last run
"""
import hashlib
import json
import math
import os
import platform
import random
import re
import shutil
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
try:
    import u3_common as U  # noqa: E402  (read-only import of U1 / U2; needed for provisional shapes only)
    K, C, S, A = U.K, U.C, U.S, U.A
except Exception as _ex:   # a machine without the earlier stages (the Azure VM): shapes must come from work/store_shapes_v2.json
    class U:               # the few names of u3_common this script uses
        WORK, RESULTS, EXT, U2 = HERE / 'work', HERE / 'results', HERE.parent / '01_external_data', HERE.parent / '02_u2_data'
        IMPORT_ERROR = '%s: %s' % (type(_ex).__name__, _ex)

        @staticmethod
        def dump(path, obj):
            Path(path).parent.mkdir(parents=True, exist_ok=True)
            Path(path).write_text(json.dumps(obj, indent=1, ensure_ascii=False, default=str), encoding='utf-8')

        @staticmethod
        def load(path):
            return json.loads(Path(path).read_text(encoding='utf-8'))
    K = C = S = A = None

ARGS = set(sys.argv[1:])
QUICK, CGO = 'quick' in ARGS, '--cgo' in ARGS
SRC = Path(os.environ.get('U3_SIMPLEPIR_SRC') or (U.EXT / 'pir' / 'simplepir'))   # upstream sources, read-only
BENCH = U.WORK / 'simplepir_bench'
COPY = BENCH / 'simplepir'
GC = U.WORK / 'go_cache'
PIRW = U.WORK / 'pir'
PROG = HERE / 'src' / 'go' / 'pirbench'
EXE = GC / 'bin' / ('pirbench.exe' if os.name == 'nt' else 'pirbench')
SHAPES_V2 = Path(os.environ.get('U3_SHAPES_V2') or (U.WORK / 'store_shapes_v2.json'))   # written by the U3.1 store builder
SHAPES_PROV = PIRW / 'shapes_provisional.json'
OUT = U.RESULTS / ('u3_e9_pir_and_leakage_profiles_quick.json' if QUICK else 'u3_e9_pir_and_leakage_profiles.json')
GO = shutil.which('go') or r'C:\Program Files\Go\bin\go.exe'
CGO_FILES = ('matrix.go', 'simple_pir.go', 'double_pir.go')
KERNELS = ('matMulTransposedPacked', 'matMulVecPacked', 'matMulVec', 'matMul', 'transpose')
ORAM_Z, LWE_N, WORD = 4, 1024, 4
SWEEP = (('itrust3-40', (1, 4, 16)), ('itrust3_40', (1, 4, 16)), ('uci', (1, 4)))   # stores (by name part) whose pages are also split


def sweep_of(store):
    for part, ts in SWEEP:
        if part in store:
            return ts
    return (1,)


def go_env(cgo, procs=None):
    env = dict(os.environ)
    for k in ('GOFLAGS', 'GOWORK', 'GOBIN', 'GOEXPERIMENT'):
        env.pop(k, None)
    env.update(GOCACHE=str(GC / 'gocache'), GOPATH=str(GC / 'gopath'), GOMODCACHE=str(GC / 'gopath' / 'pkg' / 'mod'),
               GOTMPDIR=str(GC / 'tmp'), GOENV=str(GC / 'goenv'), GOPROXY='off', GOSUMDB='off', GOTOOLCHAIN='local',
               GOTELEMETRY='off', CGO_ENABLED='1' if cgo else '0',
               APPDATA=str(GC / 'appdata'), LOCALAPPDATA=str(GC / 'localappdata'), XDG_CONFIG_HOME=str(GC / 'xdg_config'),
               XDG_CACHE_HOME=str(GC / 'xdg_cache'))
    if procs:
        env['GOMAXPROCS'] = str(procs)
    else:
        env.pop('GOMAXPROCS', None)
    for d in ('gocache', 'gopath', 'tmp', 'bin', 'appdata', 'localappdata', 'xdg_config', 'xdg_cache'):
        (GC / d).mkdir(parents=True, exist_ok=True)
    return env


def sh(cmd, cwd, env, log=None, timeout=3600):
    t0 = time.time()
    r = subprocess.run([str(c) for c in cmd], cwd=str(cwd), env=env, capture_output=True, text=True, encoding='utf-8',
                       errors='replace', timeout=timeout)
    if log is not None:
        Path(log).write_text('$ ' + ' '.join(str(c) for c in cmd) + '\n' + r.stdout + '\n--- stderr ---\n' + r.stderr, encoding='utf-8')
    return r, round(time.time() - t0, 2)


# ------------------------------------------------------------------ the work copy
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def purego(text, name):
    """The cgo file `name` re-emitted for builds without cgo (substitutions only)."""
    t = text
    for line in ('// #cgo CFLAGS: -O3 -march=native\n', '// #include "pir.h"\n', 'import "C"\n'):
        assert line in t, (name, line)
        t = t.replace(line, '', 1)
    t = re.sub(r'\(\*C\.Elem\)\(&([A-Za-z_][\w.]*)\.Data\[0\]\)', r'\1.Data', t)
    t = t.replace('C.size_t(', 'uint64(').replace('C.Elem', 'Elem')
    for f in KERNELS:
        t = t.replace('C.' + f + '(', f + '(')
    assert not re.search(r'\bC\.', t), (name, re.findall(r'.*\bC\..*', t)[:3])
    head = ('//go:build !cgo\n\n// Generated by run_u33_pir.py from %s of ahenzinger/simplepir (textual substitution of the\n'
            '// cgo types and calls; no other change).  Used only when cgo is disabled.\n\n' % name)
    return head + t


def prepare(cgo):
    """(info) -- copy the upstream sources; emit the !cgo files unless cgo is requested."""
    PIRW.mkdir(parents=True, exist_ok=True)
    mode = 'cgo' if cgo else 'purego'
    stamp = BENCH / 'PREPARED.json'
    files = sorted(p for p in (SRC / 'pir').iterdir() if p.is_file() and p.name != '.gitignore')
    src_hash = {p.name: sha(p) for p in files}
    kern = PROG / 'purego_kernels' / 'kernels_purego.go.txt'
    want = {'mode': mode, 'upstream_sha256': src_hash, 'kernels_sha256': sha(kern),
            'upstream_commit': 'e9020b03bf2872c75b8954e749e32408b5db87ed (01_external_data/MANIFEST.tsv)'}
    if stamp.exists() and U.load(stamp).get('want') == want:
        return U.load(stamp)
    assert BENCH.parent == U.WORK and BENCH.name == 'simplepir_bench'
    if BENCH.exists():
        shutil.rmtree(BENCH)
    (COPY / 'pir').mkdir(parents=True)
    for n in ('go.mod', 'LICENSE', 'README.md'):
        shutil.copyfile(SRC / n, COPY / n)
    generated, aside = [], []
    for p in files:
        if not cgo and p.suffix in ('.c', '.h'):
            (COPY / 'c_kernel_reference').mkdir(exist_ok=True)
            shutil.copyfile(p, COPY / 'c_kernel_reference' / (p.name + '.txt'))   # Go refuses C files without cgo
            aside.append(p.name)
            continue
        shutil.copyfile(p, COPY / 'pir' / p.name)
        assert sha(COPY / 'pir' / p.name) == src_hash[p.name]
    if not cgo:
        for n in CGO_FILES:
            g = n[:-3] + '_purego.go'
            (COPY / 'pir' / g).write_text(purego((SRC / 'pir' / n).read_text(encoding='utf-8'), n), encoding='utf-8', newline='\n')
            generated.append(g)
        shutil.copyfile(kern, COPY / 'pir' / 'kernels_purego.go')
        generated.append('kernels_purego.go')
    info = {'want': want, 'mode': mode, 'copied_unchanged': [p.name for p in files if p.name not in aside],
            'kept_aside': aside, 'generated': generated}
    U.dump(stamp, info)
    return info


def build(cgo):
    env = go_env(cgo)
    ver, _ = sh([GO, 'version'], PROG, env)
    r, sec = sh([GO, 'build', '-o', EXE, '.'], PROG, env, PIRW / 'build_log.txt')
    if r.returncode != 0:
        raise SystemExit('go build failed:\n' + r.stderr[-3000:])
    return {'go_version': ver.stdout.strip(), 'build_seconds': sec, 'cgo_enabled': cgo,
            'c_compiler': shutil.which('gcc') or shutil.which('clang') or None,
            'go_env': {k: os.path.relpath(v, HERE).replace('\\', '/') for k, v in env.items()
                       if k in ('GOCACHE', 'GOPATH', 'GOMODCACHE', 'GOTMPDIR', 'GOENV', 'APPDATA', 'LOCALAPPDATA')},
            'network': 'none (GOPROXY=off; the module has no dependency)'}


def upstream_tests(cgo, prep):
    """The package's own correctness tests on the kernels in use (run once per work copy)."""
    stamp = PIRW / ('upstream_tests_%s.json' % prep['mode'])
    if stamp.exists() and '--retest' not in ARGS and U.load(stamp).get('want') == prep['want']:
        return U.load(stamp)
    pattern = 'TestDB' if QUICK else 'TestDB|TestSimplePir'
    r, sec = sh([GO, 'test', '-count=1', '-timeout', '60m', '-run', pattern, '-v', './pir/'], COPY, go_env(cgo),
                PIRW / ('upstream_tests_%s_log.txt' % prep['mode']), timeout=4000)
    passed = re.findall(r'^--- PASS: (\S+) \(([\d.]+)s\)', r.stdout, re.M)
    failed = re.findall(r'^--- FAIL: (\S+)', r.stdout, re.M)
    res = {'want': prep['want'], 'pattern': pattern, 'returncode': r.returncode, 'seconds': sec,
           'passed': [{'test': n, 'seconds': float(s)} for n, s in passed], 'failed': failed,
           'ok': r.returncode == 0 and not failed and bool(passed),
           'note': 'upstream pir_test.go, unchanged; each SimplePir test runs the full protocol on a random database and '
                   'panics unless Recover returns the database entry'}
    if not QUICK:
        U.dump(stamp, res)
    return res


# ------------------------------------------------------------------ provisional shapes (JSON pages of U1 / U2)
def _summ(e, items, k):
    """Shape of one engine + S1 certificates of the request sample (index pages only)."""
    sizes = [len(b) for b in e.raw.values()]
    pages, pol, tot, sup, rounds, padded, dec = [], [], [], [], [], [], {}
    bmax = max(sizes)
    for req in items:
        d, _, run, _ = S.prove(e, req, 'S1')
        n = len(run.cut.opened)
        pb, tb = e.cert_bytes(run.cut, req, run.read)
        pages.append(n)
        pol.append(pb)
        tot.append(tb)
        sup.append(len(run.read))
        rounds.append(run.rounds)
        padded.append((2 ** math.ceil(math.log2(max(n, 1)))) * bmax if n else 0)
        dec[A.PHI[d]] = dec.get(A.PHI[d], 0) + 1
    srt = sorted(pages)
    mean = lambda xs: round(sum(xs) / len(xs), 3)  # noqa: E731
    return {'n_pages': len(sizes), 'b_max': bmax, 'index_bytes': sum(sizes), 'mean_page_bytes': round(sum(sizes) / len(sizes), 1),
            'requests': len(items), 'cert_pages_mean': mean(pages), 'cert_pages_p99': srt[min(len(srt) - 1, int(0.99 * len(srt)))],
            'cert_pages_max': srt[-1], 'cert_bytes_mean': mean(tot), 'cert_page_bytes_mean': mean(pol),
            'support_keys_mean': mean(sup), 's1_round_trips_mean': mean(rounds), 'zero_page_certificates': pages.count(0),
            'a1_bucketed_padded_bytes_mean': mean(padded), 'decisions': dec, 'root_hash': e.root_hdr['h'], 'k': k}


def provisional_shapes():
    import u2_iam as I
    import u2_bitemporal as B
    import u2_workloads as W
    t0 = time.time()
    out, notes = {}, {}
    pkg = U.load(U.U2 / 'results' / 'u2_benchmark_stores_for_u3.json')['stores']

    def log(name, k, row):
        print('shape', name, 'k=%d' % k, {x: row[x] for x in ('n_pages', 'b_max', 'cert_pages_mean', 'cert_pages_max')},
              round(time.time() - t0, 1), 's', flush=True)

    n_req = {'kmarket-hier': 500, 'conference3': 500, 'gpms': 60, 'itrust3-10': 80}
    for name in ('kmarket-hier', 'conference3', 'gpms', 'itrust3-10'):
        tree, _, xi = C.load_set(name)
        reqs = C.requests(tree, xi, n_req[name])
        out[name] = {}
        for k in (2, 16):
            out[name][str(k)] = _summ(C.Engine(tree, xi, k, 'ii'), reqs, k)
            log(name, k, out[name][str(k)])
    path = C.DATA / 'xacml_policies_xpa' / 'itrust3-40.xml'
    tree = C.compile_files([path], name='itrust3-40')
    xi = frozenset(k for k in tree.keys if not k.selector and k.attr_id.endswith(('subject-id', 'action-id')))
    reqs = C.requests(tree, xi, 150) + W.W3(tree, xi).requests(150)
    out['itrust3-40'] = {}
    for k in (2, 16):
        out['itrust3-40'][str(k)] = _summ(C.Engine(tree, xi, k, 'ii'), reqs, k)
        log('itrust3-40', k, out['itrust3-40'][str(k)])
    notes['itrust3-40'] = {'root_equals_u2_package': out['itrust3-40']['16']['root_hash'] == pkg['xacml_itrust3_40']['manifest']['root']['h']}

    # the IAM stores, drawn exactly as 02_u2_data/export_u3_stores.py draws them (same random streams)
    docs, _ = I.load_corpus('snapshot')
    names = sorted(docs)
    rng = random.Random(K.SEED + 41)
    w4 = I.W4(I.load_registry(), K.SEED + 42)
    pick = rng.sample(names, 3)
    w4.requests([docs[n] for n in pick], 60)                 # the identity store of the package (stream position)
    bundle, tot = [], 0
    for n in rng.sample(names, len(names)):
        if tot >= 300:
            break
        kk = len(I.stmts(docs[n]))
        if 0 < kk and tot + kk <= 400:
            bundle.append(n)
            tot += kk
    gdocs = [docs[n] for n in bundle]
    reqs = [K.DReq(I.ctx_of(r)) for r in w4.requests(gdocs, 120)]
    tree = I.identity_tree('bundle', gdocs, 'trie')
    out['iam_bundle'] = {}
    for k in (2, 16):
        out['iam_bundle'][str(k)] = _summ(I.engine(tree, k=k), reqs, k)
        log('iam_bundle', k, out['iam_bundle'][str(k)])
    notes['iam_bundle'] = {'root_equals_u2_package': out['iam_bundle']['16']['root_hash'] == pkg['iam_bundle']['manifest']['root']['h'],
                           'policies': len(bundle), 'statements': tot}
    tree = I.store_tree('corpus', [('role/' + n, [docs[n]]) for n in names], 'trie')
    reqs = []
    for _ in range(600):
        nm = rng.choice(names)
        reqs.append(K.DReq(I.ctx_of(w4.requests([docs[nm]], 1, principal='role/' + nm)[0])))
    out['iam_corpus_1729'] = {}
    for k in (2, 16):
        out['iam_corpus_1729'][str(k)] = _summ(I.engine(tree, k=k), reqs, k)
        log('iam_corpus_1729', k, out['iam_corpus_1729'][str(k)])
    notes['iam_corpus_1729'] = {'root_equals_u2_package':
                                out['iam_corpus_1729']['16']['root_hash'] == pkg['iam_corpus_1729_identities']['manifest']['root']['h']}

    events, _ = B.load_uci()
    sub = events[:150000]
    store = B.IntervalStore('uci-150k', 'resource', 'subject')
    B.replay_uci(sub, 86400, store)
    log_ = B.PairLog(sub)
    pairs = sorted(log_.by_pair)
    reqs = []
    for n in range(600):
        e0 = sub[rng.randrange(len(sub))]
        pair = (e0[3], e0[4]) if n % 4 else (rng.choice(pairs)[0], rng.choice(pairs)[1])
        v = e0[1] + rng.randrange(-86400, 7 * 86400)
        reqs.append(K.DReq(store.ctx(pair[0], v, pair[1])))
    out['uci_asof_150k'] = {'16': _summ(store.eng, reqs, 16)}
    log('uci_asof_150k', 16, out['uci_asof_150k']['16'])
    notes['uci_asof_150k'] = {'root_equals_u2_package':
                              out['uci_asof_150k']['16']['root_hash'] == pkg['uci_asof_first_150000_events']['manifest']['root']['h']}
    try:
        xi2 = [B.KV, store.KC, store.KI]
        e2 = K.Engine2(store.tree, xi2, 2, 'ii', hcap=64, free=('resource', 'vtime', 'subject') + I.FREE)
        out['uci_asof_150k']['2'] = _summ(e2, reqs, 2)
        log('uci_asof_150k', 2, out['uci_asof_150k']['2'])
        notes['uci_asof_150k']['k2'] = ('the same semantic tree (the canonical 16-ary radix trie of U2) indexed with binary '
                                        'split pages by a static Engine2 build; U2 itself only published k = 16')
    except Exception as ex:                                   # reported, not hidden
        notes['uci_asof_150k']['k2'] = 'not available: %s: %s' % (type(ex).__name__, ex)
    return {'source': 'provisional_json_pages', 'note': 'canonical JSON pages of the U1 / U2 engines (header mode ii, token cap 64 '
            'for IAM / UCI); certificates are S1, index pages only; request samples as in U1 E2 and in the U2 package',
            'checks': notes, 'seconds': round(time.time() - t0, 1), 'stores': out}


def load_shapes():
    if SHAPES_V2.exists():
        raw = U.load(SHAPES_V2)
        stores = {}
        for name, ks in (raw.get('stores', raw) if isinstance(raw, dict) else {}).items():
            if not isinstance(ks, dict):
                continue
            good = {str(k): v for k, v in ks.items() if str(k).isdigit() and isinstance(v, dict)
                    and all(f in v for f in ('n_pages', 'b_max', 'cert_pages_mean', 'cert_pages_max'))}
            if good:
                stores[name] = good
        if not stores:
            raise SystemExit(f'{SHAPES_V2}: no store with n_pages, b_max, cert_pages_mean and cert_pages_max per k')
        return {'source': 'v2_binary_pages', 'file': os.path.relpath(SHAPES_V2, HERE).replace('\\', '/'), 'stores': stores}
    if SHAPES_PROV.exists() and '--reshape' not in ARGS:
        return U.load(SHAPES_PROV)
    if K is None:
        raise SystemExit('no work/store_shapes_v2.json and the U1 / U2 code is not importable here (%s)' % U.IMPORT_ERROR)
    sp = provisional_shapes()
    U.dump(SHAPES_PROV, sp)
    return sp


def pow2(n):
    return 1 if n <= 1 else 2 ** math.ceil(math.log2(n))


# ------------------------------------------------------------------ the benchmark runs
def bench_input(shapes):
    rows, big = [], 3e7 if QUICK else 7e8
    for store, ks in shapes['stores'].items():
        for k in sorted(ks, key=int):
            s = ks[k]
            c = pow2(math.ceil(s['cert_pages_max']))
            for t in (sweep_of(store) if (int(k) == 16 and not QUICK) else (1,)):
                rows.append({'id': f'{store}@k{k}' + ('' if t == 1 else f'/chunks{t}'), 'store': store, 'k': str(k),
                             'n_pages': int(s['n_pages']), 'b_max': int(s['b_max']), 'c': c if t == 1 else 0, 'chunks': t})
    return rows, big


def run_bench(rows, big, cgo, tag, procs=None, online_only=False):
    inp, outp = PIRW / f'in_{tag}.json', PIRW / f'out_{tag}.json'
    if '--reuse' in ARGS and outp.exists() and inp.exists() and U.load(inp) == rows:
        doc = U.load(outp)                      # assemble again from the last benchmark output
        doc.setdefault('wall_seconds', None)
        doc['reused'] = True
        return doc
    U.dump(inp, rows)
    if outp.exists():
        outp.unlink()
    cmd = [EXE, '-in', inp, '-out', outp, '-reps', 3 if QUICK else 7, '-max_elems', big, '-full_setup_limit', 2e9 if QUICK else 2e10]
    if online_only:
        cmd.append('-online_only')
    r, sec = sh(cmd, PIRW, go_env(cgo, procs), PIRW / f'log_{tag}.txt', timeout=7200)
    if r.returncode != 0 or not outp.exists():
        raise SystemExit(f'pirbench ({tag}) failed:\n' + r.stderr[-3000:])
    doc = U.load(outp)
    doc['wall_seconds'] = sec
    U.dump(outp, doc)
    return doc


def cpu_model():
    try:
        if os.name == 'nt':
            r = subprocess.run(['powershell', '-NoProfile', '-Command',
                                '(Get-CimInstance Win32_Processor).Name; (Get-CimInstance Win32_Processor).NumberOfCores; '
                                '[math]::Round((Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory/1GB,1)'],
                               capture_output=True, text=True, timeout=60)
            a = [x.strip() for x in r.stdout.splitlines() if x.strip()]
            return {'cpu': a[0], 'physical_cores': int(a[1]), 'ram_gib': float(a[2])}
        txt = Path('/proc/cpuinfo').read_text()
        mem = int(re.search(r'MemTotal:\s+(\d+)', Path('/proc/meminfo').read_text()).group(1)) / 2 ** 20
        return {'cpu': re.search(r'model name\s*:\s*(.*)', txt).group(1), 'physical_cores': None, 'ram_gib': round(mem, 1)}
    except Exception as ex:
        return {'cpu': platform.processor(), 'error': str(ex)}


# ------------------------------------------------------------------ tables
def assemble(shapes, d_def, d_one):
    by_def = {r['id']: r for r in d_def['results']}
    by_one = {r['id']: r for r in d_one['results']} if d_one else {}
    pir, table, sweep = {}, [], {}
    for store, ks in shapes['stores'].items():
        pir[store] = {}
        for k in sorted(ks, key=int):
            s, r = ks[k], by_def.get(f'{store}@k{k}')
            if r is None:
                continue
            row = dict(r)
            one = by_one.get(r['id'])
            if one and one.get('status') == 'ok':
                row['gomaxprocs_1'] = {'answer_ms': one['times']['answer_ms'], 'query_ms': one['times']['query_ms'],
                                       'answer_mib_per_s_library_formula': one['rate']['answer_mib_per_s_library_formula']}
            pir[store][k] = row
            n, b = int(s['n_pages']), int(s['b_max'])
            c = pow2(math.ceil(s['cert_pages_max']))
            lvl = math.ceil(math.log2(max(n, 2)))
            oram_page = 2 * ORAM_Z * (lvl + 1) * b
            d_bytes = s.get('index_bytes')
            line = {'store': store, 'k': int(k), 'n_pages': n, 'b_max': b, 'c_fixed_queries': c,
                    'padded_store_bytes': n * b, 'padding_inflation_over_index_bytes': round(n * b / d_bytes, 1) if d_bytes else None,
                    'V_plain': {'cert_bytes_mean': s.get('cert_bytes_mean'), 'cert_pages_mean': s['cert_pages_mean'],
                                'cert_pages_max': s['cert_pages_max'], 'round_trips_s1_mean': s.get('s1_round_trips_mean'),
                                'round_trips_one_shot': 1, 'tls_bytes': None, 'latency_ms': None},
                    'A1_padded': {'bucketed_bytes_mean': s.get('a1_bucketed_padded_bytes_mean'),
                                  'bucketed_bytes_from_mean_pages': pow2(math.ceil(s['cert_pages_mean'])) * b,
                                  'fixed_c_bytes': c * b, 'paced_latency_ms': None, 'tls_padded_bytes': None,
                                  'note': 'Theorem 2 column: page count padded to a power of two, every page to B_max; pacing and '
                                          'TLS record padding are measured in U3.2'},
                    'ORAM_model': {'bytes_per_page_access': oram_page, 'bytes_per_request_mean_pages': round(s['cert_pages_mean'] * oram_page),
                                   'bytes_per_request_fixed_c': c * oram_page, 'tree_levels': lvl, 'Z': ORAM_Z,
                                   'note': 'model only (U0 p4 formula: 2 Z (ceil(log2 N) + 1) blocks of B_max per access); nothing was run'}}
            if r.get('status') == 'ok':
                t, z, q = r['times'], r['sizes'], r['request_with_c_queries']
                hint = t['hint']
                line['P_simplepir'] = {
                    'measured': True, 'kernel': 'C (cgo)' if d_def['cgo_kernel'] else 'pure Go port',
                    'p': r['params']['p'], 'L': r['params']['L'], 'M': r['params']['M'], 'Ne': r['params']['Ne_zp_elements_per_record'],
                    'hint_bytes_per_epoch': z['hint_bytes'], 'query_bytes': z['query_bytes_per_query'], 'answer_bytes': z['answer_bytes_per_query'],
                    'upload_bytes_per_request': q['upload_bytes'], 'download_bytes_per_request': q['download_bytes'],
                    'online_bytes_per_request': q['upload_bytes'] + q['download_bytes'],
                    'client_cpu_ms_per_request': round(q['client_query_ms_measured'] + q.get('client_recover_ms_measured', 0), 3),
                    'server_cpu_ms_per_request': round(q['server_answer_ms_measured'], 3),
                    'server_answer_ms_per_query_median': t['answer_ms']['median'],
                    'server_answer_ms_per_query_min_max': [t['answer_ms']['min'], t['answer_ms']['max']],
                    'server_answer_ms_per_query_median_gomaxprocs_1': (row.get('gomaxprocs_1') or {}).get('answer_ms', {}).get('median'),
                    'client_query_ms_median': t['query_ms']['median'], 'client_recover_ms_median': t.get('recover_ms', {}).get('median'),
                    'answer_mib_per_s': round(r['rate']['answer_mib_per_s_library_formula'], 1),
                    'hint_seconds_one_thread': hint.get('seconds_measured', hint.get('seconds_one_thread_extrapolated')),
                    'hint_seconds_is_extrapolated': 'seconds_measured' not in hint,
                    'db_matrix_bytes_squished': r['memory']['db_matrix_bytes_squished'],
                    'recovered_byte_for_byte': bool(r['correctness'].get('ok'))}
                pp = line['P_simplepir']
                plain = s.get('cert_bytes_mean') or 0
                line['ratios'] = {
                    'pir_online_over_plain': round(pp['online_bytes_per_request'] / plain, 2) if plain else None,
                    'pir_online_over_a1_fixed_c': round(pp['online_bytes_per_request'] / (c * b), 2),
                    'oram_fixed_c_over_pir_online': round(c * oram_page / pp['online_bytes_per_request'], 2),
                    'pir_download_per_query_over_b_max': round(pp['answer_bytes'] / b, 3),
                    'hint_over_b_max': round(pp['hint_bytes_per_epoch'] / b, 1),
                    'hint_over_index_bytes': round(pp['hint_bytes_per_epoch'] / d_bytes, 1) if d_bytes else None,
                    'hint_over_u0_square_model': (round(pp['hint_bytes_per_epoch'] / (math.ceil(math.sqrt(d_bytes)) * LWE_N * WORD), 1)
                                                  if d_bytes else None)}
            else:
                line['P_simplepir'] = {'measured': False, 'status': r.get('status')}
            table.append(line)
    for r in d_def['results']:
        if '/chunks' in r['id'] or sweep_of(r['id'].split('@k')[0]) != (1,):
            if r.get('status') != 'ok' or r['k'] != '16':
                continue
            base = r['id'].split('/')[0]
            t = int(r['chunks'])
            sweep.setdefault(base, []).append({
                'records_per_page': t, 'record_bytes': r['record_bytes'], 'p': r['params']['p'], 'L': r['params']['L'], 'M': r['params']['M'],
                'hint_bytes': r['sizes']['hint_bytes'], 'queries_per_page': t,
                'upload_bytes_per_page': t * r['sizes']['query_bytes_per_query'],
                'download_bytes_per_page': t * r['sizes']['answer_bytes_per_query'],
                'server_ms_per_page': round(t * r['times']['answer_ms']['median'], 3),
                'client_ms_per_page': round(t * (r['times']['query_ms']['median'] + r['times'].get('recover_ms', {}).get('median', 0)), 3),
                'recovered_byte_for_byte': bool(r['correctness'].get('ok'))})
    return pir, table, sweep


def findings(shapes, table, sweep):
    ok = [x for x in table if x['P_simplepir'].get('measured')]
    by = {}
    for x in ok:
        by.setdefault(x['store'], {})[x['k']] = x
    cmp_rows, wins = [], {'online_bytes': 0, 'server_cpu': 0, 'client_cpu': 0, 'hint': 0, 'queries': 0, 'stores': 0}
    for store, ks in by.items():
        if 2 in ks and 16 in ks:
            a, b = ks[2]['P_simplepir'], ks[16]['P_simplepir']
            row = {'store': store,
                   'c_k2': ks[2]['c_fixed_queries'], 'c_k16': ks[16]['c_fixed_queries'],
                   'b_max_k2': ks[2]['b_max'], 'b_max_k16': ks[16]['b_max'],
                   'online_bytes_k2': a['online_bytes_per_request'], 'online_bytes_k16': b['online_bytes_per_request'],
                   'server_ms_k2': a['server_cpu_ms_per_request'], 'server_ms_k16': b['server_cpu_ms_per_request'],
                   'client_ms_k2': a['client_cpu_ms_per_request'], 'client_ms_k16': b['client_cpu_ms_per_request'],
                   'hint_bytes_k2': a['hint_bytes_per_epoch'], 'hint_bytes_k16': b['hint_bytes_per_epoch']}
            row['k16_over_k2'] = {'online_bytes': round(row['online_bytes_k16'] / row['online_bytes_k2'], 3),
                                  'server_ms': round(row['server_ms_k16'] / row['server_ms_k2'], 3) if row['server_ms_k2'] else None,
                                  'client_ms': round(row['client_ms_k16'] / row['client_ms_k2'], 3) if row['client_ms_k2'] else None,
                                  'hint_bytes': round(row['hint_bytes_k16'] / row['hint_bytes_k2'], 3),
                                  'queries': round(row['c_k16'] / row['c_k2'], 3)}
            r = row['k16_over_k2']
            wins['stores'] += 1
            wins['online_bytes'] += r['online_bytes'] < 1
            wins['server_cpu'] += (r['server_ms'] or 9) < 1
            wins['client_cpu'] += (r['client_ms'] or 9) < 1
            wins['hint'] += r['hint_bytes'] < 1
            wins['queries'] += r['queries'] < 1
            cmp_rows.append(row)
    one_col = [x for x in ok if x['P_simplepir']['L'] == x['P_simplepir']['Ne']]
    hint_b = sorted(x['ratios']['hint_over_b_max'] for x in ok)
    dl_b = sorted(x['ratios']['pir_download_per_query_over_b_max'] for x in ok)
    u0 = sorted(x['ratios']['hint_over_u0_square_model'] for x in ok if x['ratios']['hint_over_u0_square_model'])
    pa = sorted(x['ratios']['pir_online_over_a1_fixed_c'] for x in ok)
    op = sorted(x['ratios']['oram_fixed_c_over_pir_online'] for x in ok)
    pl = sorted(x['ratios']['pir_online_over_plain'] for x in ok if x['ratios']['pir_online_over_plain'])
    rng = lambda xs: {'min': xs[0], 'median': xs[len(xs) // 2], 'max': xs[-1], 'n': len(xs)} if xs else {}  # noqa: E731
    P = lambda x: x['P_simplepir']  # noqa: E731
    big = max(ok, key=lambda x: P(x)['server_cpu_ms_per_request']) if ok else None
    headline = {
        'configurations_measured': len(ok),
        'hint_mib_per_epoch': rng(sorted(round(P(x)['hint_bytes_per_epoch'] / 2 ** 20, 2) for x in ok)),
        'online_kib_per_request': rng(sorted(round(P(x)['online_bytes_per_request'] / 1024, 1) for x in ok)),
        'server_cpu_ms_per_request': rng(sorted(P(x)['server_cpu_ms_per_request'] for x in ok)),
        'client_cpu_ms_per_request': rng(sorted(P(x)['client_cpu_ms_per_request'] for x in ok)),
        'answer_mib_per_s': rng(sorted(P(x)['answer_mib_per_s'] for x in ok)),
        'padding_inflation_over_index_bytes': rng(sorted(x['padding_inflation_over_index_bytes'] for x in ok
                                                         if x['padding_inflation_over_index_bytes'])),
        'costliest_request': ({'store': big['store'], 'k': big['k'], 'c': big['c_fixed_queries'],
                               'server_cpu_ms': P(big)['server_cpu_ms_per_request'], 'online_bytes': P(big)['online_bytes_per_request']}
                              if big else None),
        'k16_lower_online_bytes_on': [r['store'] for r in cmp_rows if r['k16_over_k2']['online_bytes'] < 1],
        'k16_higher_online_bytes_on': [r['store'] for r in cmp_rows if r['k16_over_k2']['online_bytes'] >= 1],
        'k16_lower_hint_on': [r['store'] for r in cmp_rows if r['k16_over_k2']['hint_bytes'] < 1],
        'k16_higher_hint_on': [r['store'] for r in cmp_rows if r['k16_over_k2']['hint_bytes'] >= 1],
        'k16_lower_server_cpu_on': [r['store'] for r in cmp_rows if (r['k16_over_k2']['server_ms'] or 9) < 1],
        'k16_over_k2_online_bytes': rng(sorted(r['k16_over_k2']['online_bytes'] for r in cmp_rows)),
        'k16_over_k2_hint_bytes': rng(sorted(r['k16_over_k2']['hint_bytes'] for r in cmp_rows)),
        'k16_over_k2_queries': rng(sorted(r['k16_over_k2']['queries'] for r in cmp_rows)),
    }
    return {
        'headline': headline,
        'k16_versus_k2': {'rows': cmp_rows, 'stores_where_k16_is_lower': wins,
                          'reading': 'fixed c page queries per request (c = largest certificate of the sample, padded to a power of two); '
                                     'every query is one full pass over the padded store'},
        'layout': {'configurations_measured': len(ok), 'one_record_per_column': len(one_col),
                   'reading': 'PickParams stacks the Z_p digits of a record in one column; when a page needs more digits than '
                              'sqrt(N * Ne) the matrix has L = Ne rows and one page per column, so the answer to one query is one '
                              'padded page in 32-bit words and the hint is n * L words'},
        'hint_bytes_over_b_max': rng(hint_b),
        'answer_bytes_per_query_over_b_max': rng(dl_b),
        'hint_measured_over_u0_square_model': {**rng(u0), 'reading': 'U0 Table 3 priced the hint as sqrt(D) * n words for a square byte matrix '
                                               'over the unpadded store; the measured layout cannot put a page into sqrt(D) bytes'},
        'pir_online_bytes_over_a1_fixed_c_bytes': rng(pa),
        'pir_online_bytes_over_plain_certificate_bytes': rng(pl),
        'oram_model_bytes_over_pir_online_bytes': rng(op),
        'chunked_layout_sweep': sweep,
    }


def main():
    t0 = time.time()
    U.RESULTS.mkdir(parents=True, exist_ok=True)
    cgo = CGO
    prep = prepare(cgo)
    bld = build(cgo)
    print('prepared', prep['mode'], '| built in', bld['build_seconds'], 's |', bld['go_version'], flush=True)
    tests = upstream_tests(cgo, prep)
    print('upstream tests', tests['ok'], len(tests['passed']), 'passed', tests['seconds'], 's', flush=True)
    shapes = load_shapes()
    print('shapes from', shapes['source'], {s: sorted(v, key=int) for s, v in shapes['stores'].items()}, flush=True)
    rows, big = bench_input(shapes)
    sfx = '_quick' if QUICK else ''
    d_def = run_bench(rows, big, cgo, 'default' + sfx)
    print('default pass', d_def['wall_seconds'], 's', flush=True)
    base = [dict(r, c=0) for r in rows if r['chunks'] == 1]
    d_one = run_bench(base, big, cgo, 'gomaxprocs1' + sfx, procs=1, online_only=True)
    print('GOMAXPROCS=1 online-only pass', d_one['wall_seconds'], 's', flush=True)
    pir, table, sweep = assemble(shapes, d_def, d_one)
    machine = cpu_model()
    res = {
        'meta': {
            'experiment': 'E9 part 2: SimplePIR (Henzinger et al., USENIX Security 2023) measured on the page stores; Profile P',
            'quick': QUICK, 'date': time.strftime('%Y-%m-%d %H:%M:%S'), 'seconds': None,
            'simplepir': {'source': '01_external_data/pir/simplepir (read-only)', 'work_copy': 'work/simplepir_bench/simplepir',
                          'prepared': prep, 'lwe_n': LWE_N, 'logq': 32, 'parameters': 'SimplePIR.PickParams(N, 8 * B_max, 1024, 32)'},
            'kernel': ('C kernels of pir.c through cgo' if d_def['cgo_kernel'] else
                       'pure-Go port of pir.c (no C compiler on this machine); server and hint throughput are a lower bound on the '
                       'C kernel, which upstream builds with -O3 -march=native'),
            'toolchain': bld, 'upstream_tests': tests, 'machine': machine,
            'go_runtime': {k: d_def.get(k) for k in ('go', 'goos', 'goarch', 'gomaxprocs', 'num_cpu', 'cgo_kernel', 'reps', 'clock',
                                                      'measuring_thread_pinned_to_cpu', 'cpu_calibration_us')},
            'timing_method': 'high-resolution clock; an operation shorter than 2 ms is repeated inside every sample; 7 samples on the '
                             'first record and 4 on each of two others (3 and 2 in quick mode); median, minimum and maximum are kept. '
                             'On Windows the measuring thread is bound to the logical CPU that runs a fixed integer loop fastest '
                             '(a hybrid processor otherwise mixes performance and efficiency cores into one sample)',
            'threads': 'SimplePIR is single-threaded: Query, Answer and Recover run on one thread in both passes. The default pass '
                       f"has GOMAXPROCS={d_def['gomaxprocs']} (garbage collector and, for large stores, the parallel hint computation); "
                       'the second pass repeats Query and Answer with GOMAXPROCS=1',
            'record_model': 'one record = one index page padded to B_max bytes (8 * B_max bits); attribute (support) pages are not in the store',
            'request_model': 'c independent page queries per request, c = largest certificate of the sample padded to a power of two; '
                             'per-query numbers are reported so that any other c can be derived',
            'database_content': 'random Z_p digits as in MakeRandomDB (a fast generator instead of the library sampler), three records '
                                'planted from known bytes and recovered',
            'rerun_on_linux_with_gcc': 'python3 -I -B -X utf8 run_u33_pir.py --cgo',
            'bench_wall_seconds': {'default': d_def['wall_seconds'], 'gomaxprocs_1_online_only': d_one['wall_seconds']},
        },
        'shapes': shapes,
        'pir': pir,
        'profiles_table': table,
        'findings': findings(shapes, table, sweep),
    }
    res['meta']['all_measured_shapes_recovered'] = all(r.get('correctness', {}).get('ok') for r in d_def['results'] if r.get('status') == 'ok')
    res['meta']['shapes_skipped'] = [r['id'] + ': ' + r['status'] for r in d_def['results'] if r.get('status') != 'ok']
    res['meta']['seconds'] = round(time.time() - t0, 1)
    U.dump(OUT, res)
    print('wrote', OUT.relative_to(HERE), res['meta']['seconds'], 's | recovered byte for byte on every measured shape:',
          res['meta']['all_measured_shapes_recovered'], '| skipped:', res['meta']['shapes_skipped'])


if __name__ == '__main__':
    main()
