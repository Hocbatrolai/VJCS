import sys; sys.dont_write_bytecode = True
r"""U5 test suite: the Lean 4 development, its kernel axiom audit, the four-language parity
run, the two probes, the seal; the U5b closure: (B1) Pair, the WIRE v2.1 patch, the direct
four-way check; and the U5c completion: the reductions of Theorem 3, Lemma 4, Proposition 9,
Theorem 2 and its corollaries, the epoch proposition and the cryptographic binding (T17-T19).

    python -I -B -X utf8 test_u5_all.py            all tests (T01-T19); writes results/u5_test_report.json
                                                    and results/u5_lean_theorems_and_parity.json
    python -I -B -X utf8 test_u5_all.py T04,T05    selected tests
    python -I -B -X utf8 test_u5_all.py clean      as the first form, after `lake clean` (a build from scratch);
                                                    also writes results/u5_test_report_clean.json
"""
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(HERE / 'src'))
import u5_lean_inventory as INV  # noqa: E402
import u5_catalog as CAT  # noqa: E402
import u5b_make_v21 as MK  # noqa: E402  (text only: reads the U3 sources, imports nothing of them)

LEAN = HERE / 'lean'
WORK = HERE / 'work'
RES = HERE / 'results'
EXE = LEAN / '.lake' / 'build' / 'bin' / 'u5_golden_check.exe'
GOLDEN = PROJECT / '01_u1_theory_compiler' / 'results' / 'u1_golden_vectors.json'
AUX = RES / 'u5_aux_vectors.json'
TIERS = PROJECT / '04_u4_azure' / 'work' / 'tiers_offline.json'
OUTJ = WORK / 'u5_golden_check_out.json'
ARGS = sys.argv[1:]
CLEAN = 'clean' in ARGS
GOLDEN7 = ['values', 'folds', 'lemma5', 'proposition6', 'theorem1', 'theorem7', 'certificates']
AUX5 = ['theorem4_bag_free', 'header_compiler', 'rule_L', 'closure_bag', 'tier_law']
U5C_VEC = RES / 'u5c_vectors.json'
U5C_PROBE = RES / 'u5c_probe_findings.json'
U5C_SECTIONS = ['theorem3a_cnf', 'theorem3b_vc', 'theorem3bstar_qsat', 'theorem3c_dp', 'merkle_rfc9162', 'theorem2_padding',
                'epoch_trie']
PY = [sys.executable, '-I', '-B', '-X', 'utf8']
SHARED = {}


def load(p):
    return json.loads(Path(p).read_text(encoding='utf-8'))


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def run(cmd, cwd=HERE, timeout=1800, env=None):
    return subprocess.run([str(c) for c in cmd], cwd=str(cwd), env=env, capture_output=True, text=True, encoding='utf-8',
                          errors='replace', timeout=timeout)


class T:
    def __init__(self):
        self.n, self.fail = 0, []

    def ok(self, cond, what):
        self.n += 1
        if not cond:
            self.fail.append(what)


# ------------------------------------------------------------------ T01 seal
def t01_seal(t):
    r = run(PY + [PROJECT / '00_u0_strategic_architecture' / 'probes' / 'p0_seal_snapshot.py', 'compare',
                  PROJECT / '00_u0_strategic_architecture' / 'evidence' / 'seal_baseline_manifest.tsv'], timeout=900)
    out = r.stdout
    (WORK / 'seal_check_output.txt').write_text(out[:4000], encoding='utf-8')
    t.ok('SEAL_CHECK PASS' in out, 'seal check of the conference tree')
    m = re.search(r'files now=(\d+) base=(\d+) added=(\d+) removed=(\d+) changed=(\d+)', out)
    t.ok(bool(m) and m.group(1) == m.group(2) == '6505' and m.group(3) == m.group(4) == m.group(5) == '0',
         'sealed tree 6505/6505, 0 added/removed/changed')
    m2 = re.search(r'created/modified since baseline=(\d+)', out)
    t.ok(bool(m2) and m2.group(1) == '0', '0 __pycache__ created since the U0 baseline')
    r2 = run(PY + [HERE / 'src' / 'u5_guard.py', 'compare'], timeout=900)
    (WORK / 'readonly_check_output.txt').write_text(r2.stdout[:4000], encoding='utf-8')
    t.ok('READONLY_CHECK PASS' in r2.stdout,
         'read-only trees 00_u0 .. 04_u4 and 01_external_data unchanged; 0 new __pycache__')
    m3 = re.search(r'files now=(\d+) base=(\d+) added=(\d+) removed=(\d+) changed=(\d+)', r2.stdout)
    t.ok(not list(HERE.rglob('__pycache__')), 'no __pycache__ under 05_u5_lean_core')
    return {'seal': out.strip().splitlines()[-1] if out.strip() else '',
            'sealed_files': int(m.group(1)) if m else None,
            'readonly_files': int(m3.group(1)) if m3 else None,
            'readonly': r2.stdout.strip().splitlines()[:2]}


# ------------------------------------------------------------------ T02 hygiene
def lean_files():
    return sorted(p for p in LEAN.rglob('*.lean') if '.lake' not in p.parts)


def t02_hygiene(t):
    pys = sorted(HERE.rglob('*.py'))
    for p in pys:
        t.ok(p.read_text(encoding='utf-8').startswith('import sys; sys.dont_write_bytecode = True'),
             f'{p.name} starts with dont_write_bytecode')
    files = lean_files() + [LEAN / 'lakefile.toml', LEAN / 'lean-toolchain']
    for p in files:
        raw = p.read_bytes()
        t.ok(not raw.startswith(b'\xef\xbb\xbf'), f'{p.name}: no BOM')
        t.ok(b'\r\n' not in raw, f'{p.name}: LF line ends')
        try:
            raw.decode('utf-8')
            good = True
        except UnicodeDecodeError:
            good = False
        t.ok(good, f'{p.name}: UTF-8')
    t.ok((LEAN / 'lean-toolchain').read_text(encoding='utf-8').strip() == 'leanprover/lean4:v4.36.0', 'toolchain v4.36.0')
    # text discipline of the theorem modules
    hits = INV.text_scan()
    for w, where in hits.items():
        t.ok(not where, f'forbidden word "{w}" in the theorem modules: {where[:3]}')
    # the checker executable may use `partial`, nothing else of the list, and no import outside the package
    exe_src = [p for p in lean_files() if p.parent.name == 'U5Check' or p.name in ('Main.lean', 'U5Check.lean')]
    ex_hits = INV.text_scan(exe_src)
    for w, where in ex_hits.items():
        if w not in ('partial', 'import outside the package'):
            t.ok(not where, f'forbidden word "{w}" in the checker: {where[:3]}')
    for p in lean_files():
        for line in INV.strip_comments(p.read_text(encoding='utf-8')).split('\n'):
            m = re.match(r'^\s*import\s+(\S+)', line)
            if m:
                t.ok(m.group(1).split('.')[0] in ('CertHier', 'U5Check'), f'{p.name}: import {m.group(1)} stays in the package')
    man = load(LEAN / 'lake-manifest.json') if (LEAN / 'lake-manifest.json').exists() else {'packages': None}
    t.ok(man.get('packages') == [], 'lake-manifest.json: no external package')
    toml = (LEAN / 'lakefile.toml').read_text(encoding='utf-8')
    t.ok('require' not in toml, 'lakefile.toml has no `require`')
    root = {m for m in re.findall(r'^import CertHier\.(\S+)', (LEAN / 'CertHier.lean').read_text(encoding='utf-8'), flags=re.M)}
    t.ok(root == set(INV.ORDER), 'CertHier.lean imports exactly the audited modules')
    on_disk = {p.stem for p in (LEAN / 'CertHier').glob('*.lean')} - {'AxiomAudit'}
    t.ok(on_disk == set(INV.ORDER), 'every module file under CertHier/ is audited')
    lines = {p.name: len(p.read_text(encoding='utf-8').splitlines()) for p in lean_files()}
    thm = sum(v for k, v in lines.items() if k[:-5] in INV.ORDER)
    return {'python_scripts': len(pys), 'lean_files': len(lean_files()), 'lean_lines': lines,
            'theorem_module_lines': thm, 'checker_lines': sum(lines[p.name] for p in exe_src),
            'forbidden_words_in_theorem_modules': {w: len(v) for w, v in hits.items()},
            'partial_defs_in_checker': len(ex_hits['partial'])}


# ------------------------------------------------------------------ T03 build
def t03_build(t):
    env = INV.lean_env()
    info = {'clean': CLEAN}
    if CLEAN:
        r0 = run([INV.LAKE, 'clean'], cwd=LEAN, env=env)
        t.ok(r0.returncode == 0, 'lake clean')
    t0 = time.time()
    r = run([INV.LAKE, 'build'], cwd=LEAN, env=env, timeout=3600)
    info['seconds'] = round(time.time() - t0, 1)
    out = r.stdout + r.stderr
    (WORK / 'lake_build_output.txt').write_text(out[-20000:], encoding='utf-8')
    t.ok(r.returncode == 0, 'lake build exit code 0')
    t.ok('Build completed successfully' in out, 'lake build completed')
    t.ok(not re.search(r'^error', out, flags=re.M), 'no error in the build output')
    warnings = len(re.findall(r'^warning', out, flags=re.M))
    t.ok(warnings == 0, f'no warning in the build output ({warnings})')
    t.ok('sorry' not in out, 'the build output does not mention sorry')
    t.ok(EXE.exists(), 'u5_golden_check.exe exists')
    m = re.search(r'\((\d+) jobs\)', out)
    info['jobs'] = int(m.group(1)) if m else None
    v = run([INV.LAKE, '--version'], cwd=LEAN, env=env)
    info['lake'] = v.stdout.strip()
    t.ok('Lean version 4.36.0' in v.stdout, 'Lean 4.36.0')
    info['exe_bytes'] = EXE.stat().st_size if EXE.exists() else None
    info['warnings'] = warnings
    return info


# ------------------------------------------------------------------ T04 kernel axiom audit
def t04_axioms(t):
    thms = INV.theorems()
    t.ok(INV.AUDIT.exists() and INV.AUDIT.read_text(encoding='utf-8') == INV.audit_text(),
         'AxiomAudit.lean is the file the generator writes for the current sources')
    res, out, rc = INV.run_audit()
    (WORK / 'axiom_audit_output.txt').write_text(out, encoding='utf-8')
    t.ok(rc == 0, 'Lean accepts AxiomAudit.lean')
    t.ok(not re.search(r'error', out), 'no error in the audit output')
    names = [x['name'] for x in thms]
    t.ok(len(set(names)) == len(names), 'theorem names are unique')
    missing = [n for n in names if n not in res]
    t.ok(not missing, f'every theorem has an audit line (missing {missing[:3]})')
    t.ok(len(res) == len(names), f'{len(res)} audit lines for {len(names)} theorems')
    for n, ax in res.items():
        t.ok('sorryAx' not in ax, f'{n} depends on sorryAx')
        t.ok(set(ax) <= INV.ALLOWED, f'{n} depends on {sorted(set(ax) - INV.ALLOWED)}')
    t.ok('sorryAx' not in out, 'sorryAx does not occur in the audit output')
    dist = {}
    for ax in res.values():
        k = '{' + ', '.join(sorted(ax)) + '}'
        dist[k] = dist.get(k, 0) + 1
    for k in CAT.KEY:
        t.ok('CertHier.' + k in res, f'key theorem {k} is audited')
    SHARED['axioms'] = res
    SHARED['theorems'] = thms
    return {'theorems': len(names), 'definitions': INV.definitions(), 'axiom_sets': dist,
            'axiom_free': dist.get('{}', 0), 'allowed': sorted(INV.ALLOWED)}


# ------------------------------------------------------------------ T05 golden vectors, four languages
def run_exe(out_path, env=None):
    return run([EXE, GOLDEN, AUX, out_path, TIERS], timeout=1800, env=env)


def t05_golden(t):
    t0 = time.time()
    r = run_exe(OUTJ)
    secs = round(time.time() - t0, 2)
    (WORK / 'u5_golden_check_stdout.txt').write_text(r.stdout, encoding='utf-8')
    t.ok(r.returncode == 0, 'u5_golden_check exit code 0')
    t.ok('U5_GOLDEN_CHECK PASS' in r.stdout, 'U5_GOLDEN_CHECK PASS')
    j = load(OUTJ)
    secs_by = {s['name']: s for s in j['sections']}
    for nm in GOLDEN7 + AUX5:
        t.ok(nm in secs_by, f'section {nm} was run')
        if nm in secs_by:
            t.ok(secs_by[nm]['checks'] > 0, f'section {nm} has checks')
            t.ok(secs_by[nm]['mismatches'] == 0, f"section {nm}: {secs_by[nm]['mismatches']} mismatches")
    t.ok(j['total_mismatches'] == 0, 'zero mismatches in total')
    t.ok(j['total_checks'] == sum(s['checks'] for s in j['sections']), 'the total is the sum of the sections')
    t.ok(j['golden_sha256'] == sha(GOLDEN), 'the executable read the golden file of U1 as it is on disk')
    t.ok(j['aux_sha256'] == sha(AUX), 'the executable read the aux file as it is on disk')
    t.ok(j['lean'].startswith('4.36.0'), 'the executable was compiled by Lean 4.36.0')
    g = load(GOLDEN)
    t.ok(list(g.keys()) == ['meta'] + GOLDEN7, 'the golden file has the seven sections')
    # the checks cover the golden file: lower bounds from its own sizes
    n_comb = sum(len(v['combined']) for v in g['folds'].values())
    t.ok(secs_by['folds']['checks'] >= 2 * n_comb, 'every combined sequence is checked against the fold and Appendix C')
    n_masks = len(g['lemma5']['lifted_mask__family|parent|static_target_values|own_expression_can_fail'])
    t.ok(n_masks == 1540 and secs_by['lemma5']['checks'] >= n_masks, 'every lifted mask is checked')
    n_cuts = sum(len(s['cuts']) for s in g['theorem1'])
    t.ok(secs_by['theorem1']['checks'] >= 9 * n_cuts, 'every cut of theorem1 is checked (V, E, standard value, flags)')
    n_rows = sum(len(c['rows']) for c in g['theorem7'].values())
    t.ok(secs_by['theorem7']['checks'] >= 2 * n_rows, 'every row of theorem7 is checked')
    n_forged = sum(len(c['forged']) for c in g['certificates'])
    t.ok(secs_by['certificates']['checks'] >= 2 * len(g['certificates']) + 2 * n_forged,
         'every certificate and every forgery is checked')
    notes = {s['name']: s['notes'] for s in j['sections']}
    m = re.search(r'(\d+)', ' '.join(notes.get('rule_L', [])))
    only_l = int(m.group(1)) if m else 0
    t.ok(only_l > 0, 'some cut is settled by rule L and not by the U1 test')
    aux = load(AUX)
    SHARED['golden_out'] = j
    return {'seconds': secs, 'total_checks': j['total_checks'], 'total_mismatches': j['total_mismatches'],
            'sections': {s['name']: {'checks': s['checks'], 'mismatches': s['mismatches']} for s in j['sections']},
            'golden_sha256': j['golden_sha256'], 'lean': j['lean'],
            'golden': {'combined_sequences': n_comb, 'lifted_masks': n_masks, 'theorem1_cuts': n_cuts,
                       'theorem7_cases': len(g['theorem7']), 'theorem7_rows': n_rows, 'certificates': len(g['certificates']),
                       'forged': n_forged},
            'aux': {'theorem4_stores': len(aux['theorem4']), 'theorem4_cuts': sum(len(s['cuts']) for s in aux['theorem4']),
                    'theorem4_bag_free': sum(1 for s in aux['theorem4'] for c in s['cuts'] if c['bag_free']),
                    'theorem4_E_ne_V': sum(1 for s in aux['theorem4'] for c in s['cuts'] if c['E'] != c['V']),
                    'rule_l_records': len(aux['rule_l']['records']), 'rule_l_only': only_l,
                    'closure_px': len(aux['closure']['px']), 'closure_ancestors': len(aux['closure']['ancestors']),
                    'tier_traces': len(aux['tier'])},
            'occurrence_notes': notes.get('theorem1', []) + notes.get('theorem4_bag_free', [])}


# ------------------------------------------------------------------ T06 a stand-alone executable
def t06_standalone(t):
    data = EXE.read_bytes()
    for dll in (b'libleanshared', b'libLake', b'Lake.dll'):
        t.ok(dll not in data, f'the executable does not name {dll.decode()}')
    sysroot = os.environ.get('SystemRoot', r'C:\Windows')
    env = {'SystemRoot': sysroot, 'PATH': str(Path(sysroot) / 'System32'), 'TEMP': INV.TMP, 'TMP': INV.TMP}
    out2 = WORK / 'u5_golden_check_out_minimal_env.json'
    r = run_exe(out2, env=env)
    t.ok(r.returncode == 0 and 'U5_GOLDEN_CHECK PASS' in r.stdout, 'the executable runs without the Lean toolchain on PATH')
    a, b = load(OUTJ), load(out2)
    t.ok(a['sections'] == b['sections'], 'same result with a minimal environment')
    return {'exe_bytes': len(data), 'path_used': env['PATH']}


# ------------------------------------------------------------------ T07 the aux vectors are reproducible
def t07_aux(t):
    out = WORK / 'aux_regenerated.json'
    r = run(PY + [HERE / 'src' / 'u5_make_aux_vectors.py', out], timeout=1800)
    t.ok(r.returncode == 0, 'the aux generator runs')
    t.ok(out.exists() and out.read_bytes() == AUX.read_bytes(), 'regenerated aux vectors equal the stored file byte for byte')
    aux = load(AUX)
    g = load(GOLDEN)
    t.ok(set(aux['theorem7_stores']) == set(g['theorem7']), 'one compiled store per theorem7 case')
    t.ok(all(c['E_status'] == 'exact' for s in aux['theorem4'] for c in s['cuts']), 'every aux cut has an exact E(C)')
    t.ok(not any(c['bag_free'] and c['E'] != c['V'] for s in aux['theorem4'] for c in s['cuts']),
         'no bag-free aux cut with E(C) != V(C)')
    if out.exists():
        out.unlink()
    return {'bytes': AUX.stat().st_size, 'sha256': sha(AUX)}


# ------------------------------------------------------------------ T08 the two hidden preconditions
def t08_probes(t):
    out = WORK / 'probe_regenerated.json'
    r = run(PY + [HERE / 'src' / 'u5_probe_findings.py', out], timeout=900)
    t.ok(r.returncode == 0, 'the probe script runs')
    stored = load(RES / 'u5_probe_findings.json')
    t.ok(out.exists() and load(out) == stored, 'the probes reproduce the stored findings')
    a = stored['A_theorem7_all_needs_ordered_FA']['modes']
    good, bad = a['ordered (as compiled)'], a['ordered flag removed']
    t.ok(good['procedure_returns'] == good['W_all_reference'] and good['certificate_is_missing'] == [],
         'A: with the ordered flag the procedure returns W_all')
    t.ok(bad['V'] == ['D'] and bad['checker_accepts_the_certificate'] is True and bad['certificate_is_missing'] == ['ob-R5'],
         'A: without the flag the U1 checker accepts a certificate that misses ob-R5')
    b = stored['B_theorem4_needs_satisfiable_tests']
    deg = [v for k, v in b.items() if 'no passing value' in k]
    ctl = [v for k, v in b.items() if 'control' in k]
    t.ok(len(deg) == 1 and deg[0]['bag_free'] and deg[0]['key_read_once'] and not deg[0]['E_equals_V'],
         'B: a bag-free, key-read-once cut with E(C) != V(C)')
    t.ok(deg[0]['V'] == ['D', 'IP', 'P'] and deg[0]['E'] == ['D', 'IP'], 'B: V = {D, IP, P}, E = {D, IP}')
    t.ok(len(ctl) == 2 and all(v['bag_free'] and v['E_equals_V'] for v in ctl), 'B: the two controls have E(C) = V(C)')
    # the same facts as Lean theorems
    ax = SHARED.get('axioms') or INV.run_audit()[0]
    t.ok('CertHier.theorem4_needs_satisfiable_tests' in ax, 'B is a Lean theorem')
    if out.exists():
        out.unlink()
    return {'A': {'missing_without_flag': bad['certificate_is_missing'], 'accepted': bad['checker_accepts_the_certificate'],
                  'procedure': bad['procedure_returns'], 'reference': bad['W_all_reference']},
            'B': {'V': deg[0]['V'], 'E': deg[0]['E'], 'bag_free': deg[0]['bag_free'], 'key_read_once': deg[0]['key_read_once']}}


# ------------------------------------------------------------------ T09 the catalogue
def t09_catalog(t):
    thms = SHARED.get('theorems') or INV.theorems()
    ax = SHARED.get('axioms') or INV.run_audit()[0]
    by = {x['short']: x for x in thms}
    rows = []
    seen = set()
    for e in CAT.ENTRIES:
        t.ok(e['id'] not in seen, f"catalogue id {e['id']} is unique")
        seen.add(e['id'])
        for n in e['theorems']:
            t.ok(n in by, f"{e['id']}: theorem {n} exists")
            t.ok('CertHier.' + n in ax, f"{e['id']}: theorem {n} is audited")
            if n in by:
                rows.append({'id': e['id'], 'theorem': n, 'file': by[n]['file'], 'line': by[n]['line'],
                             'axioms': ax.get('CertHier.' + n)})
    t.ok({e['module'] for e in CAT.ENTRIES} == {1, 2, 3, 4, 5, 6, 7},
         'the catalogue covers the four theorem modules of U5 and the three of U5c')
    t.ok(set(CAT.GROUP) == seen, 'every catalogue entry belongs to one result of the paper')
    for k in CAT.KEY:
        t.ok(any(k in e['theorems'] for e in CAT.ENTRIES), f'key theorem {k} is in the catalogue')
    SHARED['catalog_rows'] = rows
    return {'entries': len(CAT.ENTRIES), 'theorems_listed': len(rows), 'not_mechanised': len(CAT.NOT_MECHANISED),
            'groups': len(set(CAT.GROUP.values()))}


# ------------------------------------------------------------------ T10 statements are about the right objects
def t10_statements(t):
    src = {p.stem: INV.strip_comments(p.read_text(encoding='utf-8')) for p in INV.modules()}
    main = INV.strip_comments((LEAN / 'Main.lean').read_text(encoding='utf-8'))
    ver = INV.strip_comments((LEAN / 'U5Check' / 'Verify.lean').read_text(encoding='utf-8'))
    # the executable calls the functions the theorems are about
    for fn in ('comb ', 'op a', 'gamma a', 'final a', 'ix.V', 'ix.value', 'ix.obligations', '.W ', 'Index.build', 'mkHdr',
               'pxBag', 'ancBag', 'runTier', 'countGe', 'profile depth', 'ix.occs', 'c2 ', 'c9 ', 'iamDecide',
               'liftedMaskOf', 'kappaP', 'ruleValue', 'table7', 'ix.obligations20', 'ix.pageCheck21', '.W20 '):
        t.ok(fn in main or fn in ver, f'the checker calls `{fn.strip()}`')
    # the theorems quantify over every list / tree / cut (no bounded check stands in for a proof)
    t.ok('theorem lemma1_appendixC (xs : List ChildInput)' in src['Algebra'], 'Lemma 1 is stated for every list of children')
    t.ok(re.search(r'theorem theorem1 \(ix : Index\) \(hv : ix\.Valid\) \(c : Cfg\)', src['Soundness']),
         'Theorem 1 is stated for every valid index and cut')
    t.ok('native_decide' not in ''.join(src.values()), 'no native_decide')
    n_decide = sum(len(re.findall(r'\bdecide\b', s)) for s in src.values())
    return {'kernel_decide_uses': n_decide}


# ------------------------------------------------------------------ T11 result files
def t11_results(t):
    t.ok((RES / 'u5_aux_vectors.json').exists() and (RES / 'u5_probe_findings.json').exists(), 'aux vectors and probe findings stored')
    p = RES / 'u5_lean_theorems_and_parity.json'
    info = {}
    if p.exists():
        j = load(p)
        info['stored_total_checks'] = j['parity']['total_checks']
        t.ok(j['parity']['total_mismatches'] == 0, 'stored parity result has zero mismatches')
        t.ok(len(j['theorems']) == len(INV.theorems()), 'stored theorem list matches the sources')
    return info


# ------------------------------------------------------------------ T12 deliverables
def t12_deliverables(t):
    info = {}
    for nm in ('U5_LEAN_CATALOG_EN.md', 'U5_SUMMARY_REPORT_VI.md'):
        p = HERE / nm
        info[nm] = p.exists()
        if p.exists():
            txt = p.read_text(encoding='utf-8')
            t.ok('{{' not in txt, f'{nm}: no unfilled placeholder')
            if nm.endswith('_VI.md'):
                first = [x for x in txt.splitlines() if x.startswith('## ')][0]
                t.ok(first.startswith('## MỤC 0 — PHÁT HIỆN MỚI, ĐIỀU BẤT NGỜ & SÁNG KIẾN ĐỘT PHÁ TRONG CHẶNG U5'),
                     'the report opens with MỤC 0')
            if nm.endswith('_EN.md'):
                t.ok('24/24' in txt and '26/26 complete' in txt and 'PARTIAL' not in txt,
                     'the catalogue says 24/24 main results, 26/26 complete, and has no PARTIAL line')
            else:
                t.ok('24/24' in txt and 'MỘT PHẦN' not in txt and 'U5b' in txt and 'U5c' in txt,
                     'the report carries the U5b closure and the U5c completion, 24/24')
                t.ok('## MỤC 0 — PHÁT HIỆN MỚI, ĐIỀU BẤT NGỜ & SÁNG KIẾN ĐỘT PHÁ TRONG CHẶNG U5c' in txt,
                     'the report opens with MỤC 0 of U5c')
            p4 = RES / 'u5_lean_theorems_and_parity.json'
            if p4.exists() and 'u5c' in load(p4):
                n5 = load(p4)['u5c']['check']['total_checks']
                t.ok(str(n5) in txt.replace('.', '').replace(',', ''), f'{nm} carries the current number of U5c checks')
            p3 = RES / 'u5b_four_way.json'
            if p3.exists():
                n_cert = load(p3)['counts']['certificates']
                t.ok(str(n_cert) in txt.replace('.', '').replace(',', ''), f'{nm} carries the current number of four-way certificates')
            p2 = RES / 'u5_lean_theorems_and_parity.json'
            if p2.exists():
                j = load(p2)
                t.ok(str(j['parity']['total_checks']) in txt.replace('.', '').replace(',', ''),
                     f'{nm} carries the current number of parity checks')
    return info


# ------------------------------------------------------------------ T13 brief facts
def t13_brief(t):
    brief = (HERE / 'U5_TASK_BRIEF_FROM_LEAD.md').read_text(encoding='utf-8')
    t.ok('u5_golden_check' in brief and 'AxiomAudit.lean' in brief, 'the brief names the executable and the audit file')
    for req in ('lean/CertHier/Algebra.lean', 'lean/CertHier/Header.lean', 'lean/CertHier/Closure.lean',
                'lean/CertHier/Soundness.lean', 'lean/CertHier/Exactness.lean', 'lean/CertHier/Obligations.lean',
                'lean/CertHier/Tiers.lean', 'lean/CertHier/AxiomAudit.lean', 'lean/Main.lean', 'src/u5_guard.py'):
        t.ok((HERE / req).exists(), f'{req} exists')
    b = (HERE / 'U5B_CLOSURE_PATCH_BRIEF.md').read_text(encoding='utf-8')
    t.ok('theorem7_v21' in b and 'u5b_four_way_check.py' in b and 'rich1_int_cmp' in b, 'the U5b brief names its three items')
    for req in ('lean/CertHier/WireV21.lean', 'v21_verifiers/StandaloneVerifier.java', 'v21_verifiers/verifier.rs',
                'v21_verifiers/u3_ref_v21.py', 'v21_verifiers/V21_PATCH.diff', 'src/u5b_four_way_check.py', 'src/u5b_make_v21.py',
                'results/u5b_four_way.json', 'results/u5b_pair_vectors.json'):
        t.ok((HERE / req).exists(), f'{req} exists')
    c = (HERE / 'U5C_FULL_24_OF_24_BRIEF.md').read_text(encoding='utf-8')
    t.ok('CertHier/Complexity.lean' in c and 'CertHier/Padding.lean' in c and 'CertHier/EpochCrypto.lean' in c,
         'the U5c brief names its three modules')
    for req in ('lean/CertHier/Complexity.lean', 'lean/CertHier/Padding.lean', 'lean/CertHier/EpochCrypto.lean',
                'src/u5c_make_vectors.py', 'src/u5c_probe_findings.py', 'results/u5c_vectors.json', 'results/u5c_probe_findings.json'):
        t.ok((HERE / req).exists(), f'{req} exists')
    return {}


# ------------------------------------------------------------------ T14 (B1) Pair, the catalogue is complete
def statement(code, name):
    """The text of a theorem statement, from its name to the `:=` that starts the proof."""
    m = re.search(r'theorem ' + re.escape(name) + r'\b(.*?):=', code, flags=re.S)
    return m.group(1) if m else ''


def t14_pair(t):
    ax = SHARED.get('axioms') or INV.run_audit()[0]
    ex = INV.strip_comments((LEAN / 'CertHier' / 'Exactness.lean').read_text(encoding='utf-8'))
    for n in ('jr_of_keys_pairs', 'jr_of_bagFree', 'theorem4', 'theorem4_exact_stop', 'theorem4_example_B1',
              'theorem4_pair_needs_both_keys_unread', 'rich1_int_cmp', 'rich1_str_lt_nonempty', 'rich1_str_lt_iff',
              'not_rich1_str_lt_empty', 'rich1_member_iff', 'rich1_isIn', 'rich1_bool1', 'rich2_any_of_any', 'rich2_any_of_any_on'):
        t.ok('CertHier.' + n in ax, f'{n} is a theorem the kernel audited')
        t.ok(set(ax.get('CertHier.' + n, ['?'])) <= INV.ALLOWED, f'{n}: axioms within the allowed set')
    m = re.search(r'def BagFreeCut \(ix : Index\) \(c : Cfg\) : Prop :=\n(.*?)\n\n', ex, flags=re.S)
    body = m.group(1) if m else ''
    t.ok('PairOK c (ix.occs c) a' in body and 'KeyBagFree' in body, 'BagFreeCut: two-key atoms are pairs (B1), one-key occurrences (B2) / (B3)')
    t.ok('o.oneKey = true) ∧' not in body, 'BagFreeCut no longer asks every occurrence to read one key')
    m = re.search(r'structure PairOK .*?where\n(.*?)\n\n', ex, flags=re.S)
    fields = re.findall(r'^\s+(\w+) :', m.group(1), flags=re.M) if m else []
    t.ok(fields == ['ne', 'un0', 'un1', 'alone', 'rich'], f'PairOK: different keys, both unread, alone, rich ({fields})')
    for name in ('theorem4', 'theorem4_exact_stop'):
        st = statement(ex, name)
        t.ok('(hbf : BagFreeCut ix c)' in st and '(hc : ix.Canon m)' in st, f'{name} is stated for the full bag-free cut')
        t.ok('oneKey' not in st and 'Rich' not in st, f'{name} has no extra hypothesis')
    st = statement(ex, 'rich1_int_cmp')
    t.ok('(hc : a.consts.head? = some (.int c))' in st and 'a.kind = .match ∨ a.kind = .cmp1 ∨ a.kind = .member' in st and 'a.fn' not in st,
         'rich1_int_cmp: any comparison function, an integer constant, kinds match / cmp1 / member')
    st = statement(ex, 'rich1_str_lt_iff')
    t.ok('Rich1 a ↔ s ≠ ""' in st, 'rich1_str_lt_iff: rich exactly when the constant is not the least string')
    st = statement(ex, 'rich2_any_of_any')
    t.ok('(hk : a.kind = .anyOfAny) : Rich2 a' in st, 'rich2_any_of_any: every two-key atom')
    # the catalogue: 26 results of the paper (24 main results, a table, a counterexample), all complete
    groups = {}
    for e in CAT.ENTRIES:
        groups.setdefault(CAT.GROUP[e['id']], []).append(e['scope'].startswith('complete'))
    t.ok(len(groups) == 26, f'the catalogue has 26 results of the paper ({len(groups)})')
    t.ok(set(CAT.NOT_MAIN) <= set(groups) and len(set(groups) - set(CAT.NOT_MAIN)) == 24, 'of which 24 main results')
    t.ok(all(all(v) for v in groups.values()), 'every result of the paper has scope complete')
    t.ok(not any('PARTIAL' in e['scope'] for e in CAT.ENTRIES), 'no PARTIAL entry')
    t.ok(not any('(B1) Pair' in x and 'two-key atoms (any_of_any) on unread keys' in x for x in CAT.NOT_MECHANISED),
         '(B1) Pair is no longer listed as not mechanised')
    return {'groups': len(groups), 'complete_groups': sum(1 for v in groups.values() if all(v)), 'entries': len(CAT.ENTRIES),
            'main_results': len(set(groups) - set(CAT.NOT_MAIN)),
            'main_complete': sum(1 for g, v in groups.items() if g not in CAT.NOT_MAIN and all(v))}


# ------------------------------------------------------------------ T15 the WIRE v2.1 patch
def t15_wire_v21(t):
    v21 = HERE / 'v21_verifiers'
    stale = MK.stale()
    t.ok(not stale, f'v21_verifiers/ is what src/u5b_make_v21.py generates from the U3 sources (stale: {stale})')
    man = load(v21 / 'v21_manifest.json')['files']
    for name, m in man.items():
        t.ok(sha(PROJECT / m['source']) == m['source_sha256'], f'{name}: the v2.0 source of U3 is the one the patch was made from')
        t.ok(sha(v21 / name) == m['sha256'], f'{name}: the file on disk is the generated one')
    t.ok((man['StandaloneVerifier.java']['lines_added'], man['StandaloneVerifier.java']['lines_removed']) == (5, 1),
         'Java: five lines added (two rules, two comments, the banner), one replaced')
    t.ok((man['verifier.rs']['lines_added'], man['verifier.rs']['lines_removed']) == (7, 1), 'Rust: seven lines added, one replaced')
    jv, rs, py = ((v21 / n).read_text(encoding='utf-8') for n in ('StandaloneVerifier.java', 'verifier.rs', 'u3_ref_v21.py'))
    t.ok('if (p.kind == KP && p.alg == FA && !p.ordered) throw new Bad(' in jv and 'mode != 2 || pg.ordered || g.id == FA;' in jv,
         'Java: the page test and the walk rule')
    t.ok('if kind == KP && p.alg == FA && !p.ordered {' in rs and 'mode != 2 || pg.ordered || g.id == FA;' in rs,
         'Rust: the page test and the walk rule')
    t.ok(py.count("first = mode != 'all' or pg.ordered or pg.alg == 'FA'") == 2 and 'def dec_page21(data):' in py
         and "first = mode != 'all' or pg.ordered\n" not in py, 'Python: the page test and the walk rule in both walks')
    diff = (v21 / 'V21_PATCH.diff').read_text(encoding='utf-8')
    t.ok(len(re.findall(r'^--- ', diff, flags=re.M)) == 3, 'the diff covers the three files')
    t.ok((v21 / 'WIRE_SPEC_v2.1_DELTA.md').exists(), 'the delta to WIRE_SPEC is written down')
    # the Lean side: the flag is no longer a hypothesis
    ax = SHARED.get('axioms') or INV.run_audit()[0]
    for n in ('theorem7_v21', "theorem7'_v21", 'theorem7_v21_page_test', 'v21_no_regression', 'Index.obligations20_eq',
              'theorem7_v20', 'theorem7_v20_needs_ordered_FA', 'FAExploit.walk20', 'FAExploit.pageTest', 'FAExploit.walk21'):
        t.ok('CertHier.' + n in ax, f'{n} is a theorem the kernel audited')
        t.ok(set(ax.get('CertHier.' + n, ['?'])) <= INV.ALLOWED, f'{n}: axioms within the allowed set')
    ob = INV.strip_comments((LEAN / 'CertHier' / 'Obligations.lean').read_text(encoding='utf-8'))
    pr = INV.strip_comments((LEAN / 'CertHier' / 'ObligationsProof.lean').read_text(encoding='utf-8'))
    wv = INV.strip_comments((LEAN / 'CertHier' / 'WireV21.lean').read_text(encoding='utf-8'))
    t.ok(ob.count('let first := μ != .all || ord || a == .FA') == 1 and ob.count('let first := μ != .all || ord\n') == 1,
         'obProc is the walk of v2.1, obProc20 the walk of v2.0')
    t.ok('else if μ != .all || ord || a == .FA then .first' in ob, 'kindOf: first-applicable is ordered by definition')
    t.ok('a = .FA → ord = true' not in pr and 'FAOrd' not in pr,
         'no hypothesis on the ordered flag in ObWF, SkelOb, ObReady or the proofs of Theorem 7')
    for name in ('theorem7_v21', "theorem7'_v21"):
        st = statement(wv, name)
        t.ok('(hr : ix.ObReady)' in st and 'FAOrd' not in st and 'faCheck' not in st,
             f'{name}: hypotheses ObReady only, nothing on the flag')
        t.ok('ix.value ρ = d.toV ∧ ix.root.W ρ μ d = L' in st, f'{name}: the decision and W')
    st = statement(wv, 'theorem7_v20_needs_ordered_FA')
    t.ok('obligations20 false .all .D c = some L' in st and 'pageCheck21 c = false' in st, 'the counterexample is about the walk of v2.0')
    return {'files': {n: {'lines_added': m['lines_added'], 'lines_removed': m['lines_removed']} for n, m in man.items()}}


# ------------------------------------------------------------------ T16 the direct four-way check
def t16_four_way(t):
    pv = RES / 'u5b_pair_vectors.json'
    before = sha(pv) if pv.exists() else None
    t0 = time.time()
    r = run(PY + [HERE / 'src' / 'u5b_four_way_check.py'], timeout=3600)
    secs = round(time.time() - t0, 1)
    (WORK / 'u5b_four_way_stdout.txt').write_text(r.stdout + r.stderr, encoding='utf-8')
    t.ok(r.returncode == 0 and 'U5B_FOUR_WAY PASS' in r.stdout, 'u5b_four_way_check.py passes')
    j = load(RES / 'u5b_four_way.json')
    t.ok(j['verdict'] == 'PASS', 'stored verdict PASS')
    for k, v in j['checks'].items():
        t.ok(v is True, k)
    c = j['counts']
    t.ok(c['implementations_v21'] == ['lean_v21', 'python_v21', 'java_v21', 'rust_v21'], 'four implementations under v2.1')
    t.ok({'lean_v20', 'python_v20', 'java_v20', 'rust_v20'} <= set(c['implementations_v20']), 'the v2.0 verifiers were run')
    t.ok(j['disagreements_v21_count'] == 0 and j['disagreements_v20_count'] == 0, 'zero disagreements, line by line')
    t.ok(c['certificates'] >= 2000 and c['honest_certificates'] >= 700 and c['mutants_rejected'] >= 1200,
         f"at least 2000 certificates, 700 honest, 1200 rejected mutants ({c['certificates']}, {c['honest_certificates']}, {c['mutants_rejected']})")
    g = j['groups']
    t.ok(g['golden']['honest']['certificates'] == 18 and sum(f['certificates'] for k, f in g['golden'].items() if k != 'honest') == 125,
         'golden: 18 certificates and 125 forgeries')
    fams = {'decision', 'ob_add', 'ob_strip', 'ob_drop', 'ob_alter', 'decision_only', 'other_mode', 'drop_page', 'tamper_page',
            'dup_page', 'foreign_page', 'support_drop', 'bag_forged'}
    t.ok(fams <= set(g['fixed']) and fams <= set(g['sets']), 'the thirteen mutation families occur in both groups')
    t.ok(all(f['accepted'] == f['certificates'] for grp in g.values() for k, f in grp.items() if k == 'honest'),
         'every honest certificate is accepted')
    # the exploit
    fa = j['fa_exploit']
    al = fa['stores']['ordered flag removed']['modes']['all']
    t.ok(al['walk_v20_returns'] == ['ob-R1', 'ob-R3'] and al['walk_v21_returns'] == ['ob-R1']
         and al['W_as_v20_reads_the_page'] == ['ob-R1', 'ob-R3', 'ob-R5'], 'exploit: the three lists')
    rows = fa['certificates']
    key = [x for x in rows if not x['flagged'] and x['mode'] == 'all' and x['claim'] == 'the list of the v2.0 walk']
    t.ok(len(key) == 2 and all(x[n].startswith('0 D ') for x in key for n in c['implementations_v20']),
         'exploit: every v2.0 verifier accepts the wrong list, with and without rule L')
    t.ok(all(x[n] == '3' for x in rows if not x['flagged'] for n in c['implementations_v21']),
         'exploit: every v2.1 verifier rejects the unflagged page with R_PAGE_PARSE')
    good = [x for x in rows if not x['flagged'] and x['mode'] == 'all' and x['claim'] == 'the list of the v2.1 walk']
    t.ok(len(good) == 2 and all(x[n] == '15' for x in good for n in c['implementations_v20']),
         'exploit: v2.0 rejects the list of the policy itself (R_OB_DIFF)')
    t.ok(all(len({x[n] for n in c['implementations_v20'] + c['implementations_v21']}) == 1 for x in rows if x['flagged']),
         'with the flag every verifier of both versions prints the same line')
    t.ok(j['lines_changed_by_v21']['all_on_the_unflagged_first_applicable_store'] is True, 'no regression outside the unflagged store')
    # pair vectors
    ps = j['pair']['stats']
    t.ok(ps['bag-free cuts with an unread two-key atom'] > 0
         and ps['bag-free cuts with an unread two-key atom'] == ps['bag-free cuts with an unread two-key atom and E = V'],
         '(B1): every bag-free cut with an unread two-key atom has E(C) = V(C)')
    t.ok(ps['bag-free cuts, E != V'] == 0, 'no bag-free cut with E(C) != V(C)')
    t.ok(ps['key-read-once cuts that are not bag-free'] == ps['key-read-once, not bag-free: a two-key atom has one key read'] > 0
         and ps['key-read-once, not bag-free, E != V'] > 0, 'key-read-once without bag-free: only with a half-read pair, and inexact cuts occur')
    t.ok(j['pair']['lean']['mismatches'] == 0 and j['pair']['lean']['checks'] > 3000, 'Lean = Python on the pair vectors')
    prov = j['provenance']
    t.ok(prov['lean'].startswith('4.36.0') and prov['javac_release'] == 21 and prov['rustc'].startswith('rustc '), 'toolchains recorded')
    t.ok(prov['java_v20_source_sha256'] == sha(PROJECT / '03_u3_systems' / 'src' / 'java' / 'StandaloneVerifier.java')
         and prov['rust_v20_source_sha256'] == sha(PROJECT / '03_u3_systems' / 'src' / 'rust' / 'verifier.rs'),
         'the v2.0 binaries were built from the U3 sources as they are on disk')
    if before is not None:
        t.ok(sha(pv) == before, 'the pair vectors are regenerated byte for byte')
    return {'seconds': secs, 'certificates': c['certificates'], 'disagreements_v21': j['disagreements_v21_count'],
            'disagreements_v20': j['disagreements_v20_count'], 'implementations_v20': c['implementations_v20'],
            'pair_vectors_sha256': sha(pv), 'pair_stats': ps}


# ------------------------------------------------------------------ T17 U5c: the Lean executable on the U5c vectors
def t17_u5c(t):
    out = WORK / 'u5c_check_out.json'
    t0 = time.time()
    r = run([EXE, 'u5c', U5C_VEC, out], timeout=1800)
    secs = round(time.time() - t0, 2)
    (WORK / 'u5c_check_stdout.txt').write_text(r.stdout, encoding='utf-8')
    t.ok(r.returncode == 0 and 'U5C_CHECK PASS' in r.stdout, 'u5_golden_check u5c passes')
    j = load(out)
    t.ok(j['vectors_sha256'] == sha(U5C_VEC), 'the executable read the U5c vectors as they are on disk')
    t.ok(j['lean'].startswith('4.36.0'), 'compiled by Lean 4.36.0')
    by = {x['name']: x for x in j['sections']}
    for nm in U5C_SECTIONS:
        t.ok(nm in by and by[nm]['checks'] > 0, f'section {nm} was run')
        t.ok(nm in by and by[nm]['mismatches'] == 0, f'section {nm}: 0 mismatches')
    t.ok(j['total_mismatches'] == 0 and j['total_checks'] == sum(x['checks'] for x in j['sections']), 'zero mismatches in total')
    vec = load(U5C_VEC)
    n_dp = sum(len(x['cases']) for x in vec['dp'])
    n_inc = sum(len(x['inclusion']) for x in vec['merkle'])
    n_con = sum(len(x['consistency']) for x in vec['merkle'])
    n_mut = sum(len(x['mutants']) for x in vec['merkle'])
    t.ok(by['theorem3a_cnf']['checks'] >= 7 * len(vec['cnf']), 'every formula: both forms, E(C), V(C), the theorem')
    t.ok(by['theorem3b_vc']['checks'] >= 4 * len(vec['vc']), 'every graph: optimum = m + 1 + tau')
    t.ok(by['theorem3bstar_qsat']['checks'] >= 2 * len(vec['qsat']), 'every formula of Theorem 3(b*)')
    t.ok(by['theorem3c_dp']['checks'] >= 3 * n_dp, 'every case of the tree programme and of lb_idx')
    t.ok(by['merkle_rfc9162']['checks'] >= 2 * n_inc + 3 * n_con + n_mut, 'every PATH, PROOF and verdict, honest and mutated')
    t.ok(len(vec['padding']['rows']) >= 512, 'the padding rule on 512 page counts at least')
    empty = [x for x in vec['cnf'] if any(len(cl) == 0 for cl in x['clauses'])]
    t.ok(len(empty) == 3 and all(not x['sat'] and x['condition']['E'] == ['D'] and x['tree']['E'] != ['D'] for x in empty),
         'the three formulas with an empty clause: the condition form says Deny, the tree form does not')
    true_q = sum(1 for x in vec['qsat'] if x['truth'])
    t.ok(0 < true_q < len(vec['qsat']), 'true and false exists-forall formulas both occur')
    SHARED['u5c_out'] = j
    return {'seconds': secs, 'total_checks': j['total_checks'], 'total_mismatches': j['total_mismatches'],
            'sections': {x['name']: {'checks': x['checks'], 'mismatches': x['mismatches']} for x in j['sections']},
            'vectors_sha256': j['vectors_sha256'],
            'vectors': {'cnf': len(vec['cnf']), 'cnf_empty_clause': len(empty), 'vc': len(vec['vc']), 'qsat': len(vec['qsat']),
                        'qsat_true': true_q, 'dp_stores': len(vec['dp']), 'dp_cases': n_dp, 'merkle_trees': len(vec['merkle']),
                        'merkle_inclusion': n_inc, 'merkle_consistency': n_con, 'merkle_mutants': n_mut,
                        'merkle_mutants_rejected': sum(1 for x in vec['merkle'] for m in x['mutants'] if not m['verifies']),
                        'padding_rows': len(vec['padding']['rows']), 'trie_streams': len(vec['trie']),
                        'trie_epochs': sum(len(s['roots']) for x in vec['trie'] for s in x['schedules'].values())}}


# ------------------------------------------------------------------ T18 U5c: vectors and probes are reproducible
def t18_u5c_repro(t):
    out = WORK / 'u5c_vectors_regenerated.json'
    r = run(PY + [HERE / 'src' / 'u5c_make_vectors.py', out], timeout=1800)
    t.ok(r.returncode == 0, 'the U5c vector generator runs')
    t.ok(out.exists() and out.read_bytes() == U5C_VEC.read_bytes(), 'regenerated U5c vectors equal the stored file byte for byte')
    out2 = WORK / 'u5c_probe_regenerated.json'
    r2 = run(PY + [HERE / 'src' / 'u5c_probe_findings.py', out2], timeout=1800)
    t.ok(r2.returncode == 0, 'the U5c probe script runs')
    stored = load(U5C_PROBE)
    t.ok(out2.exists() and load(out2) == stored, 'the U5c probes reproduce the stored findings')
    a = stored['A_tree_form_needs_nonempty_clauses']
    empty = [x for x in a if any(len(cl) == 0 for cl in x['clauses'])]
    ctl = [x for x in a if not any(len(cl) == 0 for cl in x['clauses'])]
    t.ok(len(empty) == 3 and all(not x['satisfiable'] and x['condition']['reduction_correct'] and not x['tree']['reduction_correct']
                                 for x in empty), 'A: with an empty clause the tree gadget of U1 fails, the condition gadget does not')
    t.ok(empty[0]['tree']['E'] == ['NA'], 'A: the formula with one empty clause gives E(C) = {NA}')
    t.ok(len(ctl) == 1 and ctl[0]['tree']['reduction_correct'] and ctl[0]['condition']['reduction_correct'], 'A: the control')
    b = stored['B_split_view_without_binding']
    t.ok(b['epoch_A'] == b['epoch_B'] and b['root_A'] != b['root_B'] and b['leaf_index_A'] != b['leaf_index_B'],
         'B: two manifests of one epoch, with different roots, at two leaves')
    need = {'python_v20, no pin', 'python_v21, no pin', 'python_v20, pinned at the older checkpoint',
            'python_v21, pinned at the older checkpoint', 'java_v20, no pin', 'rust_v20, no pin', 'java_v21, no pin', 'rust_v21, no pin'}
    t.ok(need <= set(b['verdicts']), 'B: Python, Java and Rust of both versions were run')
    t.ok(b['both_accepted_everywhere'] and all(v == [0, 0] for v in b['verdicts'].values()),
         'B: every verifier accepts both bundles (split view)')
    t.ok(b['binding_rule_accepts_exactly_one'], 'B: with the binding rule exactly one bundle is accepted')
    ax = SHARED.get('axioms') or INV.run_audit()[0]
    for n in ('theorem3a_tree_needs_nonempty_clauses', 'split_view_without_binding', 'no_split_view'):
        t.ok('CertHier.' + n in ax, f'{n} is a Lean theorem')
    for p in (out, out2):
        if p.exists():
            p.unlink()
    return {'A': [{'case': x['case'], 'satisfiable': x['satisfiable'], 'condition_E': x['condition']['E'], 'tree_E': x['tree']['E']}
                  for x in a],
            'B': {'verdicts': b['verdicts'], 'epoch': b['epoch'], 'leaf_indices': [b['leaf_index_A'], b['leaf_index_B']],
                  'log_size': b['log_size'], 'witnesses': b['witnesses'], 'threshold': b['threshold'],
                  'binding_accepts': b['binding_rule_accepts']}}


# ------------------------------------------------------------------ T19 U5c: statements, calls, catalogue
def t19_u5c_statements(t):
    ax = SHARED.get('axioms') or INV.run_audit()[0]
    cx = INV.strip_comments((LEAN / 'CertHier' / 'Complexity.lean').read_text(encoding='utf-8'))
    pd = INV.strip_comments((LEAN / 'CertHier' / 'Padding.lean').read_text(encoding='utf-8'))
    ec = INV.strip_comments((LEAN / 'CertHier' / 'EpochCrypto.lean').read_text(encoding='utf-8'))
    main = INV.strip_comments((LEAN / 'Main.lean').read_text(encoding='utf-8'))
    u5c_keys = CAT.KEY[CAT.KEY.index('lemma4_small_worlds'):]
    for n in u5c_keys:
        t.ok('CertHier.' + n in ax, f'{n} is a theorem the kernel audited')
        t.ok(set(ax.get('CertHier.' + n, ['?'])) <= INV.ALLOWED, f'{n}: axioms within the allowed set')
    shapes = [
        (cx, 'lemma4_small_worlds', ['2 * occCount (ix.occs c) k + 2', '(hc : ix.Canon m)', 'SetEq (ix.V (c.withReq (smallWorld']),
        (cx, 'theorem3a', ['Cfg.allOpen noKnowledge', '↔ ∀ α : Nat → Bool, φ.holds α = false']),
        (cx, 'theorem3a_tree', ['(hne : ∀ cl ∈ φ, cl ≠ [])', '↔ ∀ α : Nat → Bool, φ.holds α = false']),
        (cx, 'theorem3b', ['L.length ≤ G.edges.length + 1 + K', '(∃ S : List Nat, IsCover G S ∧ S.length ≤ K']),
        (cx, 'apx_transfer', ['(hτ : m ≤ 3 * τ)', 'q * D ≤ (D + 7 * E) * τ + E']),
        (cx, 'theorem3bStar', ['L.length ≤ Φ.n + 2) ↔ Φ.Holds', '(hWF : Φ.WF)']),
        (cx, 'theorem3c', ['(hnd : (Page.pids ix.root).Nodup)', 'optPages ix K d = some k ↔']),
        (cx, 'proposition9', ['lbIdx ix r d = some k ∧ k ≤ (Page.pids ix.root).countP o', 'FixesDecision ix r (xi ++ Q) d']),
        (pd, 'theorem2_support', ['A.length = K + 1', '(∀ a ∈ A, ∃ s ≤ b ^ K, padCount b s = a)']),
        (pd, 'theorem2_bytes', ['(∀ p ∈ pages, p.length ≤ Bmax)', 'A.length = K + 1']),
        (pd, 'cor4_overhead', ['padCount b s ≤ b * (s - 1) + 1 ∧ b * (s - 1) + 1 < b * s']),
        (pd, 'cor3_invariant', ['(h : ∀ x, tComp x ≤ Δ)', 'pacedEmit Δ tReq (tComp x) = pacedEmit Δ tReq (tComp y)']),
        (ec, 'incHash_correct', ['(hΔ : ∀ q, q ∉ Δ → st q = st\' q)', '= trieHash leafH nodeH k st\' d p']),
        (ec, 'dirty_bound', ['L.length = Δ.length * D + 1']),
        (ec, 'incl_sound', ['(hcf : CollisionFree H)', 'hs[m]? = some lh']),
        (ec, 'consistency_sound', ['old = new.take old.length']),
        (ec, 'no_split_view', ['W.trusted.length + f < 2 * t', 'M1 = M2']),
        (ec, 'split_view_without_binding', ['W.corrupt = [] ∧ M1 ≠ M2 ∧ M1.headD 0 = M2.headD 0']),
        (ec, 'end_to_end_certified_obligations', ['(hunf : Unforgeable verify O.signed)', '(O.index e).root.W r μ d = L']),
    ]
    for code, name, parts in shapes:
        st = statement(code, name)
        for part in parts:
            t.ok(part in st, f'{name}: the statement contains `{part}`')
    for fn in ('cnfIndex φ', 'cnfTreeIndex φ', 'vcIndex G', 'qIndex Φ', 'optPages ix', 'padCount 2', 'frameLen 2', 'mth shaH',
               'inclPath shaH', 'consProof shaH', 'rootFrom shaH', 'consRec shaH', 'maintainStep', 'trieHash', 'dirtyNodes',
               'pacedEmit', 'worldOf', 'Φ.req tm', 'Φ.psi'):
        t.ok(fn in main, f'the executable calls `{fn}`')
    groups = {}
    for e in CAT.ENTRIES:
        groups.setdefault(CAT.GROUP[e['id']], []).append(e['scope'].startswith('complete'))
    main_groups = [g for g in groups if g not in CAT.NOT_MAIN]
    t.ok(len(main_groups) == 24 and all(all(groups[g]) for g in main_groups), '24/24 main results complete')
    for g in ('Theorem 3', 'Lemma 4', 'Proposition 9', 'Theorem 2', 'Corollary 3 (paced queries)', 'Corollary 4 (padding overhead)',
              'Proposition on epochs', 'End-to-end cryptographic binding'):
        t.ok(g in groups and all(groups[g]), f'{g}: complete')
    t.ok(not any('Theorem 3 (complexity classes), Lemma 4' in x for x in CAT.NOT_MECHANISED),
         'Theorem 3, Lemma 4 and Proposition 9 are no longer listed as paper proofs only')
    mods = {m: sum(1 for x in (SHARED.get('theorems') or INV.theorems()) if x['module'] == 'CertHier.' + m)
            for m in ('Complexity', 'Padding', 'EpochCrypto')}
    return {'u5c_theorems': mods, 'main_results': len(main_groups), 'groups': len(groups)}


TESTS = [('T01', 'seal and read-only trees', t01_seal), ('T02', 'hygiene and text discipline', t02_hygiene),
         ('T03', 'lake build', t03_build), ('T04', 'kernel axiom audit', t04_axioms),
         ('T05', 'golden vectors (parity)', t05_golden), ('T06', 'stand-alone executable', t06_standalone),
         ('T07', 'aux vectors reproducible', t07_aux), ('T08', 'two hidden preconditions', t08_probes),
         ('T09', 'catalogue', t09_catalog), ('T10', 'statements and calls', t10_statements),
         ('T14', '(B1) Pair, catalogue complete', t14_pair), ('T15', 'WIRE v2.1 patch', t15_wire_v21),
         ('T16', 'four-way check (direct)', t16_four_way), ('T17', 'U5c vectors (Lean exe)', t17_u5c),
         ('T18', 'U5c vectors and probes reproducible', t18_u5c_repro), ('T19', 'U5c statements, catalogue 24/24', t19_u5c_statements),
         ('T11', 'result files', t11_results), ('T12', 'deliverables', t12_deliverables), ('T13', 'brief facts', t13_brief)]


def write_parity(report):
    info = {x['code']: x['info'] for x in report['tests']}
    thms = SHARED['theorems']
    ax = SHARED['axioms']
    doc = {'what': 'U5: Lean 4 mechanisation and four-language parity (with U5b and U5c)', 'when': report['when'],
           'toolchain': {'lean': info['T05']['lean'], 'lake': info['T03']['lake'], 'packages': [],
                         'imports': 'Init only (no Mathlib, no Std, no Lean meta library)'},
           'build': info['T03'], 'sources': info['T02'],
           'audit': info['T04'],
           'theorems': [{'name': x['short'], 'module': x['module'], 'file': x['file'], 'line': x['line'],
                         'axioms': ax.get(x['name'])} for x in thms],
           'catalog': [{**{k: e[k] for k in ('id', 'module', 'paper', 'statement', 'scope')}, 'group': CAT.GROUP[e['id']],
                        'theorems': [r for r in SHARED['catalog_rows'] if r['id'] == e['id']]} for e in CAT.ENTRIES],
           'not_mechanised': CAT.NOT_MECHANISED,
           'parity': info['T05'], 'standalone': info['T06'], 'aux_vectors': info['T07'], 'probes': info['T08'],
           'languages': {'python': 'u1_algebra.py (reference, produced the golden file); u3_ref_v21.py in the four-way check',
                         'java': 'StandaloneVerifier.java (U3 on the golden file; v2.1 run directly in the four-way check)',
                         'rust': 'verifier.rs (U3 on the golden file; v2.1 run directly in the four-way check)',
                         'lean': 'u5_golden_check (this run, against the golden file; `fourway` mode in the four-way check)'},
           'u5b': {'pair': info['T14'], 'wire_v21': info['T15'], 'four_way': info['T16'],
                   'four_way_result_file': 'results/u5b_four_way.json'},
           'u5c': {'check': info['T17'], 'repro': info['T18'], 'statements': info['T19'],
                   'vectors_file': 'results/u5c_vectors.json', 'probe_file': 'results/u5c_probe_findings.json'},
           'seal': info['T01']}
    (RES / 'u5_lean_theorems_and_parity.json').write_text(json.dumps(doc, ensure_ascii=False, indent=1), encoding='utf-8',
                                                          newline='\n')


def main():
    sel = [a for a in ARGS if re.match(r'^T\d', a)]
    sel = set(','.join(sel).split(',')) if sel else None
    report = {'when': time.strftime('%Y-%m-%d %H:%M:%S'), 'clean_build': CLEAN, 'tests': []}
    allok, total = True, 0
    t_all = time.time()
    for code, name, fn in TESTS:
        if sel and code not in sel:
            continue
        if code == 'T11' and sel is None and allok:
            write_parity(report)             # the result file of THIS run, before the tests that read it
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
        report['tests'].append({'code': code, 'name': name, 'pass': ok, 'checks': t.n, 'seconds': round(time.time() - t0, 1),
                                'failures': t.fail[:20], 'info': info})
        print(f'{code} {name:30s} {"PASS" if ok else "FAIL"} {t.n:6d} checks {time.time() - t0:6.1f} s'
              + ('' if ok else '  <- ' + '; '.join(t.fail[:3])), flush=True)
    report['checks'] = total
    report['all_pass'] = allok
    report['seconds'] = round(time.time() - t_all, 1)
    report['full_run'] = sel is None
    if sel is None:
        (RES / 'u5_test_report.json').write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding='utf-8', newline='\n')
        if CLEAN:                            # the record of the last build from scratch (build_report.py quotes it)
            (RES / 'u5_test_report_clean.json').write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding='utf-8',
                                                           newline='\n')
    n_pass = sum(1 for x in report['tests'] if x['pass'])
    print(f"{n_pass}/{len(report['tests'])} tests PASS, {total} checks, {report['seconds']} s")
    seal = [x for x in report['tests'] if x['code'] == 'T01']
    if seal:
        print('SEAL_CHECK PASS' if seal[0]['pass'] else 'SEAL_CHECK FAIL')
    print('U5_ALL_PASS' if allok else 'U5_FAIL')
    return 0 if allok else 1


if __name__ == '__main__':
    sys.exit(main())
