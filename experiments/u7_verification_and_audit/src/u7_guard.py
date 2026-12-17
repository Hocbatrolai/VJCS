import sys; sys.dont_write_bytecode = True
r"""U7 read-only guard.

  python -I -B -X utf8 src/u7_guard.py snapshot   write work/readonly_baseline.tsv, work/readonly_sha256.tsv and
                                                  work/pycache_baseline.json (once, at the start of U7) and run the
                                                  U0 seal probe
  python -I -B -X utf8 src/u7_guard.py compare    files added / removed / changed in the read-only trees since the
                                                  snapshot, new __pycache__ folders, and the U0 seal probe

Read-only for U7: 00_u0_strategic_architecture, 01_u1_theory_compiler, 02_u2_data, 03_u3_systems, 04_u4_azure,
05_u5_lean_core, 06_u6_manuscript and 01_external_data.  Every file is recorded with its size and mtime_ns; the
files of 05_u5_lean_core and 06_u6_manuscript (the two trees U7 reads most, without the Lake build folder) are
recorded with their SHA-256 as well.  The sealed conference tree Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027 is checked
by the U0 probe p0_seal_snapshot.py against its SHA-256 manifest of 6,505 files.  The guard writes only below
07_u7_review_seal/work.
"""
import hashlib
import json
import os
import subprocess
from pathlib import Path

U7 = Path(__file__).resolve().parent.parent
PROJECT = U7.parent
ROOT = PROJECT.parent.parent                      # D:\Tai lieu tham khao NCKH
TREES = ('00_u0_strategic_architecture', '01_u1_theory_compiler', '02_u2_data', '03_u3_systems', '04_u4_azure',
         '05_u5_lean_core', '06_u6_manuscript', '01_external_data')
HASHED = ('05_u5_lean_core', '06_u6_manuscript')
WORK = U7 / 'work'
BASE = WORK / 'readonly_baseline.tsv'
BASE_SHA = WORK / 'readonly_sha256.tsv'
PYC = WORK / 'pycache_baseline.json'
PROBE = PROJECT / '00_u0_strategic_architecture' / 'probes' / 'p0_seal_snapshot.py'
SEAL_MANIFEST = PROJECT / '00_u0_strategic_architecture' / 'evidence' / 'seal_baseline_manifest.tsv'
assert U7.name == '07_u7_review_seal'


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def scan():
    rows, hashed = {}, {}
    for t in TREES:
        for root, dirs, files in os.walk(PROJECT / t):
            dirs.sort()
            for n in sorted(files):
                p = os.path.join(root, n)
                st = os.stat(p)
                rel = os.path.relpath(p, PROJECT).replace('\\', '/')
                rows[rel] = (st.st_size, st.st_mtime_ns)
                if t in HASHED and '/.lake/' not in rel:
                    hashed[rel] = sha256(p)
    return rows, hashed


def pycache():
    out = {}
    for root, dirs, _ in os.walk(ROOT):
        for d in dirs:
            if d == '__pycache__':
                p = os.path.join(root, d)
                out[os.path.relpath(p, ROOT).replace('\\', '/')] = os.stat(p).st_mtime_ns
    return out


def load():
    out = {}
    for line in BASE.read_text(encoding='utf-8').splitlines():
        if line and not line.startswith('#'):
            rel, size, mt = line.split('\t')
            out[rel] = (int(size), int(mt))
    sha = {}
    for line in BASE_SHA.read_text(encoding='utf-8').splitlines():
        if line and not line.startswith('#'):
            rel, h = line.split('\t')
            sha[rel] = h
    return out, sha


def seal_probe():
    """Runs the U0 probe in compare mode; returns (passed, summary lines)."""
    r = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', str(PROBE), 'compare', str(SEAL_MANIFEST)],
                       capture_output=True, text=True, encoding='utf-8', errors='replace', cwd=str(U7))
    lines = [x for x in r.stdout.splitlines() if not x.startswith('  existing')]
    ok = r.returncode == 0 and any(x.strip() == 'SEAL_CHECK PASS' for x in lines)
    return ok, lines


def compare():
    (base, base_sha), (now, now_sha) = load(), scan()
    added = sorted(set(now) - set(base))
    removed = sorted(set(base) - set(now))
    changed = sorted(k for k in set(now) & set(base) if now[k] != base[k])
    sha_changed = sorted(k for k in set(now_sha) & set(base_sha) if now_sha[k] != base_sha[k])
    pb, pn = json.loads(PYC.read_text(encoding='utf-8')), pycache()
    new_pyc = sorted(k for k in pn if k not in pb or pn[k] != pb[k])
    u7_pyc = sorted(k for k in pn if '07_u7_review_seal' in k)
    return {'files_now': len(now), 'files_base': len(base), 'added': added, 'removed': removed, 'changed': changed,
            'hashed_now': len(now_sha), 'hashed_base': len(base_sha), 'sha_changed': sha_changed,
            'pycache_now': len(pn), 'pycache_base': len(pb), 'pycache_new_or_modified': new_pyc,
            'pycache_under_u7': u7_pyc}


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'compare'
    WORK.mkdir(parents=True, exist_ok=True)
    if mode == 'snapshot':
        if BASE.exists():
            raise SystemExit('baseline exists; it is written once')
        rows, hashed = scan()
        with open(BASE, 'w', encoding='utf-8', newline='\n') as f:
            f.write('# read-only trees at the start of U7: path, size, mtime_ns\n')
            for rel in sorted(rows):
                f.write('%s\t%d\t%d\n' % (rel, *rows[rel]))
        with open(BASE_SHA, 'w', encoding='utf-8', newline='\n') as f:
            f.write('# SHA-256 of the files of 05_u5_lean_core and 06_u6_manuscript (without .lake) at the start of U7\n')
            for rel in sorted(hashed):
                f.write('%s\t%s\n' % (rel, hashed[rel]))
        PYC.write_text(json.dumps(pycache(), indent=0, sort_keys=True), encoding='utf-8')
        ok, lines = seal_probe()
        (WORK / 'seal_check_start.txt').write_text('\n'.join(lines) + '\n', encoding='utf-8')
        print('read-only files', len(rows), '| hashed', len(hashed),
              '| __pycache__ folders in the project', len(json.loads(PYC.read_text(encoding='utf-8'))))
        for x in lines:
            print(x)
        return 0 if ok else 1
    c = compare()
    ok_probe, lines = seal_probe()
    print('read-only trees: files now=%d base=%d added=%d removed=%d changed=%d' % (
        c['files_now'], c['files_base'], len(c['added']), len(c['removed']), len(c['changed'])))
    print('SHA-256 of 05_u5 + 06_u6: files now=%d base=%d changed=%d' % (
        c['hashed_now'], c['hashed_base'], len(c['sha_changed'])))
    print('__pycache__ folders: now=%d base=%d new or modified=%d under 07_u7_review_seal=%d' % (
        c['pycache_now'], c['pycache_base'], len(c['pycache_new_or_modified']), len(c['pycache_under_u7'])))
    for tag in ('added', 'removed', 'changed', 'sha_changed', 'pycache_new_or_modified', 'pycache_under_u7'):
        for k in c[tag][:30]:
            print(' ', tag.upper(), k)
    for x in lines:
        print(x)
    ro_ok = not (c['added'] or c['removed'] or c['changed'] or c['sha_changed'])
    ok = ok_probe and ro_ok and not (c['pycache_new_or_modified'] or c['pycache_under_u7'])
    print('READONLY_CHECK', 'PASS' if ro_ok else 'FAIL')
    print('U7_SEAL_CHECK', 'PASS' if ok else 'FAIL')
    (WORK / 'seal_check_last.json').write_text(json.dumps({
        'readonly_files_now': c['files_now'], 'readonly_files_base': c['files_base'],
        'added': len(c['added']), 'removed': len(c['removed']), 'changed': len(c['changed']),
        'hashed_files_now': c['hashed_now'], 'hashed_files_base': c['hashed_base'], 'sha_changed': len(c['sha_changed']),
        'pycache_new_or_modified': len(c['pycache_new_or_modified']), 'pycache_under_u7': len(c['pycache_under_u7']),
        'u0_probe_pass': ok_probe, 'u0_probe_lines': lines, 'pass': ok}, indent=1), encoding='utf-8')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
