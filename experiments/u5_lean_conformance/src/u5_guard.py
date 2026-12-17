import sys; sys.dont_write_bytecode = True
r"""U5 read-only guard: (path, size, mtime_ns) of every file of the earlier stages, and the
__pycache__ folders of the whole project.

  python -I -B -X utf8 src/u5_guard.py snapshot     write work/readonly_baseline.tsv (once, at the start of U5)
  python -I -B -X utf8 src/u5_guard.py compare      files added / removed / changed since then, new __pycache__

Read-only for U5: 00_u0_strategic_architecture, 01_u1_theory_compiler, 02_u2_data, 03_u3_systems,
04_u4_azure, 01_external_data.  The sealed conference tree is checked by the U0 probe
p0_seal_snapshot.py (SHA-256 of all 6,505 files).
"""
import json
import os
from pathlib import Path

U5 = Path(__file__).resolve().parent.parent
PROJECT = U5.parent
ROOT = PROJECT.parent.parent                      # D:\Tài liệu tham khảo NCKH
TREES = ('00_u0_strategic_architecture', '01_u1_theory_compiler', '02_u2_data', '03_u3_systems', '04_u4_azure',
         '01_external_data')
BASE = U5 / 'work' / 'readonly_baseline.tsv'
PYC = U5 / 'work' / 'pycache_baseline.json'


def scan():
    rows = {}
    for t in TREES:
        for root, dirs, files in os.walk(PROJECT / t):
            dirs.sort()
            for n in sorted(files):
                p = os.path.join(root, n)
                st = os.stat(p)
                rows[os.path.relpath(p, PROJECT).replace('\\', '/')] = (st.st_size, st.st_mtime_ns)
    return rows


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
    return out


def compare():
    """dict: files now, added / removed / changed lists, pycache folders now and new or modified ones."""
    base, now = load(), scan()
    added = sorted(set(now) - set(base))
    removed = sorted(set(base) - set(now))
    changed = sorted(k for k in set(now) & set(base) if now[k] != base[k])
    pb, pn = json.loads(PYC.read_text(encoding='utf-8')), pycache()
    new_pyc = sorted(k for k in pn if k not in pb or pn[k] != pb[k])
    u5_pyc = sorted(k for k in pn if '05_u5_lean_core' in k)
    return {'files_now': len(now), 'files_base': len(base), 'added': added, 'removed': removed, 'changed': changed,
            'pycache_now': len(pn), 'pycache_base': len(pb), 'pycache_new_or_modified': new_pyc, 'pycache_under_u5': u5_pyc}


def main():
    if sys.argv[1] == 'snapshot':
        if BASE.exists():
            raise SystemExit('baseline exists; it is written once')
        rows = scan()
        BASE.parent.mkdir(parents=True, exist_ok=True)
        with open(BASE, 'w', encoding='utf-8', newline='\n') as f:
            f.write('# read-only trees at the start of U5: path, size, mtime_ns\n')
            for rel in sorted(rows):
                f.write('%s\t%d\t%d\n' % (rel, *rows[rel]))
        PYC.write_text(json.dumps(pycache(), indent=0, sort_keys=True), encoding='utf-8')
        print('files', len(rows), '| __pycache__ folders in the project', len(json.loads(PYC.read_text(encoding='utf-8'))))
    else:
        c = compare()
        print('read-only trees: files now=%d base=%d added=%d removed=%d changed=%d' % (
            c['files_now'], c['files_base'], len(c['added']), len(c['removed']), len(c['changed'])))
        print('__pycache__ folders: now=%d base=%d new or modified=%d under 05_u5_lean_core=%d' % (
            c['pycache_now'], c['pycache_base'], len(c['pycache_new_or_modified']), len(c['pycache_under_u5'])))
        for tag in ('added', 'removed', 'changed', 'pycache_new_or_modified'):
            for k in c[tag][:30]:
                print(' ', tag.upper(), k)
        ok = not (c['added'] or c['removed'] or c['changed'] or c['pycache_new_or_modified'] or c['pycache_under_u5'])
        print('READONLY_CHECK', 'PASS' if ok else 'FAIL')


if __name__ == '__main__':
    main()
