import sys; sys.dont_write_bytecode = True
r"""U3 read-only guard: (path, size, mtime_ns) of every file of the earlier stages.

  python -I -B -X utf8 src/u3_guard.py snapshot     write work/readonly_baseline.tsv (once, at the start of U3)
  python -I -B -X utf8 src/u3_guard.py compare      list files added / removed / changed since then

The four trees  00_u0_strategic_architecture, 01_u1_theory_compiler, 02_u2_data, 01_external_data
are read-only for U3.  The sealed conference tree is checked by the U0 probe p0_seal_snapshot.py.
"""
import os
from pathlib import Path

U3 = Path(__file__).resolve().parent.parent
PROJECT = U3.parent
TREES = ('00_u0_strategic_architecture', '01_u1_theory_compiler', '02_u2_data', '01_external_data')
BASE = U3 / 'work' / 'readonly_baseline.tsv'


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


def load():
    out = {}
    for line in BASE.read_text(encoding='utf-8').splitlines():
        if line and not line.startswith('#'):
            rel, size, mt = line.split('\t')
            out[rel] = (int(size), int(mt))
    return out


def compare():
    """(added, removed, changed) relative to the baseline written at the start of U3."""
    base, now = load(), scan()
    added = sorted(set(now) - set(base))
    removed = sorted(set(base) - set(now))
    changed = sorted(k for k in set(now) & set(base) if now[k] != base[k])
    return added, removed, changed, len(now)


def main():
    if sys.argv[1] == 'snapshot':
        if BASE.exists():
            raise SystemExit('baseline exists; it is written once')
        rows = scan()
        BASE.parent.mkdir(parents=True, exist_ok=True)
        with open(BASE, 'w', encoding='utf-8', newline='\n') as f:
            f.write('# read-only trees at the start of U3: path, size, mtime_ns\n')
            for rel in sorted(rows):
                f.write('%s\t%d\t%d\n' % (rel, *rows[rel]))
        print('files', len(rows))
    else:
        a, r, c, n = compare()
        print('files now=%d added=%d removed=%d changed=%d' % (n, len(a), len(r), len(c)))
        for tag, lst in (('ADDED', a), ('REMOVED', r), ('CHANGED', c)):
            for k in lst[:30]:
                print(' ', tag, k)
        print('READONLY_CHECK', 'PASS' if not (a or r or c) else 'FAIL')


if __name__ == '__main__':
    main()
