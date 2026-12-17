import sys; sys.dont_write_bytecode = True
r"""U7: an independent rebuild of the Lean 4 development of U5 (read-only) from a byte-exact copy.

  python -I -B -X utf8 src/u7_lean_rebuild.py        copy, `lake build`, run the axiom audit, scan the sources

1. Copies lakefile.toml, lean-toolchain, lake-manifest.json, the library roots, CertHier/*.lean, U5Check/*.lean and
   Main.lean of 05_u5_lean_core/lean into work/lean_copy (SHA-256 checked); nothing of 05_u5_lean_core is written
   (its .lake folder is not copied: the build starts from nothing).
2. Runs `lake build` there with TEMP = TMP = D:\DevTools\tmp, and counts warnings and errors.
3. Runs `lake env lean CertHier/AxiomAudit.lean` (one `#print axioms` per theorem) and tallies the axiom sets.
4. Scans the 18 theorem modules, comments removed, for sorry / admit / axiom / native_decide / unsafe / partial,
   and counts the theorem declarations and the lines.
Output: results/u7_lean_rebuild.json; the executable work/lean_copy/.lake/build/bin/u5_golden_check(.exe).
"""
import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
U7 = HERE.parent
PROJECT = U7.parent
SRC = PROJECT / '05_u5_lean_core' / 'lean'
DST = U7 / 'work' / 'lean_copy'
OUT = U7 / 'results' / 'u7_lean_rebuild.json'
LAKE = Path.home() / '.elan' / 'bin' / ('lake.exe' if os.name == 'nt' else 'lake')
EXE = DST / '.lake' / 'build' / 'bin' / ('u5_golden_check.exe' if os.name == 'nt' else 'u5_golden_check')
MODULES = ('Basic', 'Algebra', 'Model', 'Index', 'Soundness', 'Header', 'Refine', 'Collapse', 'Closure', 'Tiers',
           'Obligations', 'ObligationsProof', 'WireV21', 'Exactness', 'Layout', 'Padding', 'Complexity', 'EpochCrypto')
STANDARD = {'propext', 'Quot.sound', 'Classical.choice'}
assert U7.name == '07_u7_review_seal'


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def env():
    e = dict(os.environ)
    e['TEMP'] = e['TMP'] = r'D:\DevTools\tmp'
    return e


def copy_tree():
    if DST.exists():
        shutil.rmtree(DST)
    files = [SRC / n for n in ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json', 'CertHier.lean', 'U5Check.lean', 'Main.lean')]
    files += sorted((SRC / 'CertHier').glob('*.lean')) + sorted((SRC / 'U5Check').glob('*.lean'))
    copied = {}
    for f in files:
        rel = f.relative_to(SRC).as_posix()
        d = DST / rel
        d.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(f, d)
        assert sha(d) == sha(f), rel
        copied[rel] = sha(f)
    return copied


def strip_comments(t):
    t = re.sub(r'/-.*?-/', ' ', t, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', t)


THM_RX = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|nonrec\s+)*theorem\s+([^\s:({\[]+)')
THM_RX_U5 = re.compile(r'^\s*(?:private\s+|protected\s+)?theorem\s+([^\s:({\[]+)')     # the regex of u5_lean_inventory.py
DEF_RX = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+|partial\s+)*'
                    r'(?:def|structure|inductive|abbrev|instance|class)\b', re.M)
DEF_RX_U5 = re.compile(r'^\s*(?:def|structure|inductive|abbrev|instance|class)\b', re.M)


def inventory(rx):
    """Full names of the theorem declarations matched by rx, with the namespace tracking of U5."""
    out = []
    for m in MODULES:
        code = strip_comments((DST / 'CertHier' / (m + '.lean')).read_text(encoding='utf-8'))
        ns = []
        for no, line in enumerate(code.split('\n'), 1):
            g = re.match(r'^\s*namespace\s+(\S+)', line)
            if g:
                ns.append(g.group(1))
                continue
            g = re.match(r'^\s*end\s+(\S+)\s*$', line)
            if g and ns and ns[-1] == g.group(1):
                ns.pop()
                continue
            g = rx.match(line)
            if g:
                out.append({'name': '.'.join(ns + [g.group(1)]), 'module': 'CertHier.' + m, 'line': no})
    return out


def scan():
    rows, bad = [], collections.Counter()
    for m in MODULES:
        t = (DST / 'CertHier' / (m + '.lean')).read_text(encoding='utf-8')
        code = strip_comments(t)
        thms = sum(1 for line in code.split('\n') if THM_RX.match(line))
        thms_u5 = sum(1 for line in code.split('\n') if THM_RX_U5.match(line))
        for w in ('sorry', 'admit', 'native_decide', 'unsafe', 'partial'):
            bad[w] += len(re.findall(r'\b%s\b' % w, code))
        bad['axiom'] += len(re.findall(r'(?m)^\s*axiom\s', code))
        rows.append({'module': 'CertHier.' + m, 'lines': t.count('\n'), 'theorems': thms, 'theorems_u5_regex': thms_u5,
                     'definitions': len(DEF_RX.findall(code)), 'definitions_u5_regex': len(DEF_RX_U5.findall(code))})
    return rows, dict(bad)


def parse_audit(text):
    sets, names, outside = collections.Counter(), [], []
    for line in text.splitlines():
        g = re.match(r"^'(.+)' depends on axioms: \[(.*)\]\s*$", line) or re.match(r"^'(.+)' does not depend on any axioms\s*$", line)
        if not g:
            continue
        names.append(g.group(1))
        ax = tuple(sorted(x.strip() for x in (g.group(2) if g.lastindex == 2 else '').split(',') if x.strip()))
        sets['{' + ', '.join(ax) + '}'] += 1
        if set(ax) - STANDARD:
            outside.append([g.group(1), list(ax)])
    return names, sets, outside


def main():
    t0 = time.time()
    copied = copy_tree()
    t1 = time.time()
    r = subprocess.run([str(LAKE), 'build'], cwd=DST, capture_output=True, env=env())
    build_out = (r.stdout + r.stderr).decode('utf-8', 'replace')
    t2 = time.time()
    warn = len(re.findall(r'(?m)^\S*warning', build_out))
    err = len(re.findall(r'(?m)^\S*error', build_out))
    a = subprocess.run([str(LAKE), 'env', 'lean', 'CertHier/AxiomAudit.lean'], cwd=DST, capture_output=True, env=env())
    audit = (a.stdout + a.stderr).decode('utf-8', 'replace')
    names, sets, outside = parse_audit(audit)
    # the complete audit: every theorem declaration, attributes included (U5's inventory skips `@[simp] theorem`)
    inv = inventory(THM_RX)
    inv_u5 = inventory(THM_RX_U5)
    missing = [x for x in inv if x['name'] not in set(names)]
    full = DST / 'CertHier' / 'AxiomAuditComplete.lean'
    full.write_text('import CertHier\n\n' + ''.join('#print axioms %s\n' % x['name'] for x in inv), encoding='utf-8')
    a2 = subprocess.run([str(LAKE), 'env', 'lean', 'CertHier/AxiomAuditComplete.lean'], cwd=DST, capture_output=True, env=env())
    audit2 = (a2.stdout + a2.stderr).decode('utf-8', 'replace')
    names2, sets2, outside2 = parse_audit(audit2)
    t3 = time.time()
    rows, bad = scan()
    doc = {
        'tool': 'src/u7_lean_rebuild.py', 'source': '05_u5_lean_core/lean (read-only), copied to work/lean_copy',
        'files_copied': len(copied), 'copied_sha256': copied,
        'lake_build_exit': r.returncode, 'lake_build_seconds': round(t2 - t1, 1),
        'build_warnings': warn, 'build_errors': err, 'build_log_tail': build_out[-1500:],
        'axiom_audit_exit': a.returncode, 'axiom_audit_seconds': round(t3 - t2, 1),
        'axiom_audit_u5_file_theorems': len(names), 'axiom_audit_u5_file_distinct_names': len(set(names)),
        'axiom_sets_u5_file': dict(sets.most_common()), 'theorems_outside_standard_axioms_u5_file': outside,
        'inventory_theorems_complete': len(inv), 'inventory_theorems_u5_regex': len(inv_u5),
        'theorems_missing_from_u5_audit': missing,
        'complete_audit_exit': a2.returncode, 'complete_audit_theorems': len(names2),
        'complete_audit_distinct_names': len(set(names2)), 'axiom_sets_complete': dict(sets2.most_common()),
        'theorems_outside_standard_axioms_complete': outside2,
        'sorry_ax_mentions': audit.count('sorryAx') + audit2.count('sorryAx'),
        'modules': rows, 'theorem_declarations': sum(x['theorems'] for x in rows),
        'theorem_declarations_u5_regex': sum(x['theorems_u5_regex'] for x in rows),
        'definition_declarations': sum(x['definitions'] for x in rows),
        'definition_declarations_u5_regex': sum(x['definitions_u5_regex'] for x in rows),
        'module_lines': sum(x['lines'] for x in rows), 'forbidden_tokens': bad,
        'executable': EXE.relative_to(U7).as_posix() if EXE.exists() else None,
        'executable_sha256': sha(EXE) if EXE.exists() else None,
        'seconds_total': round(time.time() - t0, 1)}
    doc['pass'] = (r.returncode == 0 and a.returncode == 0 and a2.returncode == 0 and warn == 0 and err == 0
                   and len(names) == 872 and len(set(names2)) == len(inv) == doc['theorem_declarations']
                   and not outside and not outside2 and doc['sorry_ax_mentions'] == 0 and not any(bad.values()) and EXE.exists())
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(doc, indent=1, ensure_ascii=False), encoding='utf-8', newline='\n')
    print('lake build exit', r.returncode, 'in', doc['lake_build_seconds'], 's; warnings', warn, 'errors', err)
    print('axiom audit of U5 (AxiomAudit.lean):', len(names), 'theorems;', dict(sets), '; outside:', len(outside))
    print('complete axiom audit:', len(names2), 'theorems;', dict(sets2), '; outside:', len(outside2))
    print('declarations: complete', len(inv), '| U5 regex', len(inv_u5), '| missing from the U5 audit:', [x['name'] for x in missing])
    print('theorem declarations', doc['theorem_declarations'], '(U5 regex', doc['theorem_declarations_u5_regex'], ') | definitions',
          doc['definition_declarations'], '(U5 regex', doc['definition_declarations_u5_regex'], ') | lines', doc['module_lines'],
          '| forbidden tokens', bad)
    print('U7_LEAN_REBUILD', 'PASS' if doc['pass'] else 'FAIL')
    return 0 if doc['pass'] else 1


if __name__ == '__main__':
    sys.exit(main())
