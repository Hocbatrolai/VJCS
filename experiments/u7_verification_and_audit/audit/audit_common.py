import sys; sys.dont_write_bytecode = True
r"""Shared layer of the five U7 red-team audits (a1 .. a5).

Every audit runs on a target:
  u6   the package delivered by U6 (06_u6_manuscript, read-only): the audit FINDS;
  u7   the package rebuilt by U7 (07_u7_review_seal/manuscript_src): the audit CONFIRMS that every finding is closed.
An audit never imports the facts layer or the builders of U6 / U7: it reads the .tex / .pdf / .docx files, the Lean
sources, the verifier sources and the raw result files itself.

A finding is a dict {key, audit, severity, where, title, detail, evidence, fix}; `key` is stable across targets, so
that the consolidation (audit/consolidate_findings.py) can number the findings of the U6 run F1 .. Fn and show which
of them the U7 run still raises.
"""
import json
import re
from pathlib import Path

AUDIT = Path(__file__).resolve().parent
U7 = AUDIT.parent
PROJECT = U7.parent
U1, U2, U3, U4, U5, U6 = (PROJECT / d for d in ('01_u1_theory_compiler', '02_u2_data', '03_u3_systems', '04_u4_azure',
                                               '05_u5_lean_core', '06_u6_manuscript'))
MS = U7 / 'manuscript_src'
PKG = U7 / 'FINAL_ULTIMATE_VJCS_SUBMISSION_PACKAGE'
RESULTS = AUDIT / 'results'
LEAN = U5 / 'lean' / 'CertHier'
assert U7.name == '07_u7_review_seal'


def target_paths(t):
    base = U6 if t == 'u6' else MS
    out = {
        'base': base,
        'main_tex': base / 'latex_main' / 'main.tex', 'esm_tex': base / 'latex_esm' / 'esm.tex',
        'main_aux': base / 'latex_main' / 'main.aux', 'esm_aux': base / 'latex_esm' / 'esm.aux',
        'main_log': base / 'latex_main' / 'main.log', 'esm_log': base / 'latex_esm' / 'esm.log',
        'main_bbl': base / 'latex_main' / 'main.bbl', 'esm_bbl': base / 'latex_esm' / 'esm.bbl',
        'main_bib': base / 'latex_main' / 'references.bib', 'esm_bib': base / 'latex_esm' / 'references.bib',
        'main_pdf': base / 'VJCS_Paper1_Q1_Manuscript.pdf', 'esm_pdf': base / 'VJCS_Electronic_Supplementary_Material.pdf',
        'docx': base / 'VJCS_Paper1_Q1_Manuscript.docx', 'zip': base / 'VJCS_Overleaf_Submission.zip',
        'letter_md': base / 'VJCS_Cover_Letter.md', 'letter_docx': base / 'VJCS_Cover_Letter.docx',
        'figures': base / 'figures',
        'v_java': (U5 / 'v21_verifiers' / 'StandaloneVerifier.java') if t == 'u6' else (U7 / 'v22_verifiers' / 'StandaloneVerifier.java'),
        'v_rust': (U5 / 'v21_verifiers' / 'verifier.rs') if t == 'u6' else (U7 / 'v22_verifiers' / 'verifier.rs'),
        'v_py': (U5 / 'v21_verifiers' / 'u3_ref_v21.py') if t == 'u6' else (U7 / 'v22_verifiers' / 'u3_ref_v22.py'),
        'wire_version': 'v2.1' if t == 'u6' else 'v2.2',
    }
    if t == 'u7' and PKG.exists():                     # the delivered package is what a reviewer receives
        for k, name in (('main_pdf', 'VJCS_Paper1_Q1_Manuscript.pdf'), ('esm_pdf', 'VJCS_Electronic_Supplementary_Material.pdf'),
                        ('docx', 'VJCS_Paper1_Q1_Manuscript.docx'), ('zip', 'VJCS_Overleaf_Submission.zip'),
                        ('letter_md', 'VJCS_Cover_Letter.md'), ('letter_docx', 'VJCS_Cover_Letter.docx')):
            if (PKG / name).exists():
                out[k] = PKG / name
    return out


def read(p):
    return Path(p).read_text(encoding='utf-8', errors='replace')


def load_json(p):
    return json.loads(Path(p).read_text(encoding='utf-8'))


# ------------------------------------------------------------------ LaTeX helpers
def strip_tex(s):
    """A crude plain-text form of a LaTeX fragment, enough for phrase checks."""
    s = re.sub(r'(?<!\\)%[^\n]*', '', s)
    s = s.replace('~', ' ').replace('\\,', ' ').replace('--', '-')
    s = re.sub(r'\\(?:emph|textit|textbf|texttt|mathit|mathrm|mathsf|Lean|text)\{([^{}]*)\}', r'\1', s)
    s = re.sub(r'\\(?:ref|eqref|cite|label)\{[^{}]*\}', ' ', s)
    s = re.sub(r'\\[a-zA-Z]+\*?', ' ', s)
    s = re.sub(r'[{}$]', ' ', s)
    return re.sub(r'\s+', ' ', s).strip()


def environments(tex, kinds=('definition', 'lemma', 'proposition', 'corollary', 'theorem', 'proof', 'algobox', 'remark')):
    """[(kind, label or None, optional title, body, start offset)] of the theorem-like environments."""
    out = []
    for m in re.finditer(r'\\begin\{(%s)\}(\[[^\]]*\])?' % '|'.join(kinds), tex):
        kind = m.group(1)
        end = tex.find('\\end{%s}' % kind, m.end())
        body = tex[m.end():end]
        lab = re.search(r'\\label\{([^}]*)\}', body)
        out.append((kind, lab.group(1) if lab else None, (m.group(2) or '')[1:-1], body, m.start()))
    return out


def env_by_label(tex, label):
    for kind, lab, title, body, pos in environments(tex):
        if lab == label:
            return kind, title, body, pos
    return None


def aux_numbers(aux_text):
    """{label: number} from \newlabel lines of an .aux file."""
    out = {}
    for m in re.finditer(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', aux_text):
        out[m.group(1)] = m.group(2)
    return out


def pdf_text(p):
    import fitz
    with fitz.open(str(p)) as d:
        return '\n'.join(pg.get_text() for pg in d), d.page_count


def norm_pdf(s):
    """PDF text with ligatures, hyphenation at line ends and soft spaces normalized."""
    s = s.replace('\ufb01', 'fi').replace('\ufb02', 'fl').replace('\ufb00', 'ff').replace('\ufb03', 'ffi').replace('\ufb04', 'ffl')
    s = s.replace('\u2212', '-').replace('\u2013', '-').replace('\u2014', '-').replace('\u00a0', ' ')
    s = re.sub(r'-\n(?=[a-z])', '', s)
    s = re.sub(r'-\n(?=[A-Z0-9])', '-', s)                 # a hyphenated name broken at the line end (K-Market)
    s = re.sub(r'\s+', ' ', s)
    return re.sub(r'(\d)- (\d)', r'\1-\2', s)          # a range broken after its dash


# ------------------------------------------------------------------ findings
class Audit:
    def __init__(self, name, target):
        self.name, self.target = name, target
        self.findings, self.checks = [], []

    def check(self, key, ok, title, severity='minor', where='', detail='', evidence='', fix=''):
        """One check; a failed check is a finding.  `key` is stable across the u6 and u7 runs."""
        self.checks.append({'key': key, 'ok': bool(ok), 'title': title})
        if not ok:
            self.findings.append({'key': key, 'audit': self.name, 'severity': severity, 'where': where, 'title': title,
                                  'detail': detail, 'evidence': evidence, 'fix': fix})
        return bool(ok)

    def info(self, key, value):
        self.checks.append({'key': key, 'ok': True, 'title': 'info', 'value': value})

    def write(self, extra=None):
        RESULTS.mkdir(parents=True, exist_ok=True)
        doc = {'audit': self.name, 'target': self.target, 'checks': len(self.checks),
               'passed': sum(1 for c in self.checks if c['ok']), 'findings': self.findings, 'check_list': self.checks}
        if extra:
            doc.update(extra)
        p = RESULTS / f'{self.name}_{self.target}.json'
        p.write_text(json.dumps(doc, indent=1, ensure_ascii=False), encoding='utf-8', newline='\n')
        sev = {}
        for f in self.findings:
            sev[f['severity']] = sev.get(f['severity'], 0) + 1
        print(f'{self.name} [{self.target}]: {len(self.checks)} checks, {len(self.findings)} findings {sev}')
        for f in self.findings:
            print(f'  [{f["severity"]}] {f["key"]}: {f["title"]}')
        return doc


def target_arg():
    t = sys.argv[1] if len(sys.argv) > 1 else 'u7'
    if t not in ('u6', 'u7'):
        raise SystemExit('target: u6 or u7')
    return t
