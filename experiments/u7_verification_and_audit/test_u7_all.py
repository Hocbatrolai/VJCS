import sys; sys.dont_write_bytecode = True
r"""Acceptance tests of stage U7: the red-team audits, WIRE v2.2, the corrected manuscript, the final package and
the seal.

    python -I -B -X utf8 test_u7_all.py                        all tests (about 15 minutes)
    python -I -B -X utf8 test_u7_all.py --full                 T04 reruns the complete WIRE v2.2 campaign (+7 min)
    python -I -B -X utf8 test_u7_all.py --ooxml <runner>       a4 (inside T02) also validates the Word files
    python -I -B -X utf8 test_u7_all.py T05 T12                selected tests

The tests read the delivered files and rerun the scripts that produced them where a test says so: the five audits
(T02), the generator and the campaign of WIRE v2.2 (T03, T04), the Lean rebuild (T05), the source edits (T06), the
figures (T12), a compilation of the Overleaf archive (T19) and the seal guard (T25).  Results go to
work/test_u7_results.json (only when every test runs).
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import zipfile
from pathlib import Path

import fitz
from lxml import etree

U7 = Path(__file__).resolve().parent
MS = U7 / 'manuscript_src'
sys.path[:0] = [str(MS), str(MS / 'src'), str(U7 / 'src')]
import u7_facts as F  # noqa: E402
import u7_style as S  # noqa: E402
import build_latex as BL  # noqa: E402
import build_docx as BD  # noqa: E402
import build_package as BP  # noqa: E402

PY = [sys.executable, '-I', '-B', '-X', 'utf8']
ARGS = sys.argv[1:]
FULL = '--full' in ARGS
RUNNER = ARGS[ARGS.index('--ooxml') + 1] if '--ooxml' in ARGS else None
PICK = [a.upper() for a in ARGS if re.fullmatch(r'[Tt]\d\d', a)]

PKG = U7 / 'FINAL_ULTIMATE_VJCS_SUBMISSION_PACKAGE'
MAIN_PDF, ESM_PDF, MAIN_DOCX, ZIP = BP.MAIN_PDF, BP.ESM_PDF, BP.MAIN_DOCX, BP.ZIP
LETTER_MD, LETTER_DOCX = BP.LETTER_MD, BP.LETTER_DOCX
REPORT_MD, REPORT_DOCX = BP.REPORT_MD, BP.REPORT_DOCX
GUIDE = U7 / 'EDITORIAL_MANAGER_SUBMISSION_GUIDE_VI.md'
OOXML_EVIDENCE = U7 / 'work' / 'ooxml_validation.json'
RESULTS = U7 / 'work' / 'test_u7_results.json'
REPORT_HEAD = 'M\u1ee4C 0 \u2014 PH\u00c1T HI\u1ec6N M\u1edaI, \u0110I\u1ec0U B\u1ea4T NG\u1edc & S\u00c1NG KI\u1ebeN \u0110\u1ed8T PH\u00c1 TRONG CH\u1eb6NG U7'
TOOL_NAMES = ('claude', 'anthropic', 'chatgpt', 'openai', 'copilot', 'gemini', 'antigravity', 'codex', 'cowork',
              'python-docx', 'docx4j', 'pandoc', 'humanizer', 'matplotlib', 'pymupdf')
FIGS = BL.FIGURES + BL.ESM_FIGURES
TEX_ENV = dict(os.environ, TEMP=r'D:\DevTools\tmp', TMP=r'D:\DevTools\tmp')


class Fail(AssertionError):
    pass


def check(cond, msg):
    if not cond:
        raise Fail(msg)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def run(args, timeout=3600, cwd=U7, env=None):
    r = subprocess.run(args, cwd=cwd, capture_output=True, text=True, encoding='utf-8', errors='replace',
                       timeout=timeout, env=env)
    return r.returncode, r.stdout + r.stderr


def pdf_text(p):
    with fitz.open(p) as d:
        return '\n'.join(page.get_text() for page in d)


def plain(value):
    """A rendered value as it reads in the PDF: 54.1\\% -> 54.1%, 28.49--28.84 -> 28.49-28.84."""
    v = value.replace('\\%', '%').replace('--', '\u2013').replace('~', ' ').replace('\\,', ' ')
    return re.sub(r'\\[A-Za-z]+\{([^{}]*)\}', r'\1', v)


def vi(n):
    """A count written the Vietnamese way (1.277)."""
    return f'{n:,}'.replace(',', '.')


def without_ai_declaration(text):
    """A 'Declaration of AI Use' section names the tool on purpose: the tool-name scan skips it."""
    low = text.lower()
    i = low.find('declaration of ai use')
    if i < 0:
        return text
    j = low.find('acknowledgments', i)
    return text[:i] + (text[j:] if j > 0 else '')


# ---------------------------------------------------------------------------------------------------- tests
def T01_scripts_and_bytecode():
    """Every Python file of U7 opens with the bytecode guard; no __pycache__ folder anywhere below U7."""
    pys = sorted(p for p in U7.rglob('*.py') if 'work' not in p.relative_to(U7).parts)
    bad = [p.relative_to(U7).as_posix() for p in pys
           if not p.read_text(encoding='utf-8').startswith('import sys; sys.dont_write_bytecode = True')]
    check(not bad, f'scripts without the guard line: {bad}')
    caches = [p.relative_to(U7).as_posix() for p in U7.rglob('__pycache__')]
    check(not caches, f'__pycache__ folders: {caches}')
    return f'{len(pys)} scripts with the guard line, 0 __pycache__ below 07_u7_review_seal'


def T02_audits_rerun():
    """The five audits run again on the U6 package and on the U7 package; every finding F1..Fn is closed."""
    out = []
    for target in ('u6', 'u7'):
        for a in ('a1_prose_vs_lean_theorems', 'a2_algorithms_and_wire_vs_code', 'a3_independent_numbers_audit',
                  'a4_references_and_vjcs_rules', 'a5_visual_and_humanizer_prose_audit'):
            extra = [RUNNER] if (a.startswith('a4') and RUNNER) else []
            code, log = run(PY + [f'audit/{a}.py', target] + extra, timeout=2400)
            check(code in (0, 1) and f'[{target}]' in log, f'{a} {target} did not run: {log[-400:]}')
            res = json.loads((U7 / 'audit' / 'results' / f'{a[:2]}_{target}.json').read_text(encoding='utf-8'))
            if target == 'u7':
                check(not res['findings'], f'{a} u7: findings {[f["key"] for f in res["findings"]]}')
                out.append(f'{a[:2]} {res["checks"]}')
    code, log = run(PY + ['audit/consolidate_findings.py'])
    check(code == 0, 'consolidation failed: ' + log[-400:])
    doc = json.loads((U7 / 'audit' / 'FINDINGS_F1_Fn.json').read_text(encoding='utf-8'))
    check(doc['closed'] == doc['count'], f"{doc['count'] - doc['closed']} findings still open")
    check(not any(doc['u7_findings_left'].values()), f"u7 findings left: {doc['u7_findings_left']}")
    return (f"F1-F{doc['count']} ({doc['by_severity']}) all closed; U7 checks without a finding: " + ', '.join(out)
            + f" = {sum(int(x.split()[1]) for x in out)}")


def T03_v22_generated():
    """The three v2.2 verifiers are exactly what the generator makes from the read-only v2.1 sources."""
    code, log = run(PY + ['src/u7_make_v22.py', 'check'])
    check(code == 0, 'v22_verifiers differ from their generator: ' + log[-400:])
    man = json.loads((U7 / 'v22_verifiers' / 'v22_manifest.json').read_text(encoding='utf-8'))
    for name, rec in man['files'].items():
        check(sha(U7 / 'v22_verifiers' / name) == rec['sha256'], f'{name} changed after generation')
    lines = {k: v['lines'] for k, v in man['files'].items()}
    check(max(lines.values()) < 3000, f'a verifier has 3,000 lines or more: {lines}')
    return 'regenerated byte for byte; lines ' + ', '.join(f'{k} {v:,}' for k, v in lines.items())


def T04_v22_campaign():
    """WIRE v2.2: the campaign runs again (quick form, or complete with --full) and passes; the stored complete run
    shows the numbers of the report."""
    code, log = run(PY + ['src/u7_v22_verify.py'] + ([] if FULL else ['quick']), timeout=3600)
    name = 'u7_v22_verification.json' if FULL else 'u7_v22_verification_quick.json'
    rerun = json.loads((U7 / 'results' / name).read_text(encoding='utf-8'))
    check(code == 0 and rerun['verdict'] == 'PASS' and all(rerun['checks'].values()),
          f'rerun: {[k for k, v in rerun["checks"].items() if not v]} {log[-300:]}')
    full = json.loads((U7 / 'results' / 'u7_v22_verification.json').read_text(encoding='utf-8'))
    check(full['verdict'] == 'PASS' and not full['quick'] and all(full['checks'].values()), 'stored complete run')
    b, e = full['B_a4_campaign'], full['E_four_way']
    check(b['new_family_v22_rejected'] == b['new_family_bundles'] == b['new_family_v21_accepted'], 'new family')
    check(b['pairs_where_v22_accepts_exactly_one'] == b['pairs_of_one_epoch'], 'pairs of one epoch')
    check(b['regression_count'] == 0 and b['disagreements_v22_three_languages'] == 0, 'regressions or disagreements')
    check(e['certificates'] == 2422 and e['u5b_stream']['four_way_disagreements'] == 0
          and e['profile_T']['four_way_disagreements'] == 0, 'four-way check')
    a = full['A_split_view_replay']['verdicts_v22']
    check(all(v == [0, 30] for v in a.values()), f'finding K: {a}')
    return (f"rerun {'complete' if FULL else 'quick'}: PASS in {rerun['seconds']} s; stored complete run: "
            f"{b['bundles']:,} bundles, new family {b['new_family_v22_rejected']:,}/{b['new_family_bundles']:,} refused, "
            f"{b['pairs_of_one_epoch']:,} pairs one accepted, 0 regressions; four-way {e['certificates']:,} certificates, "
            f"0 disagreements; leaf 7 accepted and leaf 8 refused (30) by {len(a)} v2.2 configurations")


def T05_lean_rebuild():
    """The Lean development builds again in a copy; every theorem stays within the three standard axioms."""
    code, log = run(PY + ['src/u7_lean_rebuild.py'], timeout=3600, env=TEX_ENV)
    check(code == 0 and 'U7_LEAN_REBUILD PASS' in log, 'Lean rebuild: ' + log[-500:])
    d = json.loads((U7 / 'results' / 'u7_lean_rebuild.json').read_text(encoding='utf-8'))
    check(d['complete_audit_theorems'] == d['theorem_declarations'] == 875, 'theorem count')
    check(not d['theorems_outside_standard_axioms_complete'] and d['sorry_ax_mentions'] == 0, 'axioms')
    check(d['build_warnings'] == 0 and d['build_errors'] == 0, 'build log')
    return (f"lake build {d['lake_build_seconds']} s, 0 warnings; {d['complete_audit_theorems']} theorems, "
            f"{d['definition_declarations']} definitions, {d['module_lines']:,} lines, axioms {d['axiom_sets_complete']}")


def T06_fix_sources():
    """The sources of U7 are the U6 sources with the logged edits, nothing more."""
    code, log = run(PY + ['src/u7_fix_sources.py', 'check'])
    check(code == 0 and 'differ from U6 + edits: none' in log, 'fix check: ' + log[-400:])
    tags = re.findall(r"'(F\d+|V22|PAGE)'", (U7 / 'src' / 'u7_fix_sources.py').read_text(encoding='utf-8'))
    return log.strip().splitlines()[0] + f'; {len(set(tags))} distinct tags'


def T07_sources_render_to_the_delivered_tex():
    """main.tex and esm.tex are exactly what the sources and the result files give today; every value is used."""
    out = U7 / 'work' / 'render_check'
    out.mkdir(parents=True, exist_ok=True)
    tex_m, vals, unused_m = BL.render('main', out_dir=out)
    check(tex_m == (MS / 'latex_main' / 'main.tex').read_text(encoding='ascii'), 'main.tex differs from its sources')
    tex_e, _, _ = BL.render('esm', out_dir=out)
    check(tex_e == (MS / 'latex_esm' / 'esm.tex').read_text(encoding='ascii'), 'esm.tex differs from its sources')
    check(not unused_m, f'values of the manuscript not used: {unused_m}')
    shutil.rmtree(out)
    return f'main.tex {len(tex_m):,} and esm.tex {len(tex_e):,} characters regenerate exactly; {len(vals)} values all used'


def T08_front_matter_limits():
    """33 or 34 pages; abstract under 150 words; six keywords; running head of at most eight words."""
    pages = fitz.open(MAIN_PDF).page_count
    check(pages in (33, 34), f'{pages} pages')
    tex = (MS / 'latex_main' / 'main.tex').read_text(encoding='ascii')
    words, _ = S.abstract_words(tex)
    check(words < 150, f'abstract of {words} words')
    kw = re.search(r'\\keywords\{([^}]*)\}', tex).group(1)
    keywords = [k.strip() for k in kw.rstrip('.').split(';') if k.strip()]
    check(len(keywords) == 6 and kw.strip().endswith('.'), f'{len(keywords)} keywords')
    head = re.search(r'\\markboth\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}\{([^{}]*)\}', tex).group(1).split()
    check(len(head) <= 8, f'running head of {len(head)} words')
    check(re.search(r'\\cite', tex.split('\\begin{abstract}')[1].split('\\end{abstract}')[0]) is None,
          'a citation in the abstract')
    esm_pages = fitz.open(ESM_PDF).page_count
    return f'{pages} pages, abstract {words} words, {len(keywords)} keywords, running head {len(head)} words; ESM {esm_pages} pages'


def T09_references():
    """50 references, all cited in order of first citation and reviewed in context; the ESM cites its own four."""
    aux = (MS / 'latex_main' / 'main.aux').read_text(encoding='utf-8')
    bib = re.findall(r'\\bibcite\{([^}]*)\}', aux)
    check(len(bib) == 50, f'{len(bib)} references')
    tex = (MS / 'latex_main' / 'main.tex').read_text(encoding='ascii')
    cited = {k.strip() for grp in re.findall(r'\\cite\{([^}]*)\}', tex) for k in grp.split(',')}
    check(cited == set(bib), f'cited but not listed {cited - set(bib)}, listed but not cited {set(bib) - cited}')
    esm_bib = re.findall(r'\\bibcite\{([^}]*)\}', (MS / 'latex_esm' / 'esm.aux').read_text(encoding='utf-8'))
    review = json.loads((U7 / 'audit' / 'a4_reference_review.json').read_text(encoding='utf-8'))
    entries = review.get('entries', review)
    ok = [k for k, v in entries.items() if (v.get('verdict') if isinstance(v, dict) else v) == 'ok']
    check(set(bib) <= set(ok), f'references without an ok context review: {sorted(set(bib) - set(ok))}')
    return f'{len(bib)} references, all cited and reviewed in context; ESM {len(esm_bib)} references'


def T10_compile_logs():
    """No error, overfull box, undefined reference or missing character in the logs; the PDFs are the last builds."""
    out = []
    for stem, folder in (('main', 'latex_main'), ('esm', 'latex_esm')):
        log = (MS / folder / f'{stem}.log').read_text(encoding='utf-8', errors='replace')
        found = {'errors': re.findall(r'^! [^\n]*', log, flags=re.M), 'overfull': re.findall(r'Overfull \\[hv]box', log),
                 'undefined': re.findall(r'LaTeX Warning: (?:Reference|Citation)[^\n]*undefined', log),
                 'multiply defined': re.findall(r'multiply defined', log),
                 'missing characters': re.findall(r'Missing character', log)}
        check(not any(found.values()), f'{stem}.log: { {k: len(v) for k, v in found.items() if v} }')
        out.append(f'{stem}: 0 errors, 0 overfull, 0 undefined')
    check(sha(MS / 'latex_main' / 'main.pdf') == sha(MAIN_PDF), 'the delivered manuscript is not the last build')
    check(sha(MS / 'latex_esm' / 'esm.pdf') == sha(ESM_PDF), 'the delivered ESM is not the last build')
    return '; '.join(out)


def T11_layout():
    """No text outside the text block and no overlapping text lines, in the manuscript and the ESM."""
    res = []
    for p in (MAIN_PDF, ESM_PDF):
        outside, overlaps = BL.layout_check(p)
        check(not outside and not overlaps, f'{p.name}: outside {outside[:3]}, overlaps {overlaps[:3]}')
        res.append(f'{p.name}: 0 outside, 0 overlaps')
    return '; '.join(res)


def T12_figures():
    """Eight figures, vector PDF and 1200 dpi PNG, author metadata only; a rebuild gives the same bytes."""
    before = {f.name: sha(f) for f in (MS / 'figures').iterdir()}
    check(len(before) == 2 * len(FIGS), f'{len(before)} figure files')
    for name in FIGS:
        with fitz.open(MS / 'figures' / f'{name}.pdf') as d:
            m = d.metadata
            check(m.get('author') == 'Duc-Hieu Nguyen' and m.get('creator') == 'Duc-Hieu Nguyen', f'{name}.pdf metadata {m}')
        check(BD.png_dpi((MS / 'figures' / f'{name}.png').read_bytes()) >= 1199.5, f'{name}.png below 1200 dpi')
    code, log = run(PY + ['build_figures.py'], cwd=MS, timeout=1800)
    check(code == 0, 'build_figures.py failed: ' + log[-500:])
    after = {f.name: sha(f) for f in (MS / 'figures').iterdir()}
    check(after == before, f'figures changed on rebuild: {[k for k in after if after[k] != before.get(k)]}')
    return f'{len(FIGS)} figures (PDF + 1200 dpi PNG); rebuild byte-identical'


def T13_docx_matches_pdf():
    """The Word manuscript has the numbers and the words of the PDF, 1200 dpi images and the author's metadata."""
    res = BD.verify(MAIN_DOCX)
    check(not res['numbers_only_in_docx'] and not res['numbers_only_in_pdf'],
          f"numbers: only in docx {res['numbers_only_in_docx']}, only in pdf {res['numbers_only_in_pdf']}")
    check(not res['words_only_in_docx'] and not res['words_only_in_pdf'],
          f"words: only in docx {res['words_only_in_docx']}, only in pdf {res['words_only_in_pdf']}")
    check(res['core']['creator'] == 'Duc-Hieu Nguyen', 'docx author')
    return f"{res['numbers_docx']:,} numbers and {res['words_docx']:,} words in both; {len(res['images'])} images at 1200 dpi"


def T14_json_values_in_pdf():
    """Every value that the manuscript takes from the result files appears in the PDF text."""
    text = re.sub(r'\s+', ' ', pdf_text(MAIN_PDF).replace('\u2212', '-').replace('\ufb01', 'fi').replace('\ufb00', 'ff')
                  .replace('\ufb02', 'fl').replace('\ufb03', 'ffi'))
    text = re.sub(r'(?<=\w)- (?=\w)', '', text)
    vals = F.values()
    src = '\n'.join(p.read_text(encoding='utf-8') for p in sorted((MS / 'source_main').glob('[0-9][0-9]_*.tex')))
    keys = set(re.findall(r'\u27e6\s*([A-Za-z_][A-Za-z0-9_]*)\s*\u27e7', src))
    used, missing = 0, []
    for k in sorted(keys):
        v = plain(vals[k])
        if '$' in v or '\\' in v:
            continue
        used += 1
        if v not in text and v.replace(' ', '') not in text.replace(' ', ''):
            missing.append((k, v))
    check(not missing, f'values not found in the PDF: {missing[:8]}')
    check(keys <= set(vals), 'every placeholder is a value of u7_facts')
    return f'{used} plain values of the result files found in the PDF text'


ALLOWED = [  # hand-written digits that are names, versions, standards, layout, protocol codes or design parameters
    r'\\catchline\{0\}\{0\}\{0000\}\{\}\{\}', r'\\hfuzz=0\.5pt', r'\[[0-9]\]', r'#[0-9]', r'\\arabic',
    r'[LR]\{[0-9.]+cm\}', r'\\leftskip[0-9]+pt', r'Hanoi 12510', r'CT0[0-9]{5}@', r'6[0-9][A-Z][0-9]{2}', r'03B50',
    r'December 14, 2026', r'(?m)^\d\.\s', r'\\res\{\d\.',
    r'XACML[~ ]?[23]\.0', r'Lean[~ ]?4\.36\.0', r'Lean[~ ]?4', r'Java~?(?:21|24\.0\.2)', r'Windows~?11',
    r'Ubuntu~?24\.04', r'TLS[~ ]?1\.3', r'Balana~?1\.2\.29', r'AuthzForce(?: Core)?~?21\.0\.1', r'Cedar~?4\.15\.0',
    r'SHA-(?:256|512)', r'Ed25519', r'RFC~?(?:9162|6962|8032)', r'LEB128', r'UTF-8', r'Section~?7\.18',
    r'WIRE~?v?2\.[012]', r'v2\.[012]', r'[Rr]ules?~?2\.[12]-[ab](?:~and~2\.2-b)?', r'2\.[12]-[ab]', r'0x0[0-3]',
    r'code[~ ]?\d+', r'\(3[01]\)', r'R\\_[A-Z]+(?:\\_[A-Z]+)*~?\(?3[01]\)?', r'both 0 when absent',
    r'D1--D12', r'D(?:13|12|1|4|8)\b', r'Theorem[~ ]?3\((?:a|b\s*\*?|c)\s*\)', r'Lemma~?U2\.1', r'S[1-5](?:\.\d)?',
    r'E(?:10|[1-9])\b', r'A[1-5]\b', r'W[1-5]\b', r'B[0-9]\b', r'R_[1-5]', r'iTrust-(?:5|10|20|40)',
    r'fan-out(?:~| )(?:2|16)(?: and 16)?', r'k=16', r'2\^\{?\d+\}?', r'16-bit', r'4-valued', r'95\\%', r'99th',
    r'p(?:50|90|99)', r'\(\d\)', r'Profile~?[VPT]', r'EXACT-STOP', r'[(]?[ivx]+[)]', r'TCB', r'at cost [01]\b',
    r'factor 2\b', r'\d-?DNF', r'2\.0 documents',
]


def T15_no_hand_typed_numbers():
    """Outside the placeholders and mathematics, the hand-written sources contain only allowed names and versions."""
    found = []
    for f in sorted(list((MS / 'source_main').glob('*.tex')) + list((MS / 'source_esm').glob('*.tex')) + [BP.LETTER_TMPL]):
        t = f.read_text(encoding='utf-8')
        t = re.sub(r'\u27e6.*?\u27e7', ' ', t, flags=re.S)
        t = re.sub(r'(?<!\\)%.*', '', t)
        t = re.sub(r'\$[^$]*\$', ' ', t)
        t = re.sub(r'\\begin\{(equation\*?|align\*?)\}.*?\\end\{\1\}', ' ', t, flags=re.S)
        t = re.sub(r'\\(?:label|ref|cite|includegraphics|Lean|url|texttt|bibliographystyle|bibliography)\s*'
                   r'(?:\[[^\]]*\])?\{[^{}]*\}', ' ', t)
        t = re.sub(r'\\(?:begin|end)\{[^}]*\}(?:\[[^\]]*\])?', ' ', t)
        t = re.sub(r'\\(?:setlength|hspace|vspace)\*?\{[^{}]*\}(?:\{[^{}]*\})?', ' ', t)
        t = re.sub(r'\\(?:new|renew)command\{?\\\w+\}?(?:\[\d\])?\{.*', ' ', t)
        for pat in ALLOWED:
            t = re.sub(pat, ' ', t)
        for m in re.finditer(r'(?<![A-Za-z\\])[0-9][0-9.,]*', t):
            found.append((f.name, m.group(0), t[max(0, m.start() - 40):m.end() + 20].replace('\n', ' ')))
    check(not found, f'hand-typed digits: {found[:10]}')
    return 'no hand-typed number in the sources of the manuscript, the ESM and the letter'


def T16_style():
    """No banned word, phrase, hedge, em dash or stacked connective in the manuscript, ESM, letter, report and guide
    (the sentence-length rule of layer 2.11 is checked by audit a5 inside T02)."""
    res = []
    for p in (MS / 'latex_main' / 'main.tex', MS / 'latex_esm' / 'esm.tex', LETTER_MD, REPORT_MD, GUIDE):
        t = p.read_text(encoding='utf-8')
        if p == REPORT_MD:
            t = t.replace(REPORT_HEAD, '')            # the heading the brief prescribes carries one dash
        found, _ = S.audit(t, p.suffix == '.tex')      # sentence length: audit a5 (T02), proofs excepted
        check(not found, f'{p.name}: {found[:5]}')
        res.append(f'{p.name} 0')
    for p in (MAIN_PDF, ESM_PDF):
        check('\u2014' not in pdf_text(p), f'an em dash in {p.name}')
    return 'findings: ' + ', '.join(res) + '; no em dash in the PDFs'


def _png_text(data):
    out, i = [], 8
    while i < len(data):
        n = int.from_bytes(data[i:i + 4], 'big')
        if data[i + 4:i + 8] in (b'tEXt', b'zTXt', b'iTXt'):
            out.append(data[i + 8:i + 8 + n])
        i += 12 + n
    return b'\n'.join(out)


def _hits(data, where):
    low = without_ai_declaration(data.decode('utf-8', errors='replace')).lower()
    return [f'{where}: {n}' for n in TOOL_NAMES if n in low]


def T17_no_tool_names():
    """No writing-tool name in the text or metadata of the delivered files (a Declaration of AI Use is exempt)."""
    hits = []
    for p in [MAIN_PDF, ESM_PDF] + [MS / 'figures' / f'{n}.pdf' for n in FIGS]:
        with fitz.open(p) as d:
            hits += _hits(json.dumps(d.metadata).encode(), p.name + ' metadata')
            hits += _hits((d.get_xml_metadata() or '').encode(), p.name + ' XMP')
            hits += _hits('\n'.join(pg.get_text() for pg in d).encode(), p.name + ' text')
    for p in (MAIN_DOCX, LETTER_DOCX, REPORT_DOCX, ZIP):
        with zipfile.ZipFile(p) as z:
            for n in z.namelist():
                data = z.read(n)
                if n.endswith('.pdf'):
                    with fitz.open(stream=data, filetype='pdf') as d:
                        data = (json.dumps(d.metadata) + '\n'.join(pg.get_text() for pg in d)).encode()
                elif n.endswith('.png'):
                    data = _png_text(data)
                hits += _hits(data, f'{p.name}:{n}')
    for n in FIGS:
        hits += _hits(_png_text((MS / 'figures' / f'{n}.png').read_bytes()), f'{n}.png')
    for p in (LETTER_MD, REPORT_MD, GUIDE):
        hits += _hits(p.read_bytes(), p.name)
    check(not hits, f'tool names: {hits[:10]}')
    return 'no tool name in 2 PDFs, 8 figures (PDF and PNG), 3 Word files, the archive, the letter, the report and the guide'


def T18_ooxml_valid():
    """The three Word files passed the OOXML schema validation, for their current bytes and the package copies."""
    ev = json.loads(OOXML_EVIDENCE.read_text(encoding='utf-8'))
    for p in (MAIN_DOCX, LETTER_DOCX, REPORT_DOCX):
        rec = ev['files'].get(p.name)
        check(rec is not None, f'no validation record for {p.name}')
        check(rec['sha256'] == sha(p), f'{p.name} changed after its validation')
        check(rec['result'] == 'PASSED', f'{p.name}: {rec["result"]}')
        with zipfile.ZipFile(p) as z:
            for n in z.namelist():
                if n.endswith(('.xml', '.rels')):
                    etree.fromstring(z.read(n))
            core = etree.fromstring(z.read('docProps/core.xml'))
            creator = core.findtext('{http://purl.org/dc/elements/1.1/}creator')
            check(creator == 'Duc-Hieu Nguyen', f'{p.name}: creator {creator}')
    for p in (MAIN_DOCX, LETTER_DOCX):
        check(sha(PKG / p.name) == sha(p), f'the package copy of {p.name} is not the validated file')
    return f"XSD validation PASSED for 3 Word files ({ev['validator']}); XML well-formed; creator Duc-Hieu Nguyen"


def T19_overleaf_archive_compiles():
    """The Overleaf archive holds the sources of the PDF and compiles from scratch to the same number of pages."""
    out = U7 / 'work' / 'zip_check'
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    with zipfile.ZipFile(PKG / ZIP.name) as z:
        names = z.namelist()
        check((MS / 'latex_main' / 'main.tex').read_bytes() == z.read('main.tex'), 'main.tex in the archive differs')
        z.extractall(out)
    code, log = run([str(BL.TECTONIC), '--keep-logs', 'main.tex'], cwd=out, timeout=900, env=TEX_ENV)
    check(code == 0, 'the archive does not compile: ' + log[-400:])
    pages = fitz.open(out / 'main.pdf').page_count
    tlog = (out / 'main.log').read_text(encoding='utf-8', errors='replace')
    check(pages == fitz.open(MAIN_PDF).page_count == 34, f'archive gives {pages} pages')
    check('Overfull' not in tlog and not re.search(r'(?m)^! ', tlog), 'overfull box or error in the archive build')
    shutil.rmtree(out)
    return f'{len(names)} files; compiles from scratch to {pages} pages with no error and no overfull box'


REQUIRED = ['VJCS_Paper1_Q1_Manuscript.pdf', 'VJCS_Electronic_Supplementary_Material.pdf', 'VJCS_Paper1_Q1_Manuscript.docx',
            'VJCS_Overleaf_Submission.zip', 'VJCS_Cover_Letter.docx', 'VJCS_Cover_Letter.md',
            'EDITORIAL_MANAGER_SUBMISSION_GUIDE_VI.md', 'SHA256SUMS.txt']


def T20_package():
    """The final package holds byte copies of the deliverables, and SHA256SUMS.txt lists every file."""
    for name in REQUIRED:
        check((PKG / name).exists(), f'{name} missing from the package')
    sums = {}
    for line in (PKG / 'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        h, name = line.split('  ', 1)
        sums[name] = h
    files = sorted(p.relative_to(PKG).as_posix() for p in PKG.rglob('*') if p.is_file() and p.name != 'SHA256SUMS.txt')
    check(sorted(sums) == files, 'SHA256SUMS.txt does not list exactly the files of the package')
    for name, h in sums.items():
        check(sha(PKG / name) == h, f'{name}: checksum')
    for p in (MAIN_PDF, ESM_PDF, MAIN_DOCX, ZIP, LETTER_MD, LETTER_DOCX, GUIDE):
        check(sums.get(p.name) == sha(p), f'{p.name} in the package is not the delivered file')
    for n in FIGS:
        for ext in ('pdf', 'png'):
            check(sums.get(f'figures/{n}.{ext}') == sha(MS / 'figures' / f'{n}.{ext}'), f'figure {n}.{ext}')
    return f'{len(files)} files and SHA256SUMS.txt, checksums verified'


def T21_cover_letter():
    """The letter is addressed to the Editor-in-Chief, states originality and exclusivity, presents the ESM and the
    v2.2 closure, and fits on one black-and-white A4 page; its numbers come from the result files."""
    md = LETTER_MD.read_text(encoding='utf-8')
    rendered, used = BP.render_letter()
    check(md == rendered, 'the letter differs from its template and the result files')
    for phrase in ('Prof. Dr. Sci. Ngoc Thanh Nguyen', 'Editor-in-Chief', 'original work',
                   'not under consideration for publication elsewhere', 'Electronic Supplementary Material',
                   'no conflict of interest', '875 theorems', 'v2.2'):
        check(phrase in md, f'the letter lacks: {phrase}')
    fill = BP.letter_fill(md)
    pages = BP.letter_preview(md, MS / 'work' / 'letter_preview.pdf')
    check(fill <= 0.98 and pages == 1, f'letter fill {fill:.0%}, {pages} pages')
    with zipfile.ZipFile(LETTER_DOCX) as z:
        doc = z.read('word/document.xml').decode('utf-8')
        styles = z.read('word/styles.xml').decode('utf-8')
    check('w:w="11906" w:h="16838"' in doc, 'the letter is not A4')
    colors = set(re.findall(r'w:color w:val="([0-9A-Fa-f]{6}|auto)"', doc + styles))
    check(colors <= {'000000', 'auto'}, f'colours in the letter: {colors}')
    return f'{len(re.findall(r"[A-Za-z0-9]+", md))} words, {len(used)} values from the result files, fill {fill:.0%}, 1 A4 page, black text'


CHECKLIST = {  # the brief of U7 and the checklist of U6: values the manuscript must carry
    'Lean core': ['lean_main', 'lean_theorems', 'lean_modules', 'lean_lines', 'parity_golden', 'parity_u5c',
                  'fourway_certs', 'mutants', 'lean_cex_w'],
    'WIRE v2.2': ['v22_family', 'v22_pairs', 'v22_bundles', 'java_lines', 'rust_lines'],
    'IAM boundary and traps': ['boundary_pct', 'trap_max_pct', 'iam_evals', 'cedar_evals', 'iam_policies'],
    'exactness': ['exact_bf_pct', 'exact_ro_pct', 'certopt_hits', 'certopt_cfgs'],
    'bitemporal': ['e8_online', 'e8_one_axis', 'e8_certs', 'uci_saving', 'iam_saving'],
    'wide-area link': ['wan_rtt', 'wan_fit_slope', 'wan_fit_r2', 'tier_saving', 'lazy_it10_pct', 'hyb_it10', 'e5_lt1'],
    'concurrency': ['conc_peak_win', 'conc_peak_vm', 'conc_ratio_span', 'conc_steal', 'conc_gc_max', 'conc_wait_32'],
    'leakage and PIR': ['a1_uci_bits', 'a1_it40_bits', 'cap_ratio', 'pir_c_go', 'pir_hint_span'],
}


def T22_checklist_in_text():
    """The values behind the checklist are in the manuscript text, and the named results and rules are present."""
    text = re.sub(r'\s+', ' ', pdf_text(MAIN_PDF))
    text = re.sub(r'(?<=\w)- (?=\w)', '', text)
    vals = F.values()
    missing = [(g, k, plain(vals[k])) for g, ks in CHECKLIST.items() for k in ks
               if plain(vals[k]).replace(' ', '') not in text.replace(' ', '')]
    check(not missing, f'checklist values missing from the PDF: {missing}')
    tex = (MS / 'latex_main' / 'main.tex').read_text(encoding='ascii')
    for phrase in ('Monoid fold equivalence',
                   'Cert-Hier Wire Format', 'e-e_0', '|\\mathit{trusted}|+f', 'WIRE v2.2', 'W4 are synthetic',
                   'no\\_split\\_view'):
        check(phrase in tex, f'the manuscript lacks {phrase!r}')
    esm = (MS / 'latex_esm' / 'esm.tex').read_text(encoding='ascii')
    for phrase in ('split\\_view\\_without\\_binding', 'theorem4\\_pair\\_needs\\_both\\_keys\\_unread', 'R\\_POSITION',
                   'R\\_QUORUM'):
        check(phrase in esm, f'the ESM lacks {phrase!r}')
    return f'{sum(len(v) for v in CHECKLIST.values())} checklist values in the PDF; named results and rules present'


def T23_ai_declaration_room():
    """A Declaration of AI Use (World Scientific) fits in the 34 pages of the delivered manuscript, measured on this
    main.tex; the guide quotes the measured template; U6 had room and U7 before phase 7D had not (finding F36)."""
    fit = json.loads((U7 / 'results' / 'u7_ai_declaration_fit.json').read_text(encoding='utf-8'))
    check(fit['main_tex_sha256'] == sha(MS / 'latex_main' / 'main.tex'), 'the measurement is not for this main.tex')
    if fit.get('declaration_present'):            # the authors' declaration is in the manuscript
        tex = (MS / 'latex_main' / 'main.tex').read_text(encoding='ascii')
        check(fit['fits_in_34_pages'] and not re.search(r'\[(?:AI tool|name, version)', tex),
              'the declaration in the manuscript overflows or still has placeholders')
    else:
        conc = fit['templates']['concise']
        check(conc['fits_in_34_pages'] and fit['without_section']['pages'] == 34, 'the concise template does not fit')
        check(conc['text'] in GUIDE.read_text(encoding='utf-8'), 'the guide does not quote the measured template')
    pre = json.loads((U7 / 'results' / 'u7_ai_declaration_fit_u7pre.json').read_text(encoding='utf-8'))
    u6 = json.loads((U7 / 'results' / 'u7_ai_declaration_fit_u6.json').read_text(encoding='utf-8'))
    check(not pre['templates']['concise']['fits_in_34_pages'] and u6['templates']['concise']['fits_in_34_pages'],
          'the evidence of F36 changed')
    fits = [f"{k} {v['words']} words" for k, v in fit['templates'].items() if v['fits_in_34_pages']]
    return (f"without the section the last line of page 34 is at {fit['without_section']['last_page_text_bottom_pt']} pt; "
            f"fits in 34 pages: {', '.join(fits)}; before 7D: {pre['templates']['concise']['pages']} pages")


def T24_report_and_guide():
    """The report opens with section 0, lists F1..Fn, scores both scales; the guide has the five steps, the file
    classes, the AI declaration and the six authors' e-mail addresses as printed on the title page."""
    md = REPORT_MD.read_text(encoding='utf-8')
    first = next(line for line in md.splitlines() if line.strip())
    check(REPORT_HEAD in first, 'the report does not open with MUC 0')
    for part in ('0.1', '0.2', '0.3'):
        check(f'### {part}' in md, f'part {part} of section 0 is missing')
    doc = json.loads((U7 / 'audit' / 'FINDINGS_F1_Fn.json').read_text(encoding='utf-8'))
    for i in range(1, doc['count'] + 1):
        check(re.search(rf'\|\s*F{i}\s*\|', md), f'F{i} is not in the report table')
    for phrase in ('VJCS', 'TDSC', 'TIFS', 'TOPS', 'W4', 'N*'):
        check(phrase in md, f'the report lacks {phrase}')
    check(not re.search(r'(?<![A-Za-z])[A-Za-z]:[\\/]', md), 'an absolute path in the report')
    g = GUIDE.read_text(encoding='utf-8')
    for phrase in ('https://www.editorialmanager.com/wspc-vjcs/login.asp', 'Main Manuscript',
                   'Electronic Supplementary Material', 'Cover Letter', 'Declaration of AI Use', 'ORCID',
                   'Bước 1', 'Bước 2', 'Bước 3', 'Bước 4', 'Bước 5'):
        check(phrase in g, f'the guide lacks {phrase!r}')
    tex = (MS / 'latex_main' / 'main.tex').read_text(encoding='ascii')
    address = re.search(r'\\address\{(.*?)\}\s*\\maketitle', tex, re.S).group(1)
    emails = re.findall(r'[A-Za-z0-9._]+@actvn\.edu\.vn', address)
    check(len(emails) == 6 and all(e in g for e in emails), f'e-mail addresses: {emails}')
    summary = json.loads((MS / 'work' / 'docx_build_summary.json').read_text(encoding='utf-8'))
    nums, words = summary['check']['numbers_pdf'], summary['check']['words_pdf']
    pages, esm_pages = fitz.open(MAIN_PDF).page_count, fitz.open(ESM_PDF).page_count
    for s in (f'{pages} trang', f'{esm_pages} trang', vi(nums), vi(words)):
        check(s in g, f'the guide does not state {s!r}')
    return (f'report: {len(md.split()):,} words, section 0 in three parts, F1-F{doc["count"]}, two scales; guide: '
            f'five steps, file classes, AI declaration, {len(emails)} e-mail addresses as on the title page')


def T25_seal():
    """The read-only trees and the sealed conference tree are unchanged (U7 guard and the U0 seal probe)."""
    code, log = run(PY + ['src/u7_guard.py', 'compare'], timeout=3600)
    check(code == 0 and 'U7_SEAL_CHECK PASS' in log and 'READONLY_CHECK PASS' in log, 'seal check: ' + log[-800:])
    lines = [x.strip() for x in log.splitlines() if 'sealed tree' in x or 'read-only' in x.lower() or '__pycache__' in x]
    return '; '.join(lines[-3:]) + '; U7_SEAL_CHECK PASS'


TESTS = [T01_scripts_and_bytecode, T02_audits_rerun, T03_v22_generated, T04_v22_campaign, T05_lean_rebuild,
         T06_fix_sources, T07_sources_render_to_the_delivered_tex, T08_front_matter_limits, T09_references,
         T10_compile_logs, T11_layout, T12_figures, T13_docx_matches_pdf, T14_json_values_in_pdf,
         T15_no_hand_typed_numbers, T16_style, T17_no_tool_names, T18_ooxml_valid, T19_overleaf_archive_compiles,
         T20_package, T21_cover_letter, T22_checklist_in_text, T23_ai_declaration_room, T24_report_and_guide, T25_seal]


def main():
    results, failed = [], 0
    for t in TESTS:
        tid = t.__name__.split('_')[0]
        if PICK and tid not in PICK:
            continue
        try:
            detail, status = t(), 'PASS'
        except Exception as e:  # noqa: BLE001 - a test reports any failure
            detail, status = f'{type(e).__name__}: {e}', 'FAIL'
            failed += 1
        results.append({'id': tid, 'test': t.__name__[len(tid) + 1:], 'doc': (t.__doc__ or '').strip(), 'status': status,
                        'detail': detail})
        print(f'{tid} {status}  {t.__name__[len(tid) + 1:]}: {detail}', flush=True)
    if not PICK:
        RESULTS.write_text(json.dumps({'passed': len(results) - failed, 'total': len(results), 'full_campaign': FULL,
                                       'results': results}, ensure_ascii=False, indent=2), encoding='utf-8')
    print(f'{len(results) - failed}/{len(results)} PASS')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
