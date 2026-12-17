import sys; sys.dont_write_bytecode = True
r"""Does a "Declaration of AI Use" section still fit in the 34 pages of the manuscript?

    python -I -B -X utf8 src/u7_ai_declaration_fit.py        the delivered U7 manuscript
    python -I -B -X utf8 src/u7_ai_declaration_fit.py u6     the U6 manuscript (read-only, copied), for audit a4
    python -I -B -X utf8 src/u7_ai_declaration_fit.py u7pre  U7 before phase 7D: the edit list without F35 and F36,
                                                             rendered from the facts layer (finding F36 of the report)

World Scientific asks journal articles whose authors must disclose the use of AI tools to carry a section titled
"Declaration of AI Use", normally just before the Acknowledgements or the References.  What the section says is the
authors' own declaration, so the delivered manuscript does not contain it; this script only measures the page budget.
It copies the delivered LaTeX build (manuscript_src/latex_main) to work/ai_decl_fit, inserts the template below
(bracketed parts as placeholders of about the final length) before the Acknowledgments, compiles with Tectonic and
records pages, overfull boxes and the bottom of the last text line, with and without the section, in
results/u7_ai_declaration_fit.json.  The template is quoted word for word in EDITORIAL_MANAGER_SUBMISSION_GUIDE_VI.md.
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

import fitz

U7 = Path(__file__).resolve().parents[1]
TARGETS = {'u7': (U7 / 'manuscript_src' / 'latex_main', U7 / 'results' / 'u7_ai_declaration_fit.json'),
           'u6': (U7.parent / '06_u6_manuscript' / 'latex_main', U7 / 'results' / 'u7_ai_declaration_fit_u6.json'),
           'u7pre': (U7 / 'manuscript_src' / 'latex_main', U7 / 'results' / 'u7_ai_declaration_fit_u7pre.json')}
PRE_7D_TAGS = ('F35', 'F36')
TARGET = sys.argv[1] if len(sys.argv) > 1 else 'u7'
if TARGET not in TARGETS:
    raise SystemExit('target: u7 or u6')
SRC, OUT = TARGETS[TARGET]
WORK = U7 / 'work' / 'ai_decl_fit'
TECTONIC = Path(r'C:\Users\BA SANG\AppData\Local\Programs\tectonic\tectonic.exe')
ANCHOR = '\\section*{Acknowledgments}'

TEMPLATES = {
    # recommended: names the tool, the purpose and the extent, the checks made and the authors' responsibility
    'concise': (
        'The authors used [AI tool, version and provider] to [write and revise program code, draft Lean proofs, and '
        'draft and edit the text of the manuscript]. They checked all output (code by tests, proofs by the Lean kernel, '
        'numbers by regenerating them from the result files) and take full responsibility for the content of this '
        'article.'),
    # about five lines, measured for information
    'medium': (
        'The authors used [AI tool, version and provider] to [write and revise the program code of the verifiers and '
        'of the build and measurement scripts, draft Lean proofs, and draft and edit the text of the manuscript and of '
        'the supplementary material]. They checked all output (code by tests, proofs by the Lean kernel, numbers by '
        'regenerating them from the result files) and take full responsibility for the content of this article.'),
    # a longer wording, measured for information
    'extended': (
        'The authors used [name, version and provider of the AI tool] to [generate and revise the program code of the '
        'verifiers and of the build and measurement scripts, draft Lean proofs, and draft and edit the text of the '
        'manuscript and of the supplementary material]. The authors compiled and tested all generated code, had every '
        'proof checked by the Lean kernel, regenerated every reported number from the result files and checked every '
        'reference. They reviewed and edited all content and take full responsibility for the content of this article.'),
}
DECLARATION = TEMPLATES['concise']


def section(text):
    return '\\section*{Declaration of AI Use}\n\n' + text + '\n\n'


def pre_7d_main_tex():
    """main.tex of U7 before phase 7D: the sources that the edit list gives without the edits tagged F35 / F36,
    rendered with the facts layer into a scratch folder (manuscript_src is not written)."""
    sys.path[:0] = [str(U7 / 'src'), str(U7 / 'manuscript_src')]
    import u7_fix_sources as FX
    import build_latex as BL
    texts, _, bad = FX.sequence(skip=PRE_7D_TAGS)
    if bad:
        raise SystemExit(f'edit list without {PRE_7D_TAGS} does not apply: {bad}')
    src = WORK / 'pre7d_source_main'
    if src.exists():
        shutil.rmtree(src)
    shutil.copytree(U7 / 'manuscript_src' / 'source_main', src)
    for f, text in texts.items():
        if f.startswith('source_main/'):
            (src / f.split('/', 1)[1]).write_text(text, encoding='utf-8', newline='\n')
    BL.DOCS['main'] = dict(BL.DOCS['main'], src=src)
    tex, _, _ = BL.render('main', out_dir=WORK / 'pre7d_render')
    return tex


def compile_copy(folder, insert=None, tex=None):
    if folder.exists():
        shutil.rmtree(folder)
    folder.mkdir(parents=True)
    for name in ('main.tex', 'main.bbl', 'references.bib', 'ws-vjcs.cls', 'ws-vjcs.bst'):
        shutil.copyfile(SRC / name, folder / name)
    shutil.copytree(SRC / 'figures', folder / 'figures')
    tex = tex if tex is not None else (SRC / 'main.tex').read_text(encoding='ascii')
    if insert:
        if tex.count(ANCHOR) != 1:
            raise SystemExit('the Acknowledgments heading is not found exactly once')
        tex = tex.replace(ANCHOR, section(insert) + ANCHOR)
    (folder / 'main.tex').write_text(tex, encoding='ascii', newline='\n')
    env = dict(os.environ, TEMP=r'D:\DevTools\tmp', TMP=r'D:\DevTools\tmp')
    r = subprocess.run([str(TECTONIC), '--keep-logs', 'main.tex'], cwd=folder, capture_output=True, text=True,
                       encoding='utf-8', errors='replace', timeout=900, env=env)
    if r.returncode != 0:
        raise SystemExit('compile failed: ' + r.stderr[-600:])
    log = (folder / 'main.log').read_text(encoding='utf-8', errors='replace')
    with fitz.open(folder / 'main.pdf') as d:
        pages = d.page_count
        last = d[-1]
        bottom = max((b[3] for b in last.get_text('blocks') if b[4].strip()), default=0.0)
        height = last.rect.height
        sha = hashlib.sha256((folder / 'main.pdf').read_bytes()).hexdigest()
    return {'pages': pages, 'overfull': len(re.findall(r'Overfull \\[hv]box', log)),
            'undefined': len(re.findall(r'LaTeX Warning: (?:Reference|Citation)[^\n]*undefined', log)),
            'errors': len(re.findall(r'(?m)^! ', log)), 'last_page_text_bottom_pt': round(bottom, 1),
            'page_height_pt': round(height, 1), 'pdf_sha256': sha}


def main():
    tex = pre_7d_main_tex() if TARGET == 'u7pre' else (SRC / 'main.tex').read_text(encoding='ascii')
    base = compile_copy(WORK / 'without', tex=tex)
    present = '\\section*{Declaration of AI Use}' in tex      # the authors' own section is already in place
    res = {'tool': 'src/u7_ai_declaration_fit.py', 'target': TARGET,
           'source': SRC.relative_to(U7.parent).as_posix() + ' (build copied, never written)',
           'main_tex_sha256': hashlib.sha256(tex.encode('ascii')).hexdigest(),
           'section_title': 'Declaration of AI Use', 'placement': 'immediately before the Acknowledgments',
           'declaration_present': present, 'without_section': base, 'templates': {}}
    for name, text in ({} if present else TEMPLATES).items():
        r = compile_copy(WORK / name, text, tex=tex)
        r['words'] = len(re.findall(r"[A-Za-z0-9\[\]'-]+", text))
        r['text'] = text
        r['fits_in_34_pages'] = r['pages'] == base['pages'] == 34 and r['overfull'] == 0 and r['errors'] == 0
        res['templates'][name] = r
        print(f"{name} ({r['words']} words): {r['pages']} pages, last line at {r['last_page_text_bottom_pt']} pt, "
              f"{r['overfull']} overfull -> {'fits' if r['fits_in_34_pages'] else 'does not fit'}")
    res['fits_in_34_pages'] = (base['pages'] == 34 and base['overfull'] == 0 and base['errors'] == 0) if present \
        else res['templates']['concise']['fits_in_34_pages']
    OUT.write_text(json.dumps(res, indent=1, ensure_ascii=False), encoding='utf-8')
    shutil.rmtree(WORK)
    if present:
        print(f"the manuscript carries its Declaration of AI Use: {base['pages']} pages, last line at "
              f"{base['last_page_text_bottom_pt']} pt -> {'FITS' if res['fits_in_34_pages'] else 'DOES NOT FIT'}")
    else:
        print(f"without the section: {base['pages']} pages, last line at {base['last_page_text_bottom_pt']} pt; "
              f"recommended (concise) template {'FITS' if res['fits_in_34_pages'] else 'DOES NOT FIT'} in 34 pages")
    return 0 if res['fits_in_34_pages'] or TARGET == 'u7pre' else 1     # u7pre records the state of a finding


if __name__ == '__main__':
    sys.exit(main())
