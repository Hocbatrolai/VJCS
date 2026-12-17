import sys; sys.dont_write_bytecode = True
r"""Builds the U6 manuscript and its electronic supplementary material (ESM) from source_main/ and source_esm/.

    python -I -B -X utf8 build_latex.py            both documents: render, compile with Tectonic, render pages, pack
    python -I -B -X utf8 build_latex.py main       the manuscript only (and the Overleaf archive)
    python -I -B -X utf8 build_latex.py esm        the ESM only
    python -I -B -X utf8 build_latex.py --render   write latex_main/main.tex and latex_esm/esm.tex only

The sources hold placeholders between the brackets U+27E6 and U+27E7.  Each placeholder is a Python expression
evaluated against u7_facts.values() (manuscript) or u7_facts.esm_values() (ESM), strings computed from the result
files of U1 to U5c, or a table function below.  A worded comparison of the text is checked with u7_facts.claim();
the build stops when the data no longer support it.
"""
import hashlib
import re
import shutil
import subprocess
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import u7_facts as F  # noqa: E402

M3 = (HERE.parents[2] / 'Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027' / 'CLAUDE_PRO_KIT' / '22_VJCS_Q1_UPGRADE'
      / '06_milestone3_vjcs_manuscript' / 'templates' / 'latex_ws_vjcs')
TEMPLATES = HERE / 'templates' / 'latex_ws_vjcs'
TEMPLATE_SHA256 = {'ws-vjcs.cls': '52f89d545cad1003182df2696051c023835874354b1b54c7a34e508b9fd457f5',
                   'ws-vjcs.bst': '4e29fd91324bae56f62e5b009fc51f8569065615b0742326cc707ee814c24d26'}
FIG_DIR = HERE / 'figures'
TECTONIC = Path(r'C:\Users\BA SANG\AppData\Local\Programs\tectonic\tectonic.exe')
PLACEHOLDER = re.compile('\u27e6(.*?)\u27e7', re.S)
WORK = HERE / 'work'

DOCS = {
    'main': {'src': HERE / 'source_main', 'out': HERE / 'latex_main', 'tex': 'main.tex',
             'pdf': 'VJCS_Paper1_Q1_Manuscript.pdf', 'renders': WORK / 'page_renders_main'},
    'esm': {'src': HERE / 'source_esm', 'out': HERE / 'latex_esm', 'tex': 'esm.tex',
            'pdf': 'VJCS_Electronic_Supplementary_Material.pdf', 'renders': WORK / 'page_renders_esm'},
}
FIGURES = ['fig1_architecture', 'fig2_trap_fanout', 'fig3_opt_exact', 'fig4_bitemporal', 'fig5_wan',
           'fig6_concurrency', 'fig7_leakage_pir']          # the manuscript, in the order of the figure numbers
ESM_FIGURES = ['figS1_complexity']
ZIP_PATH = HERE / 'VJCS_Overleaf_Submission.zip'
ZIP_DATE = (2026, 12, 14, 0, 0, 0)
n, word, pct = F.n, F.word, F.pct


# ------------------------------------------------------------------ tables (ws-vjcs: caption above, rules of the class)
def table(label, caption, colspec, head, body, tabcolsep=None, place='t', size=None):
    out = [r'\begin{table}[' + place + ']', r'\tbl{' + caption + r'\label{' + label + '}}']
    out.append('{' + (rf'\setlength{{\tabcolsep}}{{{tabcolsep}}}' if tabcolsep else '') + (size or '')
               + r'\begin{tabular*}{\textwidth}{@{\extracolsep{\fill}}' + colspec + r'@{}}\toprule')
    for i, row in enumerate(head):
        out.append(' & '.join(row) + (r' \\ \colrule' if i == len(head) - 1 else r' \\'))
    for i, row in enumerate(body):
        if row is None:
            continue
        nxt = body[i + 1] if i + 1 < len(body) else 'END'
        end = r' \\ \botrule' if nxt == 'END' else (r' \\ \colrule' if nxt is None else r' \\')
        out.append(' & '.join(row) + end)
    out.append(r'\end{tabular*}}')
    out.append(r'\end{table}')
    return '\n'.join(out)


def _parts():
    """(label, Balana block, AuthzForce block) per part of experiment E1; a block is a dict of counters or None."""
    e1 = F.J('e1')
    keys = ('requests', 'decision_ok', 'obligation_compared', 'obligation_ok', 'profile_decision_differs_from_standard')

    def add(acc, x):
        if not x or 'requests' not in x:
            return acc
        acc = acc or {k: 0 for k in keys}
        for k in keys:
            acc[k] += x.get(k, 0)
        return acc

    rows = []
    bal = af = None
    for s in e1['real'].values():
        bal, af = add(bal, s['balana']), add(af, s['authzforce'])
    rows.append((f"{n(len(e1['real']))} XACML sets", bal, af))
    bal = af = None
    for t in e1['trap'].values():
        for alg in ('DUP', 'PUD'):
            if alg in t:
                bal, af = add(bal, t[alg].get('balana')), add(af, t[alg].get('authzforce'))
    rows.append(('DUP and PUD variants', bal, af))
    rows.append(('minimal fixed cases', add(None, e1['cases']['balana']), add(None, e1['cases']['authzforce'])))
    bal = af = None
    for c in e1['fuzz'].values():
        bal, af = add(bal, c.get('balana')), add(af, c.get('authzforce'))
    rows.append((f"fuzzing, {word(len(e1['fuzz']))} campaigns", bal, af))
    bal = af = None
    for c in e1['facpl'].values():
        bal, af = add(bal, c['normal_form'].get('balana')), add(af, c['normal_form'].get('authzforce'))
    rows.append(('FACPL normal forms', bal, af))
    return rows


def tab_parity():
    e1 = F.J('e1')
    sm = e1['summary']
    rows = _parts()
    for eng, i in (('balana', 1), ('authzforce', 2)):
        F.claim(sum(r[i]['requests'] for r in rows if r[i]) == sm[f'{eng}_requests']
                and sum(r[i]['decision_ok'] for r in rows if r[i]) == sm[f'{eng}_decision_ok'] == sm[f'{eng}_requests'],
                f'{eng}: the parts add up and every decision agrees with the profile')
        F.claim(sum(r[i]['obligation_ok'] for r in rows if r[i]) == sm[f'{eng}_obligation_ok'] == sm[f'{eng}_obligation_compared'],
                f'{eng}: every obligation set agrees with the profile')

    def cell(b):
        if not b:
            return 'refused', ''
        return f"{n(b['decision_ok'])}/{n(b['requests'])}", f"{n(b['obligation_ok'])}/{n(b['obligation_compared'])}"
    body = []
    for lab, b, a in rows:
        body.append([lab, *cell(b), *cell(a)])
    body.append(None)
    body.append([r'\textit{Total}', f"{n(sm['balana_decision_ok'])}/{n(sm['balana_requests'])}",
                 f"{n(sm['balana_obligation_ok'])}/{n(sm['balana_obligation_compared'])}",
                 f"{n(sm['authzforce_decision_ok'])}/{n(sm['authzforce_requests'])}",
                 f"{n(sm['authzforce_obligation_ok'])}/{n(sm['authzforce_obligation_compared'])}"])
    body.append([r'\textit{differs from the standard}', n(sm['balana_profile_decision_differs_from_standard']), '',
                 n(sm['authzforce_profile_decision_differs_from_standard']), ''])
    ch = sm['cert_hier']
    F.claim(ch['decision_ok'] == ch['obligation_ok'] == ch['certificate_accepted'] == ch['runs'], 'Cert-Hier certifies the standard')
    head = [['', r'\multicolumn{2}{c}{Balana~1.2.29}', r'\multicolumn{2}{c}{AuthzForce~21.0.1}'],
            ['Part of E1', 'decisions', 'obligations', 'decisions', 'obligations']]
    cap = (r'Agreement of WSO2 Balana and OW2 AuthzForce Core with their engine profiles (the standard plus '
           r'the deviations of Section~\ref{sec:parity}); obligation sets are compared when the decision is Permit or '
           r'Deny. AuthzForce refuses XACML~2.0 and the legacy algorithms, Balana one FACPL normal form. Certificates '
           rf"(S1, fan-out 16) returned the standard decision and obligations and were accepted in {n(ch['runs'])} of "
           rf"{n(ch['runs'])} runs.")
    return table('tab:parity', cap, 'lrrrr', head, body, tabcolsep='3pt')


TABLES = {'tab_parity': tab_parity}


# ------------------------------------------------------------------ render, compile, check, pack
def ensure_templates():
    TEMPLATES.mkdir(parents=True, exist_ok=True)
    for name, h in TEMPLATE_SHA256.items():
        dst = TEMPLATES / name
        if not dst.exists():
            shutil.copyfile(M3 / name, dst)
        got = hashlib.sha256(dst.read_bytes()).hexdigest()
        if got != h:
            raise RuntimeError(f'{name}: not the journal template ({got})')


def render(target='main', out_dir=None):
    d = DOCS[target]
    vals = F.values() if target == 'main' else F.esm_values()
    env = dict(vals)
    env.update(TABLES)
    if target == 'esm':
        import build_esm_tables as T
        env.update(T.TABLES)
    used = set()

    def sub(m):
        expr = m.group(1).strip()
        used.update(re.findall(r'[A-Za-z_][A-Za-z0-9_]*', expr))
        val = eval(expr, {'__builtins__': {}}, env)
        if not isinstance(val, str):
            raise TypeError(f'placeholder {expr!r} gave {type(val).__name__}')
        if re.search(r'(?<!\\)%', val):
            raise ValueError(f'unescaped percent sign in {expr!r}: {val}')
        return val

    parts = sorted(d['src'].glob('[0-9][0-9]_*.tex'))
    tex = '\n'.join(PLACEHOLDER.sub(sub, p.read_text(encoding='utf-8')) for p in parts)
    if '\u27e6' in tex or '\u27e7' in tex:
        raise ValueError('a placeholder was left open')
    bad = sorted({c for c in tex if ord(c) > 126 or (ord(c) < 32 and c not in '\n\t')})
    if bad:
        raise ValueError(f'non-ASCII characters in {d["tex"]}: {bad}')
    unused = sorted(set(vals) - used)
    out = out_dir or d['out']
    out.mkdir(parents=True, exist_ok=True)
    (out / d['tex']).write_text(tex, encoding='ascii', newline='\n')
    return tex, vals, unused


def copy_inputs(target):
    d = DOCS[target]
    out = d['out']
    (out / 'figures').mkdir(parents=True, exist_ok=True)
    for name in TEMPLATE_SHA256:
        shutil.copyfile(TEMPLATES / name, out / name)
    shutil.copyfile(d['src'] / 'references.bib', out / 'references.bib')
    for f in (FIGURES if target == 'main' else FIGURES + ESM_FIGURES):
        shutil.copyfile(FIG_DIR / f'{f}.pdf', out / 'figures' / f'{f}.pdf')


def compile_pdf(target, folder=None):
    d = DOCS[target]
    folder = folder or d['out']
    stem = d['tex'][:-4]
    for ext in ('pdf', 'log', 'aux', 'bbl', 'blg', 'out'):
        (folder / f'{stem}.{ext}').unlink(missing_ok=True)
    r = subprocess.run([str(TECTONIC), '--keep-intermediates', '--keep-logs', d['tex']], cwd=folder,
                       capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=900)
    if r.returncode != 0:
        print(r.stdout[-4000:], r.stderr[-4000:])
        raise RuntimeError('Tectonic failed')
    log = (folder / f'{stem}.log').read_text(encoding='utf-8', errors='replace')
    problems = {
        'errors': re.findall(r'^! [^\n]*', log, flags=re.M),
        'overfull': re.findall(r'Overfull \\[hv]box[^\n]*', log),
        'undefined': re.findall(r'LaTeX Warning: (?:Reference|Citation)[^\n]*undefined[^\n]*', log),
        'multiply defined': re.findall(r'LaTeX Warning: Label[^\n]*multiply defined[^\n]*', log),
        'rerun': re.findall(r'Rerun to get[^\n]*', log),
        'missing characters': re.findall(r'Missing character[^\n]*', log),
    }
    return problems, log


def render_pages(target, dpi=110):
    import fitz
    d = DOCS[target]
    pdf = HERE / d['pdf']
    if d['renders'].exists():
        shutil.rmtree(d['renders'])
    d['renders'].mkdir(parents=True)
    doc = fitz.open(pdf)
    for i, page in enumerate(doc, 1):
        page.get_pixmap(dpi=dpi).save(d['renders'] / f'page_{i:02d}.png')
    meta = dict(doc.metadata)
    count = doc.page_count
    doc.close()
    return count, meta


TEXT_WIDTH_PT = 360.0          # \typewidth of ws-vjcs: 5 in


def layout_check(pdf_path, dpi=144):
    """Ink outside the text block, and text printed over text (the check of Milestone 3: a table that is too wide
    sticks out into the margin without an Overfull warning, so the rendered page is inspected)."""
    import fitz
    import numpy as np
    doc = fitz.open(pdf_path)
    outside, overlaps = [], []
    zoom = dpi / 72
    for no, page in enumerate(doc, 1):
        full, ink = [], []
        for b in page.get_text('dict')['blocks']:
            if b['type'] != 0:
                continue
            for k, ln in enumerate(b['lines']):
                if fitz.Rect(ln['bbox']).width > TEXT_WIDTH_PT - 2:
                    full.append(fitz.Rect(ln['bbox']))
                for s in ln['spans']:
                    if s['text'].strip() and not any(f in s['font'].lower() for f in ('cmex', 'mathextension')):
                        x0, x1, (ox, oy), sz = s['bbox'][0], s['bbox'][2], s['origin'], s['size']
                        ink.append((oy - 0.66 * sz, oy + 0.16 * sz, x0, x1, (id(b), k), s['text'].strip()))
        if not full:
            continue
        right = max(r.x1 for r in full)
        left = right - TEXT_WIDTH_PT
        pix = page.get_pixmap(dpi=dpi, colorspace=fitz.csGRAY)
        a = np.frombuffer(pix.samples, dtype=np.uint8).reshape(pix.height, pix.stride)[:, :pix.width]
        band = a[int(85 * zoom):int(770 * zoom)]
        for side, cols in (('left', band[:, :int((left - 2) * zoom)]), ('right', band[:, int((right + 2) * zoom) + 1:])):
            ys, xs = np.nonzero(cols < 200)
            if len(ys):
                x_off = 0 if side == 'left' else int((right + 2) * zoom) + 1
                outside.append((no, side + ' margin', (round((xs.min() + x_off) / zoom), round(ys.min() / zoom + 85),
                                                       round((xs.max() + x_off) / zoom), round(ys.max() / zoom + 85))))
        ink.sort()
        for i, (y0, y1, x0, x1, ln, txt) in enumerate(ink):
            for y0b, y1b, x0b, x1b, lnb, txtb in ink[i + 1:]:
                if y0b >= y1:
                    break
                if lnb != ln and min(y1, y1b) - y0b > 1.5 and min(x1, x1b) - max(x0, x0b) > 1.5:
                    overlaps.append((no, txt[:30], txtb[:30]))
    doc.close()
    return outside, overlaps


def pack_overleaf():
    d = DOCS['main']
    files = ['main.tex', 'references.bib', 'ws-vjcs.cls', 'ws-vjcs.bst', 'main.bbl'] + [f'figures/{f}.pdf' for f in FIGURES]
    ZIP_PATH.unlink(missing_ok=True)
    with zipfile.ZipFile(ZIP_PATH, 'w', zipfile.ZIP_DEFLATED) as z:
        for name in files:
            info = zipfile.ZipInfo(name, date_time=ZIP_DATE)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, (d['out'] / name).read_bytes())
    return files


def build(target):
    d = DOCS[target]
    tex, vals, unused = render(target)
    print(f'{d["tex"]}: {len(tex):,} characters, {len(vals)} values, {len(F.CLAIMS)} worded claims checked')
    if unused:
        print('  values not used in the text:', ', '.join(unused))
    copy_inputs(target)
    problems, _ = compile_pdf(target)
    shutil.copyfile(d['out'] / (d['tex'][:-4] + '.pdf'), HERE / d['pdf'])
    for k, xs in problems.items():
        print(f'  {k}: {len(xs)}')
        for x in xs[:12]:
            print('     ', x)
    pages, meta = render_pages(target)
    print(f'  {d["pdf"]}: {pages} pages; author {meta.get("author")!r}, creator {meta.get("creator")!r}, '
          f'producer {meta.get("producer")!r}')
    outside, overlaps = layout_check(HERE / d['pdf'])
    problems['outside the text block'] = outside
    problems['overlapping text lines'] = overlaps
    print(f'  outside the text block: {len(outside)}; overlapping text lines: {len(overlaps)}')
    for x in (outside + overlaps)[:12]:
        print('     ', x)
    if target == 'main':
        files = pack_overleaf()
        print(f'  {ZIP_PATH.name}: {len(files)} files')
    return 1 if any(problems.values()) else 0


def main(argv):
    ensure_templates()
    targets = [a for a in argv if a in DOCS] or ['main', 'esm']
    if '--render' in argv:
        for t in targets:
            tex, vals, unused = render(t)
            print(f'{DOCS[t]["tex"]}: {len(tex):,} characters, {len(vals)} values; unused: {unused}')
        return 0
    rc = 0
    for t in targets:
        rc |= build(t)
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
