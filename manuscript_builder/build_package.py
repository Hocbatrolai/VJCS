import sys; sys.dont_write_bytecode = True
r"""U6 final outputs: the cover letter and the submission package preview.

    python -I -B -X utf8 build_package.py

1. source_letter/VJCS_Cover_Letter.tmpl.md is filled with the values of u7_facts.py (the numbers of the result files
   of U1 to U5c) and with counts read from the built manuscript and supplement (pages, figures, tables, references).
   The result is VJCS_Cover_Letter.md and VJCS_Cover_Letter.docx: one A4 page, Times New Roman 11 pt, black text
   only.  A line budget on Times metrics estimates the page fill, and a preview set with the same page, margins and
   font (work/letter_preview.pdf) must hold the letter on one page.
2. U6_SUMMARY_REPORT_VI.md, if present, is set as U6_SUMMARY_REPORT_VI.docx in the same plain style.
3. SUBMISSION_PACKAGE_PREVIEW/ receives byte copies of the manuscript PDF, the supplement PDF, the Word manuscript,
   the Overleaf archive, the cover letter and the figures (vector PDF and 1200 dpi PNG); SHA256SUMS.txt lists
   every other file of the package.

The Word files are plain OOXML parts with fixed dates and zip times, so a rebuild gives the same bytes; the core
properties name Duc-Hieu Nguyen as author and last editor, and no part names a software tool.
"""
import hashlib
import io
import json
import re
import shutil
import zipfile
from pathlib import Path
from xml.sax.saxutils import escape

import fitz

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import u7_facts as F  # noqa: E402

U7 = HERE.parent
PKG = U7 / 'FINAL_ULTIMATE_VJCS_SUBMISSION_PACKAGE'           # U7: the final package, outside the sources
GUIDE = U7 / 'EDITORIAL_MANAGER_SUBMISSION_GUIDE_VI.md'
LETTER_TMPL = HERE / 'source_letter' / 'VJCS_Cover_Letter.tmpl.md'
LETTER_MD, LETTER_DOCX = HERE / 'VJCS_Cover_Letter.md', HERE / 'VJCS_Cover_Letter.docx'
REPORT_MD, REPORT_DOCX = U7 / 'U7_FINAL_Q1_REDTEAM_REVIEW_REPORT_VI.md', U7 / 'U7_FINAL_Q1_REDTEAM_REVIEW_REPORT_VI.docx'
MAIN_PDF = HERE / 'VJCS_Paper1_Q1_Manuscript.pdf'
ESM_PDF = HERE / 'VJCS_Electronic_Supplementary_Material.pdf'
MAIN_DOCX = HERE / 'VJCS_Paper1_Q1_Manuscript.docx'
ZIP = HERE / 'VJCS_Overleaf_Submission.zip'
SUMS = PKG / 'SHA256SUMS.txt'
AUTHOR = 'Duc-Hieu Nguyen'
DATE = '2026-12-14T00:00:00Z'
ZIP_DATE = (2026, 12, 14, 0, 0, 0)
LETTER_TITLE = 'Cover letter: Certifying Access Decisions from Partial Evidence in Hierarchical and Bitemporal Policy Stores'
REPORT_TITLE = 'U7 final red-team review report'

W = 'http://schemas.openxmlformats.org/wordprocessingml/2006/main'
R = 'http://schemas.openxmlformats.org/officeDocument/2006/relationships'
PR = 'http://schemas.openxmlformats.org/package/2006/relationships'

# A4 page; margins 2.0 cm top and bottom, 2.5 cm left and right (twips)
PAGE_W, PAGE_H, MAR_TB, MAR_LR = 11906, 16838, 1134, 1418
TEXT_W = PAGE_W - 2 * MAR_LR
FONT_PT = 11


# ---------------------------------------------------------------- the letter's values
def latex_to_text(s):
    """A value of u7_facts as plain text: 54.1\\% -> 54.1%, ranges with an en dash, ties as spaces."""
    return s.replace('\\%', '%').replace('--', '\u2013').replace('~', '\u00a0').replace('\\,', '\u2009')


def manuscript_counts():
    aux = (HERE / 'latex_main' / 'main.aux').read_text(encoding='utf-8')
    labels = re.findall(r'\\newlabel\{(fig|tab):[^}]*\}\{\{([^}]*)\}', aux)
    bbl = (HERE / 'latex_main' / 'main.bbl').read_text(encoding='utf-8')
    return {
        'main_pages': str(fitz.open(MAIN_PDF).page_count),
        'main_figures': str(len({n for k, n in labels if k == 'fig'})),
        'main_tables': str(len({n for k, n in labels if k == 'tab'})),
        'main_refs': str(len(re.findall(r'\\bibitem', bbl))),
        'esm_pages': str(fitz.open(ESM_PDF).page_count),
    }


def render_letter():
    values = {k: latex_to_text(v) for k, v in F.values().items()}
    values.update(manuscript_counts())
    used = []

    def sub(m):
        key = m.group(1)
        if key not in values:
            raise F.ClaimFailed(f'letter: no value {key}')
        used.append(key)
        return values[key]
    md = re.sub(r'\u27e6([A-Za-z0-9_]+)\u27e7', sub, LETTER_TMPL.read_text(encoding='utf-8'))
    if '\u27e6' in md or '\\' in md:
        raise F.ClaimFailed('letter: a placeholder or a LaTeX command is left')
    return md, used


REPORT_TMPL = HERE / 'source_report' / 'U6_SUMMARY_REPORT_VI.tmpl.md'
WORDS = {'zero': 0, 'one': 1, 'two': 2, 'three': 3, 'four': 4, 'five': 5, 'six': 6, 'seven': 7, 'eight': 8, 'nine': 9,
         'ten': 10, 'eleven': 11, 'twelve': 12}


def vi_number(s):
    """Vietnamese digit grouping: 110,896 -> 110.896 and 54.1% -> 54,1%."""
    return re.sub(r'\d[\d,]*(?:\.\d+)?', lambda m: m.group(0).replace(',', '\x00').replace('.', ',').replace('\x00', '.'), s)


def fraction(s):
    """'nine of the 11' -> '9/11', 'all 11' -> '11/11', 'five' -> '5'."""
    num = lambda w: str(WORDS.get(w, w))  # noqa: E731
    m = re.fullmatch(r'(\w+) of the (\w+)', s)
    if m:
        return f'{num(m.group(1))}/{num(m.group(2))}'
    m = re.fullmatch(r'all (\w+)', s)
    if m:
        return f'{num(m.group(1))}/{num(m.group(1))}'
    return num(s)


def report_values():
    """The values of the summary report: those of the manuscript and the ESM, and counts of the built files."""
    ev = F.esm_values()
    vals = {k: vi_number(latex_to_text(x)) for k, x in ev.items() if '$' not in x}
    counts = manuscript_counts()
    vals.update(counts)
    tex = (HERE / 'latex_main' / 'main.tex').read_text(encoding='ascii')
    sys.path.insert(0, str(HERE / "src"))
    import u6_style
    vals['abstract_words'] = str(u6_style.abstract_words(tex)[0])
    vals['keywords_n'] = str(len([k for k in re.search(r'\\keywords\{([^}]*)\}', tex).group(1).split(';') if k.strip()]))
    head = re.search(r'\\markboth\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}\{([^{}]*)\}', tex).group(1)
    vals['running_head_words'] = str(len(head.split()))
    esm_aux = (HERE / 'latex_esm' / 'esm.aux').read_text(encoding='utf-8')
    vals['esm_tables'] = str(len(set(re.findall(r'\\newlabel\{tab:[^}]*\}\{\{([^}]*)\}', esm_aux))))
    vals['esm_refs'] = str(len(re.findall(r'\\bibcite', esm_aux)))
    vals['values_main'], vals['values_esm'] = str(len(F.values())), str(len(ev))
    import build_esm_tables
    for name, fn in build_esm_tables.TABLES.items():      # the table generators check their own claims
        if name != 'paper':
            fn()
    vals['claims'] = str(len(set(F.CLAIMS)))
    conf = [c for c in F.get('wan', 'e4', 'cells') if c['store'] == 'conference3' and c['label'] == 'HYB@k16+L2'
            and c['tls'] == 'keepalive' and c['connect'] == 'eager'][0]
    F.claim(conf['zero_round_trip_share'] == 1.0, 'Conference, HYB, L = 2: every request decided on the client')
    vals['conf_hyb_local_us'] = vi_number(f"{conf['latency']['median_ms'] * 1000:.0f}")
    vals['n_sources'] = str(len(F.source_digests()))
    import build_latex
    vals['n_figures'] = str(len(build_latex.FIGURES + build_latex.ESM_FIGURES))
    with zipfile.ZipFile(ZIP) as z:
        vals['zip_files'] = str(len(z.namelist()))
    sv = F.get('probe5c', 'B_split_view_without_binding')
    vals['sv_configs'] = str(len(sv['verdicts']))
    for k in ('conc_swap16', 'conc_swap32', 'conc_due'):
        vals[k + '_n'] = fraction(ev[k])
    vals['n_engine_behaviors_n'] = str(len(F.ENGINE_BEHAVIORS))
    for k in ('v21_java_add', 'v21_java_del', 'v21_rust_add', 'v21_rust_del'):
        vals[k] = fraction(ev[k])
    for lab in ('thm:exact', 'thm:obl', 'thm:complexity', 'thm:binding', 'lem:small', 'lem:folds', 'lem:closure',
                'tab:lean', 'tab:folds'):
        vals['paper_' + lab.replace(':', '_')] = build_esm_tables.paper(lab).replace('~', ' ')
    vals['main_sections'] = str(len(re.findall(r'^\\section\{', tex, flags=re.M)))
    ver = json.loads((HERE / 'work' / 'reference_verification.json').read_text(encoding='utf-8'))
    bibs = set(re.findall(r'\\bibcite\{([^}]*)\}', (HERE / 'latex_main' / 'main.aux').read_text(encoding='utf-8'))) | \
        set(re.findall(r'\\bibcite\{([^}]*)\}', esm_aux))
    vals['refs_verified'] = str(sum(1 for rec in ver['records'] if rec['key'] in bibs))
    vals['n_facpl_n'] = fraction(ev['n_facpl'])
    for k in ('wan_ri_notslower', 'hyb_best_ka'):
        vals[k + '_n'] = fraction(ev[k])
    summary = json.loads((HERE / 'work' / 'docx_build_summary.json').read_text(encoding='utf-8'))['check']
    vals['docx_numbers'], vals['docx_words'] = vi_number(f"{summary['numbers_docx']:,}"), vi_number(f"{summary['words_docx']:,}")
    md, used = render_letter()
    vals['letter_values'] = str(len(used))
    vals['letter_words'] = str(len(re.findall(r'[A-Za-z0-9]+', md)))
    vals['letter_fill'] = f'{round(100 * letter_fill(md))}%'
    files = [p for p in PKG.rglob('*') if p.is_file() and p.name != 'SHA256SUMS.txt'] if PKG.exists() else []
    vals['package_files'] = str(len(files))
    res_path = HERE / 'work' / 'test_u6_results.json'
    if res_path.is_file():
        res = json.loads(res_path.read_text(encoding='utf-8'))
        vals['tests_passed'], vals['tests_total'] = str(res['passed']), str(res['total'])
        rows = ['| Mã | Phép kiểm | Kết quả | Chi tiết |', '|---|---|---|---|']
        for r in res['results']:
            detail = r['detail'].replace('|', '/').replace('\n', ' ')
            rows.append(f"| {r['id']} | {r['test'].replace('_', ' ')} | {r['status']} | {detail} |")
        vals['tests_table'] = '\n'.join(rows)
    else:
        vals['tests_passed'], vals['tests_total'], vals['tests_table'] = '0', '0', '(chưa chạy)'
    seal_path = HERE / 'work' / 'seal_check_last.json'
    seal = json.loads(seal_path.read_text(encoding='utf-8'))
    probe = ' '.join(seal['u0_probe_lines'])
    m = re.search(r'sealed tree: files now=(\d+) base=(\d+) added=(\d+) removed=(\d+) changed=(\d+)', probe)
    vals['sealed_files'] = vi_number(f'{int(m.group(1)):,}')
    vals['sealed_changes'] = f'thêm {m.group(3)}, bớt {m.group(4)}, đổi {m.group(5)} so với manifest SHA-256 của U0'
    vals['readonly_files'] = vi_number(f"{seal['readonly_files_now']:,}")
    vals['ro_added'], vals['ro_removed'], vals['ro_changed'] = str(seal['added']), str(seal['removed']), str(seal['changed'])
    vals['seal_verdict'] = 'PASS' if seal['pass'] else 'FAIL'
    vals['pycache_u6'], vals['pycache_new'] = str(seal['pycache_under_u6']), str(seal['pycache_new_or_modified'])
    return vals


def render_report():
    vals = report_values()

    def sub(m):
        key = m.group(1)
        if key not in vals:
            raise F.ClaimFailed(f'report: no value {key}')
        return vals[key]
    md = re.sub(r'\u27e6([A-Za-z0-9_]+)\u27e7', sub, REPORT_TMPL.read_text(encoding='utf-8'))
    if '\u27e6' in md:
        raise F.ClaimFailed('report: a placeholder is left')
    return md


# ---------------------------------------------------------------- markdown subset
def blocks_of(md, letter):
    """Blocks of a small Markdown subset: ('h', level, text), ('p', [lines]), ('li', marker, level, text),
    ('table', rows), ('code', [lines]), ('quote', text)."""
    lines = md.replace('\r\n', '\n').split('\n')
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        if not s or s == '---':
            i += 1
            continue
        if s.startswith('```'):
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith('```'):
                j += 1
            out.append(('code', lines[i + 1:j]))
            i = j + 1
            continue
        m = re.match(r'(#{1,4})\s+(.*)', s)
        if m and not letter:
            out.append(('h', len(m.group(1)), m.group(2)))
            i += 1
            continue
        if s.startswith('|'):
            rows = []
            while i < len(lines) and lines[i].strip().startswith('|'):
                row = lines[i].strip()
                if not re.fullmatch(r'\|(\s*:?-{3,}:?\s*\|)+', row):
                    cells = re.split(r'(?<!\\)\|', row.strip('|'))
                    rows.append([c.strip().replace('\\|', '|') for c in cells])
                i += 1
            out.append(('table', rows))
            continue
        m = re.match(r'(\s*)(\d+\.|[-*])\s+(.*)', line)
        if m:
            level = 1 if len(m.group(1)) >= 2 else 0
            marker = m.group(2) if m.group(2)[0].isdigit() else ('\u2022' if level == 0 else '\u2013')
            text = m.group(3)
            i += 1
            while i < len(lines) and lines[i].startswith(' ' * (2 if level == 0 else 4)) and lines[i].strip() \
                    and not re.match(r'\s*(\d+\.|[-*])\s+', lines[i]):
                text += ' ' + lines[i].strip()
                i += 1
            out.append(('li', marker, level, text))
            continue
        if s.startswith('>'):
            text = []
            while i < len(lines) and lines[i].strip().startswith('>'):
                text.append(lines[i].strip().lstrip('>').strip())
                i += 1
            out.append(('quote', ' '.join(text)))
            continue
        para_lines = []
        while i < len(lines) and lines[i].strip() and not lines[i].strip().startswith(('|', '```', '>')) \
                and not re.match(r'(\s*)(\d+\.|[-*])\s+', lines[i]) and not (not letter and lines[i].startswith('#')):
            para_lines.append(lines[i].strip())
            i += 1
        out.append(('p', para_lines))
    return out


INLINE = re.compile(r'(\*\*[^*]+\*\*|`[^`]+`|\*[^*\s][^*]*\*)')


def runs(text, size=None, bold=False, lang=None):
    """w:r elements for text with **bold**, *italic* and `code` spans."""
    out = []
    for part in INLINE.split(text):
        if not part:
            continue
        b, it, mono = bold, False, False
        if part.startswith('**') and part.endswith('**') and len(part) > 4:
            part, b = part[2:-2], True
        elif part.startswith('`') and part.endswith('`') and len(part) > 2:
            part, mono = part[1:-1], True
        elif part.startswith('*') and part.endswith('*') and len(part) > 2:
            part, it = part[1:-1], True
        rpr = ''
        if mono:
            rpr += '<w:rFonts w:ascii="Courier New" w:hAnsi="Courier New" w:cs="Courier New"/>'
        if b:
            rpr += '<w:b/><w:bCs/>'
        if it:
            rpr += '<w:i/><w:iCs/>'
        sz = size if not mono else (size or 2 * FONT_PT) - 2
        if sz:
            rpr += f'<w:sz w:val="{sz}"/><w:szCs w:val="{sz}"/>'
        if lang:
            rpr += f'<w:lang w:val="{lang}"/>'
        out.append(f'<w:r>{"<w:rPr>" + rpr + "</w:rPr>" if rpr else ""}<w:t xml:space="preserve">{escape(part)}</w:t></w:r>')
    return ''.join(out)


def para(content, style=None, jc=None, before=None, after=None, ind=None, keep=False):
    ppr = ''
    if style:
        ppr += f'<w:pStyle w:val="{style}"/>'
    if keep:
        ppr += '<w:keepNext/>'
    if before is not None or after is not None:
        ppr += '<w:spacing' + (f' w:before="{before}"' if before is not None else '') + \
               (f' w:after="{after}"' if after is not None else '') + '/>'
    if ind:
        ppr += f'<w:ind w:left="{ind[0]}" w:hanging="{ind[1]}"/>' if ind[1] else f'<w:ind w:left="{ind[0]}"/>'
    if jc:
        ppr += f'<w:jc w:val="{jc}"/>'
    return f'<w:p>{"<w:pPr>" + ppr + "</w:pPr>" if ppr else ""}{content}</w:p>'


def table_xml(rows, size):
    ncol = max(len(r) for r in rows)
    rows = [r + [''] * (ncol - len(r)) for r in rows]
    weight = [max(6, min(60, max(len(re.sub(r'[*`]', '', r[c])) for r in rows))) for c in range(ncol)]
    widths = [int(TEXT_W * w / sum(weight)) for w in weight]
    widths[-1] = TEXT_W - sum(widths[:-1])
    border = ''.join(f'<w:{e} w:val="single" w:sz="4" w:space="0" w:color="000000"/>'
                     for e in ('top', 'left', 'bottom', 'right', 'insideH', 'insideV'))
    x = [f'<w:tbl><w:tblPr><w:tblW w:w="{TEXT_W}" w:type="dxa"/><w:tblBorders>{border}</w:tblBorders>'
         '<w:tblLayout w:type="fixed"/><w:tblCellMar><w:left w:w="70" w:type="dxa"/><w:right w:w="70" w:type="dxa"/>'
         '</w:tblCellMar><w:tblLook w:val="04A0" w:firstRow="1" w:lastRow="0" w:firstColumn="1" w:lastColumn="0" '
         'w:noHBand="0" w:noVBand="1"/></w:tblPr><w:tblGrid>' + ''.join(f'<w:gridCol w:w="{w}"/>' for w in widths)
         + '</w:tblGrid>']
    for k, row in enumerate(rows):
        x.append('<w:tr>' + ('<w:trPr><w:cantSplit/><w:tblHeader/></w:trPr>' if k == 0 else '<w:trPr><w:cantSplit/></w:trPr>'))
        for c, cell in enumerate(row):
            x.append(f'<w:tc><w:tcPr><w:tcW w:w="{widths[c]}" w:type="dxa"/></w:tcPr>'
                     + para(runs(cell, size=size, bold=(k == 0)), before=20, after=20) + '</w:tc>')
        x.append('</w:tr>')
    x.append('</w:tbl>')
    return ''.join(x)


def body_xml(blocks, letter):
    x = []
    after_closing = False
    for blk in blocks:
        kind = blk[0]
        if kind == 'h':
            level, text = blk[1], blk[2]
            style = {1: 'Title', 2: 'Heading1', 3: 'Heading2', 4: 'Heading3'}[level]
            x.append(para(runs(text), style=style, keep=True))
        elif kind == 'p':
            lines = blk[1]
            if letter:
                content = '<w:r><w:br/></w:r>'.join(runs(line) for line in lines)
                before = 360 if after_closing else None
                after_closing = len(lines) == 1 and lines[0] in ('Sincerely,', 'Yours sincerely,')
                x.append(para(content, before=before, after=160, jc='both' if len(lines) == 1 else None))
            else:
                x.append(para(runs(' '.join(lines)), jc='both'))
        elif kind == 'li':
            marker, level, text = blk[1], blk[2], blk[3]
            left = 360 * (level + 1)
            x.append(para(runs(marker) + '<w:r><w:tab/></w:r>' + runs(text), ind=(left, 360), after=60, jc='both'))
        elif kind == 'quote':
            x.append(para(runs(blk[1]), ind=(567, 0)))
        elif kind == 'code':
            for k, line in enumerate(blk[1]):
                x.append(para(runs('`' + line + '`' if line.strip() else ' '), ind=(284, 0), before=0,
                              after=120 if k == len(blk[1]) - 1 else 0))
        elif kind == 'table':
            x.append(table_xml(blk[1], 18))
            x.append(para('', after=60))
    return ''.join(x)


def styles_xml(lang, size):
    rfonts = '<w:rFonts w:ascii="Times New Roman" w:hAnsi="Times New Roman" w:eastAsia="Times New Roman" w:cs="Times New Roman"/>'

    def pstyle(sid, name, ppr, rpr):
        return (f'<w:style w:type="paragraph" w:styleId="{sid}"><w:name w:val="{name}"/><w:basedOn w:val="Normal"/>'
                f'<w:next w:val="Normal"/><w:qFormat/><w:pPr>{ppr}</w:pPr><w:rPr>{rpr}</w:rPr></w:style>')
    return (f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<w:styles xmlns:w="{W}">'
            f'<w:docDefaults><w:rPrDefault><w:rPr>{rfonts}<w:color w:val="000000"/><w:sz w:val="{size}"/>'
            f'<w:szCs w:val="{size}"/><w:lang w:val="{lang}" w:eastAsia="en-US" w:bidi="ar-SA"/></w:rPr></w:rPrDefault>'
            '<w:pPrDefault><w:pPr><w:spacing w:after="120" w:line="240" w:lineRule="auto"/></w:pPr></w:pPrDefault>'
            '</w:docDefaults>'
            '<w:style w:type="paragraph" w:default="1" w:styleId="Normal"><w:name w:val="Normal"/><w:qFormat/></w:style>'
            + pstyle('Title', 'Title', '<w:keepNext/><w:spacing w:before="0" w:after="240"/><w:jc w:val="center"/>',
                     '<w:b/><w:bCs/><w:sz w:val="30"/><w:szCs w:val="30"/>')
            + pstyle('Heading1', 'heading 1', '<w:keepNext/><w:spacing w:before="240" w:after="120"/><w:outlineLvl w:val="0"/>',
                     '<w:b/><w:bCs/><w:sz w:val="26"/><w:szCs w:val="26"/>')
            + pstyle('Heading2', 'heading 2', '<w:keepNext/><w:spacing w:before="200" w:after="100"/><w:outlineLvl w:val="1"/>',
                     '<w:b/><w:bCs/><w:sz w:val="23"/><w:szCs w:val="23"/>')
            + pstyle('Heading3', 'heading 3', '<w:keepNext/><w:spacing w:before="160" w:after="80"/><w:outlineLvl w:val="2"/>',
                     '<w:b/><w:bCs/><w:i/><w:iCs/>')
            + '<w:style w:type="table" w:default="1" w:styleId="TableNormal"><w:name w:val="Normal Table"/>'
              '<w:uiPriority w:val="99"/><w:semiHidden/><w:unhideWhenUsed/><w:tblPr><w:tblInd w:w="0" w:type="dxa"/>'
              '<w:tblCellMar><w:top w:w="0" w:type="dxa"/><w:left w:w="108" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/>'
              '<w:right w:w="108" w:type="dxa"/></w:tblCellMar></w:tblPr></w:style></w:styles>')


def docx_bytes(md, letter, title, lang):
    blocks = blocks_of(md, letter)
    footer = not letter
    fref = '<w:footerReference w:type="default" r:id="rId3"/>' if footer else ''
    sect = (f'<w:sectPr>{fref}'
            f'<w:pgSz w:w="{PAGE_W}" w:h="{PAGE_H}"/><w:pgMar w:top="{MAR_TB}" w:right="{MAR_LR}" w:bottom="{MAR_TB}" '
            f'w:left="{MAR_LR}" w:header="567" w:footer="567" w:gutter="0"/><w:cols w:space="720"/></w:sectPr>')
    document = (f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<w:document xmlns:w="{W}" xmlns:r="{R}">'
                f'<w:body>{body_xml(blocks, letter)}{sect}</w:body></w:document>')
    parts = {
        '[Content_Types].xml':
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
            '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
            '<Default Extension="xml" ContentType="application/xml"/>'
            '<Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/>'
            '<Override PartName="/word/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.styles+xml"/>'
            '<Override PartName="/word/settings.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.settings+xml"/>'
            + ('<Override PartName="/word/footer1.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.footer+xml"/>' if footer else '')
            + '<Override PartName="/docProps/core.xml" ContentType="application/vnd.openxmlformats-package.core-properties+xml"/>'
            '<Override PartName="/docProps/app.xml" ContentType="application/vnd.openxmlformats-officedocument.extended-properties+xml"/>'
            '</Types>',
        '_rels/.rels':
            f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<Relationships xmlns="{PR}">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/>'
            '<Relationship Id="rId2" Type="http://schemas.openxmlformats.org/package/2006/relationships/metadata/core-properties" Target="docProps/core.xml"/>'
            '<Relationship Id="rId3" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/extended-properties" Target="docProps/app.xml"/>'
            '</Relationships>',
        'docProps/core.xml':
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<cp:coreProperties xmlns:cp="http://schemas.openxmlformats.org/package/2006/metadata/core-properties" '
            'xmlns:dc="http://purl.org/dc/elements/1.1/" xmlns:dcterms="http://purl.org/dc/terms/" '
            'xmlns:dcmitype="http://purl.org/dc/dcmitype/" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">'
            f'<dc:title>{escape(title)}</dc:title><dc:creator>{AUTHOR}</dc:creator><cp:lastModifiedBy>{AUTHOR}</cp:lastModifiedBy>'
            f'<cp:revision>1</cp:revision><dcterms:created xsi:type="dcterms:W3CDTF">{DATE}</dcterms:created>'
            f'<dcterms:modified xsi:type="dcterms:W3CDTF">{DATE}</dcterms:modified></cp:coreProperties>',
        'docProps/app.xml':
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<Properties xmlns="http://schemas.openxmlformats.org/officeDocument/2006/extended-properties" '
            'xmlns:vt="http://schemas.openxmlformats.org/officeDocument/2006/docPropsVTypes">'
            '<Company>Academy of Cryptography Techniques</Company></Properties>',
        'word/_rels/document.xml.rels':
            f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<Relationships xmlns="{PR}">'
            '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
            '<Relationship Id="rId2" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/settings" Target="settings.xml"/>'
            + ('<Relationship Id="rId3" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/footer" Target="footer1.xml"/>' if footer else '')
            + '</Relationships>',
        'word/document.xml': document,
        'word/styles.xml': styles_xml(lang, 2 * FONT_PT),
        'word/settings.xml':
            f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<w:settings xmlns:w="{W}"><w:zoom w:percent="100"/>'
            '<w:defaultTabStop w:val="720"/><w:characterSpacingControl w:val="doNotCompress"/>'
            '<w:compat><w:compatSetting w:name="compatibilityMode" w:uri="http://schemas.microsoft.com/office/word" w:val="15"/>'
            '</w:compat></w:settings>',
    }
    if footer:
        parts['word/footer1.xml'] = (f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<w:ftr xmlns:w="{W}" xmlns:r="{R}">'
                                     '<w:p><w:pPr><w:jc w:val="center"/></w:pPr><w:fldSimple w:instr=" PAGE ">'
                                     '<w:r><w:t>1</w:t></w:r></w:fldSimple></w:p></w:ftr>')
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', zipfile.ZIP_DEFLATED) as z:
        for name, data in parts.items():
            info = zipfile.ZipInfo(name, date_time=ZIP_DATE)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, data.encode('utf-8'))
    return buf.getvalue()


# ---------------------------------------------------------------- one-page checks of the letter
def letter_fill(md):
    """Share of the A4 text height that the letter takes, by greedy line breaking on Times-Roman metrics at
    11 pt (Word's single spacing for Times New Roman: 1.15 x size) and the paragraph spacing used above."""
    width_pt, height_pt, line = TEXT_W / 20, (PAGE_H - 2 * MAR_TB) / 20, FONT_PT * 1.15

    def nlines(text, width):
        n, cur = 1, ''
        for word in re.sub(r'[*`]', '', text).split():
            trial = (cur + ' ' + word).strip()
            if fitz.get_text_length(trial, fontname='Times-Roman', fontsize=FONT_PT) <= width:
                cur = trial
            else:
                n, cur = n + 1, word
        return n
    total, after_closing = 0.0, False
    for blk in blocks_of(md, True):
        if blk[0] == 'p':
            total += sum(nlines(x, width_pt) for x in blk[1]) * line + 8 + (18 if after_closing else 0)
            after_closing = len(blk[1]) == 1 and blk[1][0] in ('Sincerely,', 'Yours sincerely,')
        elif blk[0] == 'li':
            total += nlines(blk[1] + ' ' + blk[3], width_pt - 18) * line + 3
    return total / height_pt


def letter_preview(md, out_pdf):
    """Set the letter on A4 with the margins, font (Times New Roman of the system) and spacing of the Word file;
    return the number of pages."""
    html, after_closing = [], False
    for blk in blocks_of(md, True):
        if blk[0] == 'p':
            text = '<br/>'.join(escape(x) for x in blk[1])
            text = re.sub(r'[*]([^*]+)[*]', lambda m: '<i>' + m.group(1) + '</i>', text)
            top = 18 if after_closing else 0
            after_closing = len(blk[1]) == 1 and blk[1][0] in ('Sincerely,', 'Yours sincerely,')
            html.append(f'<p style="margin-top:{top}pt">{text}</p>')
        elif blk[0] == 'li':
            html.append(f'<p class="li">{escape(blk[1])}&#160;&#160;{escape(blk[3])}</p>')
    fonts = Path('C:/Windows/Fonts')
    archive = fitz.Archive(str(fonts)) if (fonts / 'times.ttf').is_file() else None
    face = ('@font-face {font-family: tnr; src: url(times.ttf);} '
            '@font-face {font-family: tnr; src: url(timesi.ttf); font-style: italic;} ') if archive else ''
    css = (face + f'body {{font-family: {"tnr" if archive else "serif"}; font-size: {FONT_PT}pt; line-height: 1.15;}} '
           'p {margin-bottom: 8pt; text-align: justify;} '
           'p.li {margin-left: 18pt; text-indent: -18pt; margin-top: 0pt; margin-bottom: 3pt;}')
    story = fitz.Story(html=''.join(html), user_css=css, archive=archive)
    rect = fitz.paper_rect('a4')
    where = rect + (MAR_LR / 20, MAR_TB / 20, -MAR_LR / 20, -MAR_TB / 20)
    writer = fitz.DocumentWriter(str(out_pdf))
    pages, more = 0, 1
    while more:
        dev = writer.begin_page(rect)
        more, _ = story.place(where)
        story.draw(dev)
        writer.end_page()
        pages += 1
    writer.close()
    return pages


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    md, used = render_letter()
    LETTER_MD.write_text(md, encoding='utf-8')
    LETTER_DOCX.write_bytes(docx_bytes(md, True, LETTER_TITLE, 'en-US'))
    fill = letter_fill(md)
    (HERE / 'work').mkdir(exist_ok=True)
    pages = letter_preview(md, HERE / 'work' / 'letter_preview.pdf')
    words = len(re.findall(r'[A-Za-z0-9]+', md))
    print(f'cover letter: {words} words, {len(used)} values from the result files, estimated page fill {fill:.0%}, '
          f'preview on A4: {pages} page(s)')
    if fill > 0.98 or pages != 1:
        raise SystemExit('the cover letter does not fit on one A4 page')
    if REPORT_MD.exists():                       # U7: the report is written by hand from the audit results
        REPORT_DOCX.write_bytes(docx_bytes(REPORT_MD.read_text(encoding='utf-8'), False, REPORT_TITLE, 'vi-VN'))
        print(f'{REPORT_MD.name} and {REPORT_DOCX.name}: {REPORT_DOCX.stat().st_size:,} bytes')
    # the package preview, rebuilt from scratch
    if PKG.exists():
        for p in sorted(PKG.rglob('*'), reverse=True):
            p.unlink() if p.is_file() else p.rmdir()
    (PKG / 'figures').mkdir(parents=True)
    for src in (MAIN_PDF, ESM_PDF, MAIN_DOCX, ZIP, LETTER_MD, LETTER_DOCX) + ((GUIDE,) if GUIDE.exists() else ()):
        shutil.copyfile(src, PKG / src.name)
    for f in sorted((HERE / 'figures').iterdir()):
        if f.suffix in ('.pdf', '.png'):
            shutil.copyfile(f, PKG / 'figures' / f.name)
    files = sorted(p for p in PKG.rglob('*') if p.is_file() and p != SUMS)
    SUMS.write_text(''.join(f'{sha(p)}  {p.relative_to(PKG).as_posix()}\n' for p in files), encoding='utf-8')
    print(f'{PKG.name}: {len(files)} files and {SUMS.name}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
