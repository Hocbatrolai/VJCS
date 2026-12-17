import sys; sys.dont_write_bytecode = True
r"""U7 audit a4: the 50 + 4 references and the hard rules of VJCS (World Scientific).

    python -I -B -X utf8 audit/a4_references_and_vjcs_rules.py [u6|u7] [<OOXML validator runner>]

References: entry counts (manuscript 50, ESM 4), no duplicate (key, DOI or title), every entry cited and every
citation resolved, numbering in order of first citation (ws-vjcs.bst), the fields each entry type needs, LNCS
entries complete or without a dangling series, and the context review of every citation (audit/a4_reference_review.json,
written by the reviewer after reading each citing sentence next to the entry).
VJCS rules (worldscientific.com/page/vjcs/submission-guidelines, the ws-vjcs templates): 33 or 34 pages (< 35),
abstract under 150 words with no citation and no displayed formula, six keywords separated by ';' and ending with '.',
running head of at most eight words, Acknowledgments before References, no Overfull \hbox, no underfull \vbox,
integers up to ten in words before a counted noun, figures at 600 dpi or more, every Word file valid against the
OOXML schemas (when a validator runner is given) with Duc-Hieu Nguyen as creator and last editor, and no name of
a software assistant or skill in any delivered file.
Output: audit/results/a4_<target>.json.
"""
import hashlib
import io
import json
import re
import subprocess
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_common as AC  # noqa: E402

TOOL_WORDS = ['claude', 'anthropic', 'openai', 'chatgpt', 'gpt-4', 'gpt-5', 'copilot', 'gemini', 'antigravity', 'codex',
              'cowork', 'humanizer', 'academic-humanizer', 'llm-generated', 'ai-generated', 'python-docx', 'docx skill']
COUNT_NOUNS = r'(requests|stores|sets|pages|readers|witnesses|configurations|families|rules|policies|epochs|keys|queries|' \
              r'rounds|threads|modules|levels|theorems|results|engines|languages|profiles|threats|behaviors|bits)'


def without_ai_declaration(b):
    """A "Declaration of AI Use" section names the tool on purpose (World Scientific asks for it): the scan for tool
    names skips that section, from its heading to the Acknowledgments (lower-cased bytes)."""
    i = b.find(b'declaration of ai use')
    if i < 0:
        return b
    j = b.find(b'acknowledgments', i)
    return b[:i] + (b[j:] if j > 0 else b'')


def bib_entries(text):
    out = {}
    for m in re.finditer(r'@(\w+)\{([^,]+),(.*?)\n(?=@|\Z)', text + '\n@', re.S):
        kind, key, body = m.group(1).lower(), m.group(2).strip(), m.group(3)
        fields = {k.lower(): v.strip() for k, v in re.findall(r'(\w+)\s*=\s*(\{.*?\}|\d+|\w+)\s*,?\s*(?=\w+\s*=|\}\s*$)', body, re.S)}
        out[key] = {'kind': kind, 'fields': fields, 'raw': body}
    return out


def cite_order(tex):
    order = []
    for m in re.finditer(r'\\cite\{([^}]*)\}', tex):
        for k in m.group(1).split(','):
            k = k.strip()
            if k and k not in order:
                order.append(k)
    return order


def main():
    tgt = AC.target_arg()
    runner = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    P = AC.target_paths(tgt)
    A = AC.Audit('a4', tgt)
    main_tex, esm_tex = AC.read(P['main_tex']), AC.read(P['esm_tex'])

    # ---------------------------------------------------------------- references
    for doc, bibp, auxp, bblp, tex, want in (('main', P['main_bib'], P['main_aux'], P['main_bbl'], main_tex, 50),
                                             ('esm', P['esm_bib'], P['esm_aux'], P['esm_bbl'], esm_tex, 4)):
        bib = bib_entries(AC.read(bibp))
        bbl = AC.read(bblp)
        items = re.findall(r'\\bibitem\{([^}]*)\}', bbl)
        A.check(f'R-{doc}-count', len(items) == want == len(bib), f'{doc}: {want} references in the bibliography and in the list',
                'moderate', doc, f'bib {len(bib)}, list {len(items)}')
        cited = cite_order(tex)
        A.check(f'R-{doc}-cited', set(cited) == set(items), f'{doc}: every reference is cited and every citation resolves',
                'moderate', doc, f'uncited {sorted(set(items) - set(cited))}, unresolved {sorted(set(cited) - set(items))}')
        nums = dict(re.findall(r'\\bibcite\{([^}]*)\}\{(\d+)\}', AC.read(auxp)))
        seq = [int(nums[k]) for k in cited if k in nums]
        A.check(f'R-{doc}-order', seq == sorted(seq) and seq == list(range(1, len(seq) + 1)),
                f'{doc}: references are numbered in the order of first citation (ws-vjcs.bst)', 'moderate', doc, str(seq[:12]))
        titles = [re.sub(r'[^a-z0-9]', '', e['fields'].get('title', '').lower()) for e in bib.values()]
        dois = [d for e in bib.values() for d in re.findall(r'10\.\d{4,9}/\S+?(?=[,}\s]|$)', e['raw'])]
        A.check(f'R-{doc}-dups', len(set(titles)) == len(titles) and len(set(dois)) == len(dois), f'{doc}: no duplicate reference',
                'moderate', doc)
        bad = []
        for k, e in bib.items():
            f = e['fields']
            need = {'article': ('author', 'title', 'journal', 'year', 'volume'), 'inproceedings': ('author', 'title', 'booktitle', 'year'),
                    'misc': ('author', 'title', 'year')}.get(e['kind'], ('author', 'title', 'year'))
            miss = [x for x in need if x not in f]
            if e['kind'] == 'article' and 'pages' not in f and 'note' not in f:
                miss.append('pages or article number')
            if e['kind'] == 'inproceedings' and 'pages' not in f:
                miss.append('pages')
            if miss:
                bad.append((k, miss))
        A.check(f'R-{doc}-fields', not bad, f'{doc}: every entry has the fields its type needs', 'moderate', doc, str(bad))
        dangling = [k for k, e in bib.items() if 'series' in e['fields'] and 'volume' not in e['fields']]
        A.check(f'R-{doc}-series', not dangling, f'{doc}: no LNCS entry names the series without its volume (the style then '
                'prints "Lecture Notes in Computer Science, (Springer, ...)")', 'minor', doc, str(dangling),
                'ws-vjcs.bst format of series without volume', 'give the volume or drop the series and give the DOI')
    rev = AC.load_json(AC.AUDIT / 'a4_reference_review.json')
    keys = set(re.findall(r'\\bibitem\{([^}]*)\}', AC.read(P['main_bbl'])))
    unreviewed = sorted(keys - set(rev['entries']))
    wrong = sorted(k for k, v in rev['entries'].items() if k in keys and v['verdict'] != 'ok')
    A.check('R-context-review', not unreviewed and not wrong, 'every citation was read in context next to its entry, and fits',
            'moderate', 'main', f'unreviewed {unreviewed}; not ok {wrong}')

    # ---------------------------------------------------------------- VJCS rules
    import fitz
    with fitz.open(str(P['main_pdf'])) as d:
        pages = d.page_count
        first = d[0].get_text()
        meta = d.metadata
    A.check('V-pages', pages in (33, 34), 'the manuscript has 33 or 34 pages (VJCS limit 35)', 'major', 'main PDF', f'{pages} pages')
    ab = main_tex[main_tex.find('\\begin{abstract}') + 16:main_tex.find('\\keywords')]
    words = len(AC.strip_tex(ab).split())
    A.check('V-abstract-words', words < 150, 'the abstract has fewer than 150 words', 'major', 'abstract', f'{words} words')
    A.check('V-abstract-clean', '\\cite' not in ab and not re.search(r'\\\[|\$\$|\\begin\{equation', ab),
            'the abstract has no citation and no displayed formula', 'major', 'abstract')
    kw = re.search(r'\\keywords\{([^}]*)\}', main_tex)
    kws = [x.strip() for x in kw.group(1).rstrip('.').split(';')] if kw else []
    A.check('V-keywords', len(kws) == 6 and kw.group(1).strip().endswith('.') and ',' not in kw.group(1),
            'six keywords separated by semicolons and ending with a period', 'major', 'keywords', str(kws))
    rh = re.search(r'\\markboth\{(?:[^{}]|\{[^{}]*\})*\}\{([^}]*)\}', main_tex)
    A.check('V-running-head', rh and len(rh.group(1).split()) <= 8, 'running head of at most eight words', 'moderate', 'running head',
            rh.group(1) if rh else '')
    fitp = AC.U7 / 'results' / ('u7_ai_declaration_fit.json' if A.target == 'u7' else 'u7_ai_declaration_fit_u6.json')
    fit = json.loads(fitp.read_text(encoding='utf-8')) if fitp.exists() else None
    fresh = bool(fit) and fit.get('main_tex_sha256') == hashlib.sha256(Path(P['main_tex']).read_bytes()).hexdigest()
    conc = (fit or {}).get('templates', {}).get('concise', {})
    A.check('V-ai-declaration-room', fresh and bool((fit or {}).get('fits_in_34_pages')),
            'a "Declaration of AI Use" section, which World Scientific asks of journal articles whose authors used AI tools '
            'beyond copy-editing (normally just before the Acknowledgements or References), fits in the 34 pages',
            'moderate', 'main, back matter',
            f"measured on a copy of the build: without the section {fit['without_section']['pages'] if fit else '?'} pages, "
            f"with a four-line declaration {conc.get('pages', '?')} pages" + ('' if fresh else ' (no measurement for this main.tex)'),
            fitp.name, 'make room in the back matter')
    A.check('V-ack-before-refs', main_tex.find('Acknowledgments') < main_tex.find('\\bibliography{'),
            'Acknowledgments precede the references', 'moderate', 'back matter')
    for doc, logp in (('main', P['main_log']), ('esm', P['esm_log'])):
        log = AC.read(logp)
        over = len(re.findall(r'Overfull \\hbox', log))
        uv = len(re.findall(r'Underfull \\vbox', log))
        uh = len(re.findall(r'Underfull \\hbox \(badness 10000\)', log))
        A.check(f'V-{doc}-overfull', over == 0, f'{doc}: no Overfull \\hbox', 'major', doc + ' log', f'{over}')
        A.check(f'V-{doc}-underfull', uv == 0, f'{doc}: no Underfull \\vbox (a stretched page)', 'moderate', doc + ' log',
                f'underfull vbox {uv}, underfull hbox at badness 10000 {uh}')
        A.info(f'{doc}_underfull_hbox_10000', uh)
    prose = re.sub(r'\\begin\{(table|figure|algobox|equation)\}.*?\\end\{\1\}', ' ', main_tex, flags=re.S)
    prose = re.sub(r'\$[^$]*\$', ' ', prose)                  # running text only: no table, figure, algorithm or formula
    txt = AC.strip_tex(prose[prose.find('\\section{Introduction}'):])
    small = re.findall(r'(?<![\w.$-])([0-9]|10) ' + COUNT_NOUNS + r'\b', txt)
    A.check('V-small-integers', not small, 'integers up to ten before a counted noun are written in words (journal rule)', 'minor',
            'main text', str(small[:12]))
    # figures: resolution of the PNG files
    from PIL import Image
    low = []
    for p in sorted(Path(P['figures']).glob('*.png')):
        with Image.open(p) as im:
            dpi = im.info.get('dpi', (0, 0))[0]
            if dpi < 599:
                low.append((p.name, dpi))
    A.check('V-figure-dpi', not low and any(Path(P['figures']).glob('*.png')), 'every figure PNG has at least 600 dpi', 'moderate',
            'figures', str(low))
    # metadata and tool names
    A.check('V-pdf-meta', meta.get('author') == 'Duc-Hieu Nguyen' and not any(w in (str(meta)).lower() for w in TOOL_WORDS),
            'the PDF metadata names Duc-Hieu Nguyen and no software assistant', 'moderate', 'main PDF', str({k: meta.get(k) for k in ('author', 'creator', 'producer')}))
    hits = []
    files = [P['main_pdf'], P['esm_pdf'], P['letter_md']] + list(Path(P['figures']).glob('*'))
    for p in files:
        if Path(p).exists():
            b = without_ai_declaration(Path(p).read_bytes().lower())
            hits += [(Path(p).name, w) for w in TOOL_WORDS if w.encode() in b]
    for p in (P['docx'], P['letter_docx'], P['zip']):
        if Path(p).exists():
            with zipfile.ZipFile(p) as z:
                for nme in z.namelist():
                    b = without_ai_declaration(z.read(nme).lower())
                    hits += [(Path(p).name + ':' + nme, w) for w in TOOL_WORDS if w.encode() in b]
    A.check('V-no-tool-names', not hits, 'no name of a software assistant or skill in any delivered file', 'major', 'package', str(hits[:10]))
    for p in (P['docx'], P['letter_docx']):
        if not Path(p).exists():
            A.check('V-docx-exists-' + Path(p).stem, False, f'{Path(p).name} exists', 'major', 'package')
            continue
        with zipfile.ZipFile(p) as z:
            core = z.read('docProps/core.xml').decode('utf-8', 'replace')
        cr = re.search(r'<dc:creator>([^<]*)</dc:creator>', core)
        lm = re.search(r'<cp:lastModifiedBy>([^<]*)</cp:lastModifiedBy>', core)
        A.check('V-docx-meta-' + Path(p).stem, cr and cr.group(1) == 'Duc-Hieu Nguyen' and lm and lm.group(1) == 'Duc-Hieu Nguyen',
                f'{Path(p).name}: creator and last editor Duc-Hieu Nguyen', 'moderate', Path(p).name,
                f'{cr.group(1) if cr else None} / {lm.group(1) if lm else None}')
        if runner is not None:
            r = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', str(runner), str(p)], capture_output=True, text=True,
                               encoding='utf-8', errors='replace', timeout=600)
            ok = r.returncode == 0 and 'All validations PASSED' in (r.stdout + r.stderr)
            A.check('V-docx-xsd-' + Path(p).stem, ok, f'{Path(p).name}: valid against the OOXML schemas (ECMA-376 transitional)',
                    'major', Path(p).name, (r.stdout + r.stderr).strip().splitlines()[-1:] and (r.stdout + r.stderr).strip().splitlines()[-1])
    return A.write({'pages': pages, 'abstract_words': words, 'keywords': kws})


if __name__ == '__main__':
    main()
