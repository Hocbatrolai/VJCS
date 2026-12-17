import sys; sys.dont_write_bytecode = True
r"""U7 audit a5: the rendered pages, looked at, and the prose, read against the academic-humanizer layers 1-5.

    python -I -B -X utf8 audit/a5_visual_and_humanizer_prose_audit.py [u6|u7]

Visual part
  every page of the manuscript, the ESM and the cover letter is rendered to PNG (audit/renders/<target>/, 110 dpi) and
  four pages at a time to contact sheets (sheet_*.png) for the reviewer; the script measures, page by page, text outside
  the text block, overlapping lines, and the smallest font of the page (figure labels included); the reviewer's notes,
  one per page, are read from audit/a5_visual_notes_<target>.json and every page must have one.
Prose part (paper mode, layers 1-5 of the skill): em dashes, the AI vocabulary of layer 1, boilerplate emphasis,
  formulaic openers, consecutive connectives, vague hedges, empty intensifiers, novelty padding, significance hype,
  verbs stronger than the evidence, and sentences of more than 50 words, in the running text of the manuscript and the
  ESM (theorem statements, proofs, tables and captions excluded from the length rule) and in the cover letter.
Output: audit/results/a5_<target>.json.
"""
import json
import re
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_common as AC  # noqa: E402

AI_VOCAB = r'\b(delve|delves|underscore[sd]?|intricate|tapestry|testament|pivotal|showcase[sd]?|showcasing|foster(s|ed|ing)?|' \
           r'leverag(e|es|ed|ing)|realm|seamless(ly)?|groundbreaking|vibrant|paramount|crucial(ly)?|cutting-edge|game-chang\w*|' \
           r'holistic|synerg\w*|unlock(s|ed)?|empower\w*|robustly|meticulous(ly)?)\b'
EMPHASIS = r'\b(it is worth noting|it should be (noted|emphasized)|notably,|importantly,|interestingly,|needless to say|' \
           r'it is important to note)'
OPENERS = r'\b(in recent years|with the rapid development|despite recent advances|in today\'s|in the era of)\b'
HEDGES = r'\b(somewhat|relatively|fairly|to some extent|quite|rather)\b'
INTENSIFIERS = r'\b(extensive(ly)?|comprehensive(ly)?|thorough(ly)?|a wide range of|numerous|a plethora of|a myriad of)\b'
NOVELTY = r'\b(novel|to the best of our knowledge|for the first time)\b'
HYPE = r'\b(paves? the way|sheds? light|opens? new avenues|bridges? the gap|revolutioni[sz]e\w*|of paramount importance|' \
       r'a crucial step|state-of-the-art)\b'
OVERCLAIM = r'\b(demonstrat(es|ed|ing)? that|guarantees? that|significantly (outperform|better|faster|reduc)\w*|' \
            r'is the number of round trips times)\b'
COLLOQUIAL = r'\b(the bound is a bound|not a design taste|nearly all of the cuts)\b'
CONNECTIVES = ('Moreover', 'Furthermore', 'Additionally', 'In addition', 'In particular', 'Also')


def prose_of(tex):
    """Running text of a LaTeX document: no preamble, no table, figure, algorithm, display math or bibliography."""
    start = tex.find('\\section{')
    body = tex[start if start > 0 else tex.find('\\begin{document}'):tex.find('\\bibliographystyle')]
    body = re.sub(r'\\item\b', '. ', body)
    body = re.sub(r'\\begin\{(table|figure|algobox|equation\*?|align\*?)\}.*?\\end\{\1\}', ' ', body, flags=re.S)
    return body


def sentences(text):
    t = AC.strip_tex(text)
    t = re.sub(r'\b(e\.g|i\.e|et al|cf|vs|Fig|Sec|Eq|resp|approx)\.', lambda m: m.group(0).replace('.', '\u2024'), t)
    t = re.sub(r'\\item\b|\(i+v?\)|\(v\)|\(vi\)', '. ', t)
    out = [s.replace('\u2024', '.') for s in re.split(r'(?<=[.!?;:])\s+(?=[A-Z(])', t)]
    return [s for s in out if len(s.split()) > 2]


def formal_spans(tex):
    """Theorem-like statements and proofs (the length rule does not apply to them)."""
    spans = [m.group(0) for m in re.finditer(r'\\begin\{(definition|lemma|proposition|corollary|theorem|proof)\}.*?\\end\{\1\}', tex, re.S)]
    # a restated result of the ESM: \res{Lemma 6 (...)} and its statement, up to the end of the paragraph
    spans += [m.group(0) for m in re.finditer(r'\\res\{(?:Lemma|Theorem|Proposition|Corollary)[^\n]*', tex)]
    return spans


def lint(text, where):
    found = []
    low = text
    for name, rx in (('em dash', r'\u2014|---'), ('AI vocabulary', AI_VOCAB), ('boilerplate emphasis', EMPHASIS),
                     ('formulaic opener', OPENERS), ('vague hedge', HEDGES), ('empty intensifier', INTENSIFIERS),
                     ('novelty padding', NOVELTY), ('significance hype', HYPE), ('verb stronger than the evidence', OVERCLAIM),
                     ('colloquial or tautological phrase', COLLOQUIAL)):
        for m in re.finditer(rx, low, re.I if name != 'em dash' else 0):
            ctx = AC.strip_tex(low[max(0, m.start() - 70):m.end() + 70])
            found.append({'rule': name, 'where': where, 'match': m.group(0), 'context': ctx})
    sents = sentences(text)
    for a, b in zip(sents, sents[1:]):
        if any(a.startswith(c + ' ') or a.startswith(c + ',') for c in CONNECTIVES) and \
                any(b.startswith(c + ' ') or b.startswith(c + ',') for c in CONNECTIVES):
            found.append({'rule': 'consecutive connectives', 'where': where, 'match': a[:40] + ' / ' + b[:40], 'context': ''})
    return found


def render(target, P):
    import fitz
    out = AC.AUDIT / 'renders' / target
    out.mkdir(parents=True, exist_ok=True)
    for old in out.glob('*.png'):
        old.unlink()
    pages, metrics = [], []
    letter_pdf = AC.MS / 'work' / 'letter_preview.pdf' if target == 'u7' else AC.U6 / 'work' / 'letter_preview.pdf'
    for doc, p in (('main', P['main_pdf']), ('esm', P['esm_pdf']), ('letter', letter_pdf)):
        if not Path(p).exists():
            continue
        with fitz.open(str(p)) as d:
            for i, pg in enumerate(d):
                png = out / f'{doc}_{i + 1:02d}.png'
                pg.get_pixmap(dpi=110).save(str(png))
                pages.append((doc, i + 1, png))
                W, H = pg.rect.width, pg.rect.height
                spans, outside, small = [], 0, 99.0
                for b in pg.get_text('dict')['blocks']:
                    for ln in b.get('lines', []):
                        for sp in ln['spans']:
                            if not sp['text'].strip():
                                continue
                            x0, y0, x1, y1 = sp['bbox']
                            tex_font = re.search(r'LM|CM|Latin|lmmath|cmmi|cmsy|cmr|cmex|msam|msbm', sp['font'], re.I)
                            if not tex_font and len(sp['text'].strip()) >= 2:   # figure text (math sub-scripts excluded)
                                spans.append((x0, y0, x1, y1, sp['size']))
                                small = min(small, sp['size'])
                            if x0 < 18 or x1 > W - 18 or y0 < 18 or y1 > H - 18:
                                outside += 1
                over = 0
                spans.sort(key=lambda s: (s[1], s[0]))
                for a in range(len(spans)):
                    for b2 in range(a + 1, min(a + 40, len(spans))):
                        s1, s2 = spans[a], spans[b2]
                        ix = min(s1[2], s2[2]) - max(s1[0], s2[0])
                        iy = min(s1[3], s2[3]) - max(s1[1], s2[1])
                        if ix > 2 and iy > 0.45 * min(s1[3] - s1[1], s2[3] - s2[1]):
                            over += 1
                ptxt = pg.get_text()
                metrics.append({'doc': doc, 'page': i + 1, 'spans': len(spans), 'outside': outside, 'overlaps': over,
                                'figure_or_float': bool(re.search(r'(Fig\.|Table) S?\d+\.|Algorithm \d', ptxt)),
                                'figure': bool(re.search(r'Fig\. S?\d+\.', ptxt)),
                                'smallest_font_pt': round(small, 2) if spans else None,
                                'images_or_drawings': len(pg.get_images()) + (1 if pg.get_drawings() else 0)})
    from PIL import Image
    for k in range(0, len(pages), 4):
        ims = [Image.open(x[2]) for x in pages[k:k + 4]]
        w, h = max(i.width for i in ims), max(i.height for i in ims)
        sheet = Image.new('RGB', (2 * w, 2 * h), 'white')
        for j, im in enumerate(ims):
            sheet.paste(im, ((j % 2) * w, (j // 2) * h))
        sheet.save(out / f'sheet_{k // 4 + 1:02d}.png')
        for im in ims:
            im.close()
    return pages, metrics


def main():
    tgt = AC.target_arg()
    P = AC.target_paths(tgt)
    A = AC.Audit('a5', tgt)
    pages, metrics = render(tgt, P)
    A.info('pages_rendered', len(pages))
    out_pages = [m for m in metrics if m['outside'] > 0]
    ovl = [m for m in metrics if m['overlaps'] > 0]
    tiny = [m for m in metrics if m['smallest_font_pt'] is not None and m['smallest_font_pt'] < 5.0]
    A.check('V-outside', not out_pages, 'no text outside the page margins', 'moderate', 'all pages', str([(m['doc'], m['page']) for m in out_pages]))
    A.check('V-overlaps', not ovl, 'no overlapping text lines', 'moderate', 'all pages',
            str([(m['doc'], m['page'], m['overlaps']) for m in ovl][:12]))
    A.check('V-tiny-fonts', not tiny, 'no text smaller than 5 pt on any page (figure labels included)', 'moderate', 'all pages',
            str([(m['doc'], m['page'], m['smallest_font_pt']) for m in tiny]))
    notes_p = AC.AUDIT / f'a5_visual_notes_{tgt}.json'
    notes = AC.load_json(notes_p) if notes_p.exists() else {'pages': {}}
    need = [f'{d}_{p:02d}' for d, p, _ in pages] if tgt == 'u7' else \
        [f'{m["doc"]}_{m["page"]:02d}' for m in metrics if m['figure'] or m['doc'] == 'letter']
    missing = [k for k in need if k not in notes['pages']]
    A.check('V-looked-at', not missing, 'every page that must be looked at has a reviewer note' +
            (' (all pages)' if tgt == 'u7' else ' (the pages with figures and the letter)'), 'moderate',
            'renders', f'{len(need)} pages; without a note: {missing[:15]}')
    for k, v in notes['pages'].items():
        if v.get('verdict') != 'ok':
            A.check('V-note-' + k, False, f'visual inspection, {k}: {v.get("note", "")}', v.get('severity', 'minor'), k,
                    v.get('note', ''), '', v.get('fix', ''))
    # ---------------------------------------------------------------- prose
    main_tex, esm_tex = AC.read(P['main_tex']), AC.read(P['esm_tex'])
    letter = AC.read(P['letter_md']) if Path(P['letter_md']).exists() else ''
    found = lint(prose_of(main_tex), 'main') + lint(prose_of(esm_tex), 'esm') + lint(letter, 'letter')
    # keep the legitimate technical uses: "rather than", "quite" never; "novel" none; "relatively" none
    found = [f for f in found if not (f['rule'] == 'vague hedge' and re.match(r'rather', f['match'], re.I))]
    rules = {}
    for f in found:
        rules.setdefault(f['rule'], []).append(f)
    for rule in ('em dash', 'AI vocabulary', 'boilerplate emphasis', 'formulaic opener', 'vague hedge', 'empty intensifier',
                 'novelty padding', 'significance hype', 'verb stronger than the evidence', 'colloquial or tautological phrase',
                 'consecutive connectives'):
        hits = rules.get(rule, [])
        sev = 'moderate' if rule in ('verb stronger than the evidence', 'em dash') else 'minor'
        A.check('P-' + rule.replace(' ', '-'), not hits, f'prose: no {rule} (academic-humanizer)', sev,
                ', '.join(sorted({h['where'] for h in hits})), json.dumps([h['match'] + ' :: ' + h['context'][:110] for h in hits[:6]],
                                                                         ensure_ascii=False))
    longs = []
    for doc, tex in (('main', main_tex), ('esm', esm_tex)):
        prose = prose_of(tex)
        for span in formal_spans(prose):
            prose = prose.replace(span, ' ')
        for s in sentences(prose):
            nw = len(s.split())
            if nw > 50:
                longs.append((doc, nw, s[:150]))
    A.check('P-long-sentences', not longs, 'prose: no sentence of more than 50 words outside formal statements (layer 2.11)',
            'minor', 'main, esm', json.dumps(longs[:8], ensure_ascii=False))
    A.info('sentences_over_45_words', sum(1 for doc, tex in (('main', main_tex), ('esm', esm_tex)) for s in sentences(prose_of(tex))
                                          if len(s.split()) > 45))
    return A.write({'metrics': metrics, 'prose_hits': found, 'long_sentences': longs})


if __name__ == '__main__':
    main()
