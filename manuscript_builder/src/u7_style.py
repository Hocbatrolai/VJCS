import sys; sys.dont_write_bytecode = True
r"""Style audit of the prose (Layers 1 and 2 of the writing rules of the project).

    python -I -B -X utf8 src/u6_style.py latex_main/main.tex [more files]

Reads rendered LaTeX (or Markdown) and reports: words and phrases that mark machine-made academic prose, formulaic
openers, boilerplate emphasis, stacked connectives at the start of consecutive sentences, the "not just X but Y"
pattern, em dashes in prose (the LaTeX range dash between numbers, as in 4--22, and hyphenated compounds are kept),
and sentences longer than the limit.  It also extracts the abstract and counts its words.
"""
import re
from pathlib import Path

BANNED_WORDS = ['delve', 'delves', 'delving', 'underscore', 'underscores', 'underscored', 'underscoring', 'intricate',
                'intricacies', 'tapestry', 'testament', 'pivotal', 'paramount', 'showcase', 'showcases', 'showcasing',
                'foster', 'fosters', 'fostering', 'leverage', 'leverages', 'leveraging', 'leveraged', 'realm', 'seamless',
                'seamlessly', 'groundbreaking', 'crucial', 'crucially', 'meticulous', 'meticulously', 'harness',
                'harnesses', 'harnessing', 'utilize', 'utilizes', 'utilizing', 'utilise', 'facilitate', 'facilitates',
                'bolster', 'bolsters', 'augment', 'augments', 'synergy', 'holistic', 'multifaceted', 'nuanced',
                'landscape', 'cutting-edge', 'revolutionize', 'revolutionizes', 'transformative', 'unprecedented',
                'noteworthy', 'commendable', 'invaluable', 'vibrant', 'plethora', 'myriad']
BANNED_PHRASES = ['paves the way', 'pave the way', 'paving the way', 'bridges the gap', 'bridge the gap',
                  'sheds light on', 'shed light on', 'shedding light', 'it is worth noting', 'it should be emphasized',
                  'it is important to note', 'extensive experiments', 'comprehensive experiments', 'a wide range of',
                  'to the best of our knowledge', 'for the first time', 'in recent years', 'with the rapid development',
                  'despite recent advances', 'plays a crucial role', 'plays a vital role', 'in order to',
                  'of paramount importance', 'opens new avenues', 'a crucial step', 'a pivotal step', 'in today',
                  'in conclusion,', 'furthermore,', 'moreover,', 'additionally,', 'importantly,', 'notably,',
                  'crucially,', 'interestingly,', 'not just', 'not only']
HEDGES = ['somewhat', 'relatively', 'fairly', 'to some extent', 'quite']
CONNECTIVES = ('Moreover', 'Furthermore', 'Additionally', 'In addition', 'Also,', 'Notably', 'Importantly')
XACML_IDS = r'only-one-applicable|one-and-only'
MAX_WORDS = 55            # a sentence above this length is reported for a look (formal statements excepted)
FORMAL = 'definition|theorem|lemma|proposition|corollary|abstract'


def prose_of_latex(tex):
    body = tex.split('\\begin{document}', 1)[-1].split('\\end{document}', 1)[0]
    body = body.split('\\bibliographystyle', 1)[0]
    body = re.sub(r'(?<!\\)%.*', '', body)
    # structure ends a sentence: floats, paragraphs, environments, headings and run-in heads
    body = re.sub(r'\\begin\{(table|figure|algorithm)\}.*?\\end\{\1\}', ' \u00b6 ', body, flags=re.S)
    body = re.sub(r'\\(?:section|subsection|subsubsection|paragraph|res|title|author|address|markboth)\*?\{([^{}]*)\}',
                  ' \u00b6 \\1 \u00b6 ', body)
    body = re.sub(r'\{\\(?:it|bf)\s+([^{}]*)\}', ' \u00b6 \\1 \u00b6 ', body)
    body = re.sub(r'\n\s*\n', ' \u00b6 ', body)
    body = re.sub(r'\\item(?:\[[^\]]*\])?|\\par\b|\\maketitle|\\keywords|\\catchline\{[^{}]*\}', ' \u00b6 ', body)
    for env in ('equation', 'equation*', 'algorithmic', 'tabular*', 'align', 'align*'):
        body = re.sub(r'\\begin\{' + re.escape(env) + r'\}.*?\\end\{' + re.escape(env) + r'\}', ' ', body, flags=re.S)
    body = re.sub(r'\\(?:begin|end)\{[^{}]*\}(?:\[[^\]]*\])?(?:\{[^{}]*\})?', ' \u00b6 ', body)
    body = re.sub(r'\$[^$]*\$', ' MATH ', body)
    body = re.sub(r'\\(?:label|ref|cite|url|includegraphics|Lean|texttt)\s*(?:\[[^\]]*\])?\{[^{}]*\}', ' X ', body)
    body = re.sub(r'\\[a-zA-Z]+\*?', ' ', body)
    body = body.replace('{', ' ').replace('}', ' ').replace('~', ' ')
    return body


def abstract_words(tex):
    m = re.search(r'\\begin\{abstract\}(.*?)\\keywords', tex, flags=re.S)
    if not m:
        return None, ''
    a = m.group(1)
    a = re.sub(r'\\[a-zA-Z]+\{([^{}]*)\}', r'\1', a)
    a = re.sub(r'\\[a-zA-Z]+', ' ', a).replace('\\%', '%').replace('~', ' ')
    words = [w for w in re.split(r'\s+', a.strip()) if re.search(r'[A-Za-z0-9]', w)]
    return len(words), a.strip()


def sentences(text):
    out = []
    for block in text.split('\u00b6'):
        block = re.sub(r'\s+', ' ', block)
        out += [x.strip() for x in re.split(r'(?<=[.!?])\s+(?=[A-Z(])', block) if x.strip()]
    return out


def audit(text, latex=True):
    if not latex:   # Markdown: table rules and code blocks are not prose
        text = re.sub(r'(?m)^\s*\|[\s:|-]+\|\s*$', '', text)
        text = re.sub(r'```.*?```', ' ', text, flags=re.S)
    # Markdown: blank lines, list items, table rows and headings end a sentence
    prose = prose_of_latex(text) if latex else re.sub(r'\n\s*\n|\n\s*(?:\d+\.|[-*]|#+|\|)\s', ' \u00b6 ', text)
    low = re.sub(XACML_IDS, ' ', prose.lower())
    found = []
    for w in BANNED_WORDS:
        for m in re.finditer(r'(?<![\w-])' + re.escape(w) + r'(?![\w-])', low):
            found.append(('word', w, low[max(0, m.start() - 40):m.end() + 40]))
    for ph in BANNED_PHRASES:
        for m in re.finditer(re.escape(ph), low):
            found.append(('phrase', ph, low[max(0, m.start() - 40):m.end() + 40]))
    for h in HEDGES:
        for m in re.finditer(r'(?<![\w-])' + re.escape(h) + r'(?![\w-])', low):
            found.append(('hedge', h, low[max(0, m.start() - 40):m.end() + 40]))
    # em dashes: '---' in LaTeX prose, U+2014 or U+2013 between words in any text
    raw = prose
    for m in re.finditer(r'---|\u2014', raw):
        found.append(('em dash', m.group(0), raw[max(0, m.start() - 40):m.end() + 40]))
    for m in re.finditer(r'(?<=[A-Za-z])\s*--\s*(?=[A-Za-z])', raw):
        found.append(('dash between words', '--', raw[max(0, m.start() - 40):m.end() + 40]))
    sents = sentences(prose)
    for a, b in zip(sents, sents[1:]):
        if a.startswith(CONNECTIVES) and b.startswith(CONNECTIVES):
            found.append(('stacked connectives', a[:30], b[:60]))
    informal = prose
    if latex:
        informal = re.sub(r'\\begin\{(' + FORMAL + r')\}.*?\\end\{\1\}', '\n\n', text, flags=re.S)
        informal = prose_of_latex(informal)
    long = [s for s in sentences(informal) if len(s.split()) > MAX_WORDS]
    return found, long


def main(argv):
    total = 0
    for f in argv:
        t = Path(f).read_text(encoding='utf-8', errors='replace')
        latex = f.endswith('.tex')
        found, long = audit(t, latex)
        total += len(found)
        print(f'{f}: {len(found)} findings, {len(long)} sentences above {MAX_WORDS} words')
        for x in found[:40]:
            print('   ', x[0], '|', x[1], '|', re.sub(r'\s+', ' ', x[2]))
        for s in long[:12]:
            print('    LONG', len(s.split()), '|', s[:160])
        if latex:
            n, _ = abstract_words(t)
            if n is not None:
                print('    abstract words:', n)
    return 1 if total else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
