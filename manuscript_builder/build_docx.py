import sys; sys.dont_write_bytecode = True
"""Build the Word version of the VJCS manuscript, VJCS_Paper1_Q1_Manuscript.docx.

The text comes from latex_main/main.tex, the source that build_latex.py fills
with the numbers of the result files of U1 to U5c (through u7_facts.py).
latex_main/main.aux gives the numbers of sections, equations, theorems,
figures, tables, algorithms, algorithm lines and citations, and
latex_main/main.bbl gives the reference list, so the two versions carry the
same text and the same numbers.

Styles, list numbering, page setup, headers, and footers are taken from the
journal's Word template, templates/word_ws_vjcs/ws-vjcs.docx.  The template's
sample text, OLE equations, toolbars, custom XML, and thumbnail are left out.
Equations are written as Office Math (OMML), and the figures are the 1200-dpi
PNG files in figures/.

After writing the file, the script:
  - checks the package: XML, relationships, content types, styles, numbering,
    image resolution, and metadata;
  - compares the numbers and the words of the Word text with those of the
    LaTeX PDF;
  - writes work/docx_build_summary.json.

Run from this folder:  python -I -B -X utf8 build_docx.py
"""
import hashlib
import io
import json
import re
import unicodedata
import zipfile
from collections import Counter
from difflib import SequenceMatcher
from pathlib import Path

import fitz
from lxml import etree
from PIL import Image, ImageFont

HERE = Path(__file__).resolve().parent
LATEX = HERE / 'latex_main'
FIGURES = HERE / 'figures'
TEMPLATE = HERE / 'templates' / 'word_ws_vjcs' / 'ws-vjcs.docx'
TEMPLATE_SHA256 = 'fd6f33bbf582c8d0b704d4c5aa28ea206fe2f40a1e208d6641aea0b685d9b0b3'
PDF = HERE / 'VJCS_Paper1_Q1_Manuscript.pdf'
OUT_DIR = HERE
OUT = OUT_DIR / 'VJCS_Paper1_Q1_Manuscript.docx'
SUMMARY = HERE / 'work' / 'docx_build_summary.json'

AUTHOR = 'Duc-Hieu Nguyen'
DOC_DATE = '2026-12-14T00:00:00Z'
ZIP_DATE = (2026, 12, 14, 0, 0, 0)
# names of writing tools and assistants that must not occur anywhere in the package
TOOL_NAMES = (b'claude', b'anthropic', b'chatgpt', b'openai', b'copilot', b'gemini', b'antigravity', b'codex',
              b'python-docx', b'docx4j', b'pandoc', b'academic-humanizer')
TEXT_TW = 7200                 # width of the text block in twips (5 in)
EMU_PER_TWIP = 635

W_NS = 'http://schemas.openxmlformats.org/wordprocessingml/2006/main'
M_NS = 'http://schemas.openxmlformats.org/officeDocument/2006/math'
R_NS = 'http://schemas.openxmlformats.org/officeDocument/2006/relationships'
PKG_REL = 'http://schemas.openxmlformats.org/package/2006/relationships'
OFF_REL = 'http://schemas.openxmlformats.org/officeDocument/2006/relationships'

THEOREMS = {'definition': 'Definition', 'lemma': 'Lemma', 'theorem': 'Theorem',
            'proposition': 'Proposition', 'corollary': 'Corollary', 'remark': 'Remark'}
LISTS = {'romanlist': 8, 'arabiclist': 10}          # numIds of the template
FLOATS = {'figure', 'table', 'algobox'}
DISPLAY = {'equation', 'equation*', 'romanlist', 'arabiclist'}

# Parts of the template that the manuscript keeps unchanged.
KEEP_PARTS = ['word/styles.xml', 'word/numbering.xml', 'word/fontTable.xml',
              'word/webSettings.xml', 'word/theme/theme1.xml', 'word/endnotes.xml',
              'word/header3.xml', 'word/footer1.xml', 'word/footer2.xml', 'word/footer3.xml']


class BuildError(RuntimeError):
    pass


def require(cond, msg):
    if not cond:
        raise BuildError(msg)


def esc(s):
    return s.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def esc_attr(s):
    return esc(s).replace('"', '&quot;')


# --------------------------------------------------------------------------
# Reading LaTeX
# --------------------------------------------------------------------------

def group_end(s, i):
    """s[i] is '{'; return the index just after the matching '}'."""
    require(s[i] == '{', 'expected { at: ' + s[i:i + 40])
    depth, j = 0, i
    while j < len(s):
        c = s[j]
        if c == '\\':
            j += 2
            continue
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
            if depth == 0:
                return j + 1
        j += 1
    raise BuildError('unbalanced group at: ' + s[i:i + 60])


def skip_ws(s, i):
    while i < len(s) and s[i] in ' \t\r\n':
        i += 1
    return i


def read_group(s, i):
    """Read the {...} argument that starts at or after s[i]; return (content, next index)."""
    i = skip_ws(s, i)
    j = group_end(s, i)
    return s[i + 1:j - 1], j


def read_opt(s, i):
    """Read an optional [...] argument; return (content or None, next index)."""
    k = skip_ws(s, i)
    if k < len(s) and s[k] == '[':
        depth, j = 0, k
        while j < len(s):
            if s[j] == '{':
                j = group_end(s, j)
                continue
            if s[j] == '[':
                depth += 1
            elif s[j] == ']':
                depth -= 1
                if depth == 0:
                    return s[k + 1:j], j + 1
            j += 1
    return None, i


def find_env_end(src, name, j):
    depth = 1
    for m in re.finditer(r'\\(begin|end)\{' + re.escape(name) + r'\}', src[j:]):
        depth += 1 if m.group(1) == 'begin' else -1
        if depth == 0:
            return j + m.start()
    raise BuildError('no \\end{%s}' % name)


def math_end(s, j):
    """Index of the $ that closes inline math opened before s[j]."""
    while True:
        k = s.index('$', j)
        if s[k - 1] != '\\':
            return k
        j = k + 1


def split_top(s, sep):
    """Split s at sep ('&' or the row end '\\\\') outside braces and math."""
    parts, depth, start, inmath, i = [], 0, 0, False, 0
    while i < len(s):
        c = s[i]
        if c == '\\':
            if sep == '\\\\' and s.startswith('\\\\', i) and depth == 0 and not inmath:
                parts.append(s[start:i])
                i += 2
                start = i
                continue
            i += 2
            continue
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
        elif c == '$':
            inmath = not inmath
        elif c == '&' and sep == '&' and depth == 0 and not inmath:
            parts.append(s[start:i])
            start = i + 1
        i += 1
    parts.append(s[start:])
    return parts


def read_aux():
    aux = (LATEX / 'main.aux').read_text(encoding='utf-8')
    labels, cites = {}, {}
    for m in re.finditer(r'\\newlabel\{([^}]*)\}\{', aux):
        content, _ = read_group(aux, m.end() - 1)
        num, _ = read_group(content, 0)
        labels[m.group(1)] = num
    for m in re.finditer(r'\\bibcite\{([^}]*)\}\{([^}]*)\}', aux):
        cites[m.group(1)] = int(m.group(2))
    return labels, cites


def read_bbl():
    bbl = (LATEX / 'main.bbl').read_text(encoding='utf-8')
    body = bbl.split('\\begin{thebibliography}', 1)[1]
    body = body.split('\\end{thebibliography}', 1)[0]
    _, k = read_group(body, 0)
    entries = []
    for chunk in re.split(r'\\bibitem', body[k:])[1:]:
        key, j = read_group(chunk, 0)
        entries.append((key, chunk[j:].strip()))
    return entries


def read_macros(pre):
    macros = {}
    for m in re.finditer(r'\\newcommand\{\\(\w+)\}\{', pre):
        macros[m.group(1)], _ = read_group(pre, m.end() - 1)
    return macros


# --------------------------------------------------------------------------
# Font metrics for column widths and caption lengths
# --------------------------------------------------------------------------

_FONTS = {}


def width_tw(text, size_pt, face='times'):
    """Advance width of text in twips, measured with the Windows fonts."""
    if face not in _FONTS:
        files = {'times': ('times.ttf', 0), 'timesbd': ('timesbd.ttf', 0), 'math': ('cambria.ttc', 1)}
        name, index = files[face]
        try:
            _FONTS[face] = ImageFont.truetype(str(Path('C:/Windows/Fonts') / name), 1000, index=index)
        except OSError:
            _FONTS[face] = None
    font = _FONTS[face]
    if font is None:
        return len(text) * size_pt * 0.5 * 20
    return font.getlength(text) * size_pt / 1000 * 20


# --------------------------------------------------------------------------
# Math to OMML
# --------------------------------------------------------------------------

MATH_SYMBOLS = {
    'alpha': 'α', 'beta': 'β', 'gamma': 'γ', 'delta': 'δ', 'epsilon': 'ϵ', 'varepsilon': 'ε',
    'zeta': 'ζ', 'eta': 'η', 'theta': 'θ', 'iota': 'ι', 'kappa': 'κ', 'lambda': 'λ', 'mu': 'μ',
    'nu': 'ν', 'xi': 'ξ', 'pi': 'π', 'rho': 'ρ', 'sigma': 'σ', 'tau': 'τ', 'upsilon': 'υ',
    'phi': 'ϕ', 'varphi': 'φ', 'chi': 'χ', 'psi': 'ψ', 'omega': 'ω',
    'Gamma': 'Γ', 'Delta': 'Δ', 'Theta': 'Θ', 'Lambda': 'Λ', 'Xi': 'Ξ', 'Pi': 'Π',
    'Sigma': 'Σ', 'Phi': 'Φ', 'Psi': 'Ψ', 'Omega': 'Ω',
    'in': '∈', 'notin': '∉', 'ni': '∋', 'le': '≤', 'leq': '≤', 'ge': '≥', 'geq': '≥',
    'neq': '≠', 'ne': '≠', 'oplus': '⊕', 'otimes': '⊗', 'mid': '∣', 'sqsubseteq': '⊑',
    'sqsupseteq': '⊒', 'sqsubset': '⊏', 'sqsupset': '⊐', 'sqcup': '⊔', 'sqcap': '⊓',
    'gets': '←', 'leftarrow': '←', 'rightarrow': '→', 'to': '→', 'mapsto': '↦',
    'Rightarrow': '⇒', 'Leftrightarrow': '⇔', 'infty': '∞', 'dots': '…', 'ldots': '…',
    'cdots': '⋯', 'cdot': '⋅', 'circ': '∘', 'cup': '∪', 'cap': '∩', 'setminus': '∖',
    'subseteq': '⊆', 'supseteq': '⊇', 'subset': '⊂', 'supset': '⊃', 'emptyset': '∅',
    'times': '×', 'pm': '±', 'equiv': '≡', 'approx': '≈', 'sim': '∼', 'lceil': '⌈',
    'rceil': '⌉', 'lfloor': '⌊', 'rfloor': '⌋', 'langle': '⟨', 'rangle': '⟩', 'int': '∫',
    'sum': '∑', 'prod': '∏', 'forall': '∀', 'exists': '∃', 'neg': '¬', 'land': '∧',
    'lor': '∨', 'wedge': '∧', 'vee': '∨', 'top': '⊤', 'bot': '⊥', 'prime': '′', 'ell': 'ℓ',
    '{': '{', '}': '}', '|': '‖', '#': '#', '%': '%', '&': '&', '_': '_',
    'varsigma': 'ς', 'bigwedge': '⋀', 'bigvee': '⋁', 'bigcup': '⋃', 'bigcap': '⋂',
}
MATH_ACCENTS = {'hat': '\u0302', 'widehat': '\u0302', 'bar': '\u0305', 'tilde': '\u0303', 'widetilde': '\u0303'}
NOT_SYMBOLS = {'sqsubseteq': '⋢', 'in': '∉', 'equiv': '≢', 'subseteq': '⊈', '=': '≠'}
MATH_FUNCS = {'log', 'ln', 'max', 'min', 'exp', 'lim', 'sup', 'inf', 'det', 'dim', 'ker',
              'arg', 'deg', 'gcd', 'Pr', 'sin', 'cos', 'tan'}
MATH_SPACES = {',': '\u2009', ':': '\u2005', ';': '\u2005', ' ': '\u2005',
               'quad': '\u2003', 'qquad': '\u2003\u2003', '!': ''}
MATH_FONTS = {'mathsf': 'sf', 'mathrm': 'up', 'mathit': 'mit', 'mathbb': 'bb',
              'mathtt': 'tt', 'mathcal': 'cal', 'mathbf': 'bf', 'operatorname': 'up'}
MATH_TEXT = {'text': (), 'mbox': (), 'textrm': (), 'textnormal': (), 'textsc': ('sc',),
             'textbf': ('b',), 'textit': ('i',), 'texttt': ('tt',), 'emph': ('i',)}
MATH_IGNORE = {'left', 'right', 'bigl', 'bigr', 'Bigl', 'Bigr', 'biggl', 'biggr', 'big',
               'Big', 'bigg', 'Bigg', 'displaystyle', 'textstyle', 'nonumber'}
MATH_CHARS = {'-': '−', '*': '∗', "'": '′'}
M_STYLES = {
    None: '', 'up': '<m:rPr><m:sty m:val="p"/></m:rPr>', 'mit': '<m:rPr><m:sty m:val="i"/></m:rPr>',
    'bf': '<m:rPr><m:sty m:val="b"/></m:rPr>',
    'sf': '<m:rPr><m:scr m:val="sans-serif"/><m:sty m:val="p"/></m:rPr>',
    'bb': '<m:rPr><m:scr m:val="double-struck"/><m:sty m:val="p"/></m:rPr>',
    'tt': '<m:rPr><m:scr m:val="monospace"/><m:sty m:val="p"/></m:rPr>',
    'cal': '<m:rPr><m:scr m:val="script"/><m:sty m:val="p"/></m:rPr>',
}
MATH_FONT_RPR = '<w:rPr><w:rFonts w:ascii="Cambria Math" w:hAnsi="Cambria Math"/></w:rPr>'


class MathParser:
    """A small parser for the subset of LaTeX math that the manuscript uses."""

    def __init__(self, src, ctx):
        self.s, self.i, self.ctx = src, 0, ctx

    def at(self, stops):
        return any(self.s.startswith(t, self.i) for t in stops)

    def sub(self, src):
        return MathParser(src, self.ctx).parse()

    def parse(self, stops=()):
        out = []
        s = self.s
        while self.i < len(s):
            if stops and self.at(stops):
                break
            c = s[self.i]
            if c.isspace():
                self.i += 1
            elif c == '{':
                end = group_end(s, self.i)
                out.append(('grp', self.sub(s[self.i + 1:end - 1])))
                self.i = end
            elif c == '}':
                raise BuildError('unbalanced } in math: ' + s)
            elif c in '_^':
                self.i += 1
                arg = self.arg()
                base = out.pop() if out else ('run', '', None)
                if c == '^' and base[0] == 'sub':
                    out.append(('subsup', base[1], base[2], arg))
                elif c == '_' and base[0] == 'sup':
                    out.append(('subsup', base[1], arg, base[2]))
                else:
                    out.append(('sub' if c == '_' else 'sup', base, arg))
            elif c == '\\':
                node = self.command()
                if node is not None:
                    out.append(node)
            else:
                out.append(('run', MATH_CHARS.get(c, c), None))
                self.i += 1
        return out

    def arg(self):
        s = self.s
        self.i = skip_ws(s, self.i)
        c = s[self.i]
        if c == '{':
            end = group_end(s, self.i)
            inner = self.sub(s[self.i + 1:end - 1])
            self.i = end
            return inner
        if c == '\\':
            node = self.command()
            return [node] if node is not None else []
        self.i += 1
        return [('run', MATH_CHARS.get(c, c), None)]

    def command(self):
        s = self.s
        m = re.compile(r'\\([A-Za-z]+|.)').match(s, self.i)
        name = m.group(1)
        self.i = m.end()
        if name in MATH_SYMBOLS:
            return ('run', MATH_SYMBOLS[name], None)
        if name in MATH_SPACES:
            return ('run', MATH_SPACES[name], None) if MATH_SPACES[name] else None
        if name in MATH_FUNCS:
            return ('fn', name)
        if name in MATH_FONTS:
            raw, self.i = read_group(s, self.i)
            if '\\' in raw or '$' in raw:
                return ('nor', self.ctx.plain_text(raw), ())
            return ('run', raw, MATH_FONTS[name])
        if name in MATH_TEXT:
            raw, self.i = read_group(s, self.i)
            text = self.ctx.plain_text(raw)
            if raw[:1].isspace():
                text = '\u00a0' + text
            if raw[-1:].isspace():
                text = text + '\u00a0'
            return ('nor', text, MATH_TEXT[name])
        if name in MATH_IGNORE:
            return None
        if name in MATH_ACCENTS:
            return ('acc', MATH_ACCENTS[name], self.arg())
        if name == 'sem':
            # \sem{x} of the preamble: the semantic brackets [[x]]
            return ('grp', [('run', '⟦', None)] + self.arg() + [('run', '⟧', None)])
        if name == 'not':
            m2 = re.compile(r'\s*(?:\\([A-Za-z]+)|(=))').match(s, self.i)
            self.i = m2.end()
            return ('run', NOT_SYMBOLS[m2.group(1) or m2.group(2)], None)
        if name == 'label':
            _, self.i = read_group(s, self.i)
            return None
        if name == 'begin':
            env, self.i = read_group(s, self.i)
            require(env == 'cases', 'math environment ' + env)
            rows = []
            while True:
                row = []
                while True:
                    row.append(self.parse(stops=('&', '\\\\', '\\end{cases}')))
                    if s.startswith('&', self.i):
                        self.i += 1
                        continue
                    break
                rows.append(row)
                if s.startswith('\\\\', self.i):
                    self.i += 2
                    continue
                require(s.startswith('\\end{cases}', self.i), 'cases not closed')
                self.i += len('\\end{cases}')
                break
            if rows and all(not cell for cell in rows[-1]):
                rows.pop()
            return ('cases', rows)
        raise BuildError('unknown math command \\' + name + ' in: ' + s)


def m_run(text, style=None, flags=()):
    if style == 'nor':
        return ('<m:r><m:rPr><m:nor/></m:rPr>' + rpr_xml(set(flags))
                + '<m:t xml:space="preserve">' + esc(text) + '</m:t></m:r>')
    return ('<m:r>' + M_STYLES[style] + MATH_FONT_RPR
            + '<m:t xml:space="preserve">' + esc(text) + '</m:t></m:r>')


def lead_char(n):
    k = n[0]
    if k == 'run':
        return n[1][:1]
    if k in ('nor', 'fn', 'acc'):
        return 'a'
    if k == 'grp':
        return lead_char(n[1][0]) if n[1] else ''
    if k in ('sub', 'sup', 'subsup'):
        return lead_char(n[1])
    return ''


def trail_char(n):
    k = n[0]
    if k == 'run':
        return n[1][-1:]
    if k in ('nor', 'fn', 'sub', 'sup', 'subsup', 'acc'):
        return 'a'
    if k == 'grp':
        return trail_char(n[1][-1]) if n[1] else ''
    return ''


def is_fn(n):
    return n[0] == 'fn' or (n[0] in ('sub', 'sup', 'subsup') and n[1][0] == 'fn')


NO_SPACE_AFTER_FN = set('([{⌈⌊⟨|‖,;.)]}\u2009\u2005\u2003')


def thin_space_between(a, b):
    """TeX puts a thin space between an operator name and an ordinary neighbour."""
    if is_fn(a):
        c = lead_char(b)
        return bool(c) and c not in NO_SPACE_AFTER_FN
    if is_fn(b):
        c = trail_char(a)
        return bool(c) and (c.isalnum() or c in ')]}′')
    return False


def merge_math(nodes):
    out = []
    for n in nodes:
        if n[0] == 'run' and out and out[-1][0] == 'run' and out[-1][2] == n[2]:
            out[-1] = ('run', out[-1][1] + n[1], n[2])
        else:
            out.append(n)
    return out


def ser(nodes):
    nodes = merge_math(nodes)
    out = []
    for k, n in enumerate(nodes):
        if k and thin_space_between(nodes[k - 1], n):
            out.append(m_run('\u2009'))
        out.append(ser_node(n))
    return ''.join(out)


def ser_node(n):
    k = n[0]
    if k == 'run':
        return m_run(n[1], n[2])
    if k == 'nor':
        return m_run(n[1], 'nor', n[2])
    if k == 'fn':
        return m_run(n[1], 'up')
    if k == 'grp':
        return ser(n[1])
    if k == 'sub':
        return '<m:sSub><m:e>%s</m:e><m:sub>%s</m:sub></m:sSub>' % (ser([n[1]]), ser(n[2]))
    if k == 'sup':
        return '<m:sSup><m:e>%s</m:e><m:sup>%s</m:sup></m:sSup>' % (ser([n[1]]), ser(n[2]))
    if k == 'subsup':
        return ('<m:sSubSup><m:e>%s</m:e><m:sub>%s</m:sub><m:sup>%s</m:sup></m:sSubSup>'
                % (ser([n[1]]), ser(n[2]), ser(n[3])))
    if k == 'acc':
        return ('<m:acc><m:accPr><m:chr m:val="%s"/></m:accPr><m:e>%s</m:e></m:acc>' % (n[1], ser(n[2])))
    if k == 'cases':
        ncol = max(len(r) for r in n[1])
        rows = []
        for row in n[1]:
            cells = []
            for j in range(ncol):
                cell = row[j] if j < len(row) else []
                if j > 0:
                    cell = [('run', '\u2003', None)] + cell
                cells.append('<m:e>%s</m:e>' % ser(cell))
            rows.append('<m:mr>%s</m:mr>' % ''.join(cells))
        mpr = ('<m:mPr><m:mcs><m:mc><m:mcPr><m:count m:val="%d"/><m:mcJc m:val="left"/>'
               '</m:mcPr></m:mc></m:mcs></m:mPr>' % ncol)
        return ('<m:d><m:dPr><m:begChr m:val="{"/><m:endChr m:val=""/></m:dPr><m:e><m:m>%s%s</m:m></m:e></m:d>'
                % (mpr, ''.join(rows)))
    raise BuildError('math node ' + k)


def math_plain(nodes):
    parts = []
    for n in nodes:
        k = n[0]
        if k in ('run', 'nor', 'fn'):
            parts.append(n[1])
        elif k == 'grp':
            parts.append(math_plain(n[1]))
        elif k in ('sub', 'sup'):
            parts.append(math_plain([n[1]]) + math_plain(n[2]))
        elif k == 'subsup':
            parts.append(math_plain([n[1]]) + math_plain(n[2]) + math_plain(n[3]))
        elif k == 'cases':
            parts.append(' '.join(math_plain(c) for r in n[1] for c in r))
        elif k == 'acc':
            parts.append(math_plain(n[2]))
    return ''.join(parts)


def math_width_tw(nodes, size_pt=10.0):
    """Rough width of a formula: glyphs of Cambria Math, scripts at 70%, spaces round operators."""
    total = 0.0
    for n in nodes:
        k = n[0]
        if k in ('run', 'nor', 'fn'):
            total += width_tw(n[1], size_pt, 'math')
            total += sum(size_pt * 20 * 0.5 for ch in n[1] if ch in '=≤≥≠∈∉⊑⊏⊔⊕∪∩←→↦≡<>+−∣×')
        elif k == 'grp':
            total += math_width_tw(n[1], size_pt)
        elif k in ('sub', 'sup'):
            total += math_width_tw([n[1]], size_pt) + math_width_tw(n[2], size_pt * 0.7)
        elif k == 'subsup':
            total += math_width_tw([n[1]], size_pt) + max(math_width_tw(n[2], size_pt * 0.7),
                                                          math_width_tw(n[3], size_pt * 0.7))
        elif k == 'cases':
            total += size_pt * 20 + max(sum(math_width_tw(c, size_pt) for c in r) for r in n[1])
        elif k == 'acc':
            total += math_width_tw(n[2], size_pt)
    return total


# --------------------------------------------------------------------------
# Runs and paragraphs
# --------------------------------------------------------------------------

def rpr_xml(flags, size=None, lang=None, rstyle=None):
    parts = []
    if rstyle:
        parts.append('<w:rStyle w:val="%s"/>' % rstyle)
    if 'tt' in flags:
        parts.append('<w:rFonts w:ascii="Courier New" w:hAnsi="Courier New" w:cs="Courier New"/>')
    if 'b' in flags:
        parts.append('<w:b/><w:bCs/>')
    if 'i' in flags:
        parts.append('<w:i/><w:iCs/>')
    if 'sc' in flags:
        parts.append('<w:smallCaps/>')
    if size:
        parts.append('<w:sz w:val="%d"/><w:szCs w:val="%d"/>' % (size, size))
    if 'sup' in flags:
        parts.append('<w:vertAlign w:val="superscript"/>')
    if lang:
        parts.append('<w:lang w:val="%s"/>' % lang)
    return '<w:rPr>%s</w:rPr>' % ''.join(parts) if parts else ''


def t_run(text, flags=(), size=None, lang=None):
    return ('<w:r>%s<w:t xml:space="preserve">%s</w:t></w:r>'
            % (rpr_xml(set(flags), size, lang), esc(text)))


TAB_RUN = '<w:r><w:tab/></w:r>'
BDR_ORDER = ('top', 'left', 'bottom', 'right', 'between')


def ppr_xml(p):
    parts = []
    if p.get('style'):
        parts.append('<w:pStyle w:val="%s"/>' % p['style'])
    if p.get('keepNext'):
        parts.append('<w:keepNext/>')
    if p.get('keepLines'):
        parts.append('<w:keepLines/>')
    if 'numId' in p:
        parts.append('<w:numPr><w:ilvl w:val="%d"/><w:numId w:val="%d"/></w:numPr>'
                     % (p.get('ilvl', 0), p['numId']))
    if p.get('bdr'):
        sides = sorted(p['bdr'].items(), key=lambda kv: BDR_ORDER.index(kv[0]))
        parts.append('<w:pBdr>%s</w:pBdr>' % ''.join(
            '<w:%s w:val="single" w:sz="%d" w:space="1" w:color="auto"/>' % (side, sz) for side, sz in sides))
    if p.get('tabs'):
        parts.append('<w:tabs>%s</w:tabs>' % ''.join(
            '<w:tab w:val="%s" w:pos="%d"/>' % tab for tab in p['tabs']))
    if p.get('spacing'):
        parts.append('<w:spacing %s/>' % ' '.join('w:%s="%s"' % kv for kv in p['spacing'].items()))
    if p.get('ind'):
        parts.append('<w:ind %s/>' % ' '.join('w:%s="%s"' % kv for kv in p['ind'].items()))
    if 'ctx' in p:
        parts.append('<w:contextualSpacing w:val="%s"/>' % p['ctx'])
    if p.get('jc'):
        parts.append('<w:jc w:val="%s"/>' % p['jc'])
    if p.get('sect'):
        parts.append(p['sect'])
    return '<w:pPr>%s</w:pPr>' % ''.join(parts)


def block_xml(b):
    if 'raw' in b:
        return b['raw']
    return '<w:p>%s%s</w:p>' % (ppr_xml(b), b.get('runs', ''))


def add_spacing(b, **kw):
    if 'raw' in b:
        return
    sp = dict(b.get('spacing', {}))
    sp.update({k: str(v) for k, v in kw.items()})
    b['spacing'] = sp


def tidy(pieces):
    """Merge text pieces, collapse spaces, and strip the ends of a paragraph."""
    out, prev_space = [], True
    for p in pieces:
        if p[0] == 't':
            t = re.sub(r' {2,}', ' ', p[1])
            if prev_space and t.startswith(' '):
                t = t[1:]
            if not t:
                continue
            if out and out[-1][0] == 't' and out[-1][2] == p[2]:
                out[-1] = ('t', out[-1][1] + t, p[2])
            else:
                out.append(('t', t, p[2]))
            prev_space = t.endswith(' ')
        else:
            out.append(p)
            prev_space = p[0] == 'br'
    while out and out[-1][0] == 't' and out[-1][1].endswith(' '):
        t = out[-1][1].rstrip(' ')
        if t:
            out[-1] = ('t', t, out[-1][2])
        else:
            out.pop()
    return out


def pieces_plain(pieces):
    return ''.join(p[1] if p[0] in ('t', 'link') else p[2] if p[0] == 'm' else ' ' for p in pieces)


# --------------------------------------------------------------------------
# Converter
# --------------------------------------------------------------------------

ACCENTS = {'"': '\u0308', "'": '\u0301', '`': '\u0300', '^': '\u0302', '~': '\u0303',
           '=': '\u0304', '.': '\u0307', 'u': '\u0306', 'v': '\u030c', 'H': '\u030b', 'c': '\u0327'}
SKIP0 = {'noindent', 'raggedright', 'centering', 'small', 'footnotesize', 'normalsize',
         'scriptsize', 'relax', 'protect', 'unskip', 'ignorespaces', 'smallskip', 'medskip',
         'bigskip', 'par', 'newblock', 'strut', 'allowbreak'}
SKIP1 = {'label', 'hspace', 'vspace', 'hspace*', 'vspace*', 'phantom', 'hphantom', 'vphantom'}
WORDS = {'ldots': '…', 'dots': '…', 'textendash': '–', 'textemdash': '—', 'S': '§', 'copyright': '©',
         'textunderscore': '_'}
FLAG_CMDS = {'textbf': 'b', 'textit': 'i', 'emph': 'em', 'textsc': 'sc', 'texttt': 'tt',
             'textsuperscript': 'sup', 'textrm': None, 'textup': None, 'mbox': None, 'textnormal': None}
DECLS = {'it': 'i', 'itshape': 'i', 'sl': 'i', 'em': 'em', 'bf': 'b', 'bfseries': 'b', 'sc': 'sc',
         'scshape': 'sc', 'tt': 'tt', 'ttfamily': 'tt', 'rm': 'rm', 'upshape': 'up', 'normalfont': 'rm'}
CMD_RE = re.compile(r'\\([A-Za-z]+\*?|.)')
BLANK_RE = re.compile(r'\n[ \t]*\n\s*')
SECTION_RE = re.compile(r'\\(section|subsection)(\*?)\s*\{')


def apply_flag(flags, flag):
    flags = set(flags)
    if flag == 'em':
        flags ^= {'i'}
    elif flag == 'rm':
        flags -= {'i', 'b', 'sc', 'tt'}
    elif flag == 'up':
        flags -= {'i'}
    elif flag:
        flags.add(flag)
    return flags


class Converter:
    def __init__(self):
        tex = (LATEX / 'main.tex').read_text(encoding='utf-8')
        self.pre, self.body = tex.split('\\begin{document}', 1)
        self.body = self.body.split('\\end{document}', 1)[0]
        self.labels, self.cites = read_aux()
        self.labels = {k: re.sub(r'\\ ', ' ', v) for k, v in self.labels.items()}
        self.bib = read_bbl()
        self.macros = read_macros(self.pre)
        self.macro_re = re.compile(r'\\(' + '|'.join(sorted(self.macros, key=len, reverse=True))
                                   + r')(?![A-Za-z])')
        self.counters = Counter()
        self.stats = Counter()
        self.appendix = False
        self.images = []          # (rId, media name, png path)
        self.links = []           # (rId, url)
        self.cited = []
        self.heading_numbers = []
        self.docpr = 0
        self.eq_widths = {}

    # ---- inline text -------------------------------------------------------

    def expand(self, s):
        for _ in range(10):
            # a group keeps an expansion apart from a following letter, as in \to\Vsix
            t = self.macro_re.sub(lambda m: '{' + self.macros[m.group(1)] + '}', s)
            if t == s:
                return t
            s = t
        raise BuildError('macro loop in ' + s)

    def parse_math(self, src):
        return MathParser(self.expand(src), self).parse()

    def math(self, src):
        nodes = self.parse_math(src)
        self.stats['inline_math'] += 1
        return ('m', ser(nodes), math_plain(nodes))

    def plain_text(self, s):
        return pieces_plain(tidy(self.inline_raw(s)))

    def cite(self, keys):
        ks = [k.strip() for k in keys.split(',')]
        self.cited.extend(ks)
        nums = sorted({self.cites[k] for k in ks})
        out, i = [], 0
        while i < len(nums):
            j = i
            while j + 1 < len(nums) and nums[j + 1] == nums[j] + 1:
                j += 1
            if j - i >= 2:
                out.append('%d–%d' % (nums[i], nums[j]))
            else:
                out.extend(str(v) for v in nums[i:j + 1])
            i = j + 1
        self.stats['citations'] += 1
        return ','.join(out)

    def inline_raw(self, s, flags=()):
        out = []
        self._conv(s, set(flags), out)
        return out

    def inline(self, s, flags=()):
        return tidy(self.inline_raw(s, flags))

    def _conv(self, s, flags, out):
        flags = set(flags)
        buf = []

        def flush():
            if buf:
                out.append(('t', ''.join(buf), frozenset(flags)))
                buf.clear()

        i, n = 0, len(s)
        while i < n:
            c = s[i]
            if c == '%':
                j = s.find('\n', i)
                i = n if j < 0 else j + 1
            elif c == '{':
                end = group_end(s, i)
                flush()
                self._conv(s[i + 1:end - 1], flags, out)
                i = end
            elif c == '}':
                raise BuildError('unbalanced } near: ' + s[max(0, i - 50):i + 10])
            elif c == '$':
                j = math_end(s, i + 1)
                flush()
                out.append(self.math(s[i + 1:j]))
                i = j + 1
            elif c == '~':
                buf.append('\u00a0')
                i += 1
            elif c.isspace():
                buf.append(' ')
                i = skip_ws(s, i)
            elif c == '-':
                if s.startswith('---', i):
                    buf.append('—')
                    i += 3
                elif s.startswith('--', i):
                    buf.append('–')
                    i += 2
                else:
                    buf.append('-')
                    i += 1
            elif c == "'":
                buf.append('’')
                i += 1
            elif c == '`':
                buf.append('‘')
                i += 1
            elif c == '\\':
                m = CMD_RE.match(s, i)
                name = m.group(1)
                i = m.end()
                word = name[0].isalpha()
                if name in DECLS:
                    flush()
                    flags = apply_flag(flags, DECLS[name])
                    i = skip_ws(s, i)
                elif name in FLAG_CMDS:
                    arg, i = read_group(s, i)
                    flush()
                    self._conv(arg, apply_flag(flags, FLAG_CMDS[name]), out)
                elif name == 'cite':
                    arg, i = read_group(s, i)
                    flush()
                    out.append(('t', self.cite(arg), frozenset(flags | {'sup'})))
                elif name == 'Lean':
                    # \Lean{name} of the preamble: a Lean identifier in typewriter type
                    arg, i = read_group(s, i)
                    flush()
                    self._conv(arg, apply_flag(flags, 'tt'), out)
                elif name == 'ref':
                    arg, i = read_group(s, i)
                    buf.append(self.labels[arg])
                elif name == 'url':
                    arg, i = read_group(s, i)
                    flush()
                    out.append(('link', arg, frozenset(flags)))
                elif name == 'Call':
                    a1, i = read_group(s, i)
                    a2, i = read_group(s, i)
                    flush()
                    out.append(('t', a1, frozenset(flags | {'sc'})))
                    out.append(('t', '(', frozenset(flags)))
                    self._conv(a2, flags, out)
                    out.append(('t', ')', frozenset(flags)))
                elif name == '\\':
                    flush()
                    out.append(('br',))
                    _, i = read_opt(s, i)
                    i = skip_ws(s, i)
                elif name == 'newline':
                    buf.append(' ')
                    i = skip_ws(s, i)
                elif name in SKIP1:
                    _, i = read_group(s, i)
                elif name in SKIP0:
                    i = skip_ws(s, i)
                elif name == 'parbox':
                    _, i = read_opt(s, i)
                    _, i = read_group(s, i)
                    arg, i = read_group(s, i)
                    flush()
                    self._conv(arg, flags, out)
                elif name in WORDS:
                    buf.append(WORDS[name])
                    if word:
                        i = skip_ws(s, i)
                elif name in ACCENTS and (not word or (i < n and s[i] == '{')):
                    if s[i] == '{':
                        arg, i = read_group(s, i)
                    else:
                        arg, i = s[i], i + 1
                    buf.append(unicodedata.normalize('NFC', arg + ACCENTS[name]))
                elif name in '%&#_${}':
                    buf.append(name)
                elif name == ' ':
                    buf.append(' ')
                elif name == ',':
                    buf.append('\u2009')
                elif name in ('/', '-'):
                    pass
                else:
                    raise BuildError('unknown text command \\%s near: %s' % (name, s[max(0, i - 60):i + 20]))
            else:
                buf.append(c)
                i += 1
        flush()

    def runs(self, pieces, size=None, lang=None):
        xml = []
        for p in pieces:
            if p[0] == 't':
                xml.append(t_run(p[1], p[2], size, lang))
            elif p[0] == 'm':
                xml.append('<m:oMath>%s</m:oMath>' % p[1])
            elif p[0] == 'br':
                xml.append('<w:r><w:br/></w:r>')
            elif p[0] == 'link':
                rid = 'rId%d' % (200 + len(self.links))
                self.links.append((rid, p[1]))
                xml.append('<w:hyperlink r:id="%s" w:history="1"><w:r>%s<w:t xml:space="preserve">%s</w:t></w:r></w:hyperlink>'
                           % (rid, rpr_xml(set(p[2]), size, lang, rstyle='Hyperlink'), esc(p[1])))
            else:
                raise BuildError('piece ' + p[0])
        return ''.join(xml)

    # ---- blocks ------------------------------------------------------------

    def split_blocks(self, src, cont='head'):
        """Split LaTeX into paragraphs, headings, and environments."""
        items, pending, buf = [], [], []
        i, n = 0, len(src)

        def has_text():
            return ''.join(buf).strip() != ''

        def flush():
            nonlocal cont
            text = ''.join(buf).strip()
            buf.clear()
            if text:
                items.append(('par', text, cont))
                cont = False
                return True
            return False

        def release():
            items.extend(pending)
            pending.clear()

        while i < n:
            if src.startswith('\\begin{', i):
                name, j = read_group(src, i + 6)
                opt, j = read_opt(src, j)
                end = find_env_end(src, name, j)
                item = ('env', name, opt, src[j:end])
                i = end + len('\\end{%s}' % name)
                if name in FLOATS:
                    (pending if has_text() else items).append(item)
                    continue
                flush()
                if name not in DISPLAY:
                    release()
                items.append(item)
                cont = True
                continue
            m = SECTION_RE.match(src, i)
            if m:
                flush()
                release()
                title, j = read_group(src, m.end() - 1)
                label = None
                k = skip_ws(src, j)
                if src.startswith('\\label{', k):
                    label, j = read_group(src, k + 6)
                items.append(('sec', m.group(1), m.group(2) == '*', title, label))
                cont = 'head'
                i = j
                continue
            if src.startswith('\\appendix', i):
                flush()
                release()
                items.append(('appendix',))
                i += len('\\appendix')
                continue
            if src.startswith('\\bibliographystyle', i):
                _, i = read_group(src, i + len('\\bibliographystyle'))
                continue
            if src.startswith('\\bibliography', i):
                flush()
                release()
                _, i = read_group(src, i + len('\\bibliography'))
                items.append(('bib',))
                continue
            m = BLANK_RE.match(src, i)
            if m:
                had = flush()
                release()
                if not had and cont is True:
                    cont = False
                i = m.end()
                continue
            buf.append(src[i])
            i += 1
        flush()
        release()
        return items

    def render(self, items, head=None):
        out = []
        for k, it in enumerate(items):
            kind = it[0]
            if kind == 'par':
                pieces = self.inline(it[1])
                if head is not None and k == 0:
                    pieces = head + pieces
                out.append({'style': 'Text' if it[2] else 'TextIndent', 'runs': self.runs(pieces)})
                self.stats['paragraphs'] += 1
            else:
                if head is not None and k == 0:
                    out.append({'style': 'Text', 'runs': self.runs(head)})
                if kind == 'sec':
                    out.append(self.heading(it))
                elif kind == 'appendix':
                    self.appendix = True
                elif kind == 'bib':
                    out.extend(self.references())
                elif kind == 'env':
                    out.extend(self.env(it))
        return out

    def env(self, it):
        _, name, opt, body = it
        if name in THEOREMS:
            return self.theorem(name, opt, body)
        if name == 'proof':
            return self.proof(body, opt)
        if name in ('equation', 'equation*'):
            return [self.equation(name, body)]
        if name in LISTS:
            return self.list_env(name, body)
        if name == 'figure':
            return self.figure(body)
        if name == 'table':
            return self.table(body)
        if name == 'algobox':
            return self.algorithm(body)
        raise BuildError('environment ' + name)

    def check_label(self, body, expected):
        m = re.search(r'\\label\{([^}]*)\}', body)
        if m:
            require(self.labels[m.group(1)] == expected,
                    'number of %s: Word %s, LaTeX %s' % (m.group(1), expected, self.labels[m.group(1)]))
            self.stats['labels_checked'] += 1

    def heading(self, it):
        _, level, star, title, label = it
        runs = self.runs(self.inline(title))
        self.stats['headings'] += 1
        if star:
            return {'style': 'Heading1', 'numId': 0, 'ind': {'left': 342, 'hanging': 342}, 'runs': runs}
        if self.appendix:
            self.counters['appendix'] += 1
            letter = chr(ord('A') + self.counters['appendix'] - 1)
            if label:
                require(self.labels[label] == 'Appendix ' + letter, 'appendix letter')
            self.heading_numbers.append(('Appendix', letter + '.'))
            return {'style': 'Appendix1', 'runs': runs}
        if level == 'section':
            self.counters['section'] += 1
            self.counters['subsection'] = 0
            num, style = str(self.counters['section']), 'Heading1'
        else:
            self.counters['subsection'] += 1
            num, style = '%d.%d' % (self.counters['section'], self.counters['subsection']), 'Heading2'
        if label:
            require(self.labels[label] == num, 'section number of ' + label)
            self.stats['labels_checked'] += 1
        self.heading_numbers.append((num + '.',))
        return {'style': style, 'runs': runs}

    def theorem(self, name, opt, body):
        self.counters[name] += 1
        num = self.counters[name]
        self.check_label(body, str(num))
        head = [('t', '%s %d' % (THEOREMS[name], num), frozenset({'b'}))]
        if opt:
            head += [('t', ' (', frozenset({'b'}))] + self.inline(opt, {'b'}) + [('t', ')', frozenset({'b'}))]
        head += [('t', '.', frozenset({'b'})), ('t', '\u00a0\u00a0', frozenset())]
        blocks = self.render(self.split_blocks(body), head=head)
        add_spacing(blocks[0], before=160)
        if blocks[-1].get('style') in ('Text', 'TextIndent'):
            add_spacing(blocks[-1], after=160)
        self.stats['theorem_like'] += 1
        return blocks

    def proof(self, body, opt=None):
        # \begin{proof}[Proof sketch] keeps its own heading
        name = pieces_plain(self.inline(opt)).strip() if opt else 'Proof'
        head = [('t', name + '.', frozenset({'b'})), ('t', '\u00a0\u00a0', frozenset())]
        blocks = self.render(self.split_blocks(body), head=head)
        add_spacing(blocks[0], before=240)
        last = blocks[-1]
        require(last.get('style') in ('Text', 'TextIndent'), 'proof ends with ' + str(last.get('style')))
        last['runs'] += TAB_RUN + t_run('□')
        last['tabs'] = [('right', TEXT_TW)]
        add_spacing(last, after=240)
        self.stats['proofs'] += 1
        return blocks

    def equation(self, name, body):
        nodes = self.parse_math(re.sub(r'\\label\{[^}]*\}', '', body).strip())
        omml = '<m:oMath>%s</m:oMath>' % ser(nodes)
        width = math_width_tw(nodes)
        self.stats['display_equations'] += 1
        if name == 'equation':
            self.counters['equation'] += 1
            num = self.counters['equation']
            self.check_label(body, str(num))
            self.eq_widths['(%d)' % num] = round(width / 20)
            if width / 2 > TEXT_TW / 2 - 700:
                return {'style': 'Equation', 'keepLines': True, 'tabs': [('clear', 3600)],
                        'runs': omml + TAB_RUN + t_run('(%d)' % num)}
            return {'style': 'Equation', 'keepLines': True, 'runs': TAB_RUN + omml + TAB_RUN + t_run('(%d)' % num)}
        self.eq_widths['unnumbered %d' % self.stats['display_equations']] = round(width / 20)
        return {'style': 'Equation', 'keepLines': True, 'jc': 'center', 'runs': omml}

    def list_env(self, name, body):
        parts = re.split(r'\\item\b', body)
        require(parts[0].strip() == '', 'text before the first \\item')
        out = []
        for part in parts[1:]:
            out.append({'style': 'ArabicList', 'numId': LISTS[name], 'ind': {'left': 453, 'hanging': 151},
                        'runs': self.runs(self.inline(part.strip()))})
            self.stats['list_items'] += 1
        return out

    def caption_block(self, style, prefix, pieces, lang=None):
        text = prefix + '\u00a0\u00a0' + pieces_plain(pieces)
        one_line = width_tw(text, 8) <= TEXT_TW - 200
        return {'style': style, 'jc': 'center' if one_line else 'both',
                'runs': t_run(prefix + '\u00a0\u00a0', (), None, lang) + self.runs(pieces, lang=lang)}

    def figure(self, body):
        self.counters['figure'] += 1
        num = self.counters['figure']
        self.check_label(body, str(num))
        m = re.search(r'\\includegraphics\[([^\]]*)\]\{([^}]*)\}', body)
        wm = re.search(r'width=([\d.]*)\\textwidth', m.group(1))
        frac = float(wm.group(1) or 1.0)
        png = FIGURES / (Path(m.group(2)).stem + '.png')
        require(png.exists(), 'missing ' + str(png))
        with Image.open(png) as im:
            px_w, px_h = im.size
        cx = int(TEXT_TW * frac * EMU_PER_TWIP)
        cy = int(cx * px_h / px_w)
        k = body.index('\\caption')
        cap, _ = read_group(body, k + len('\\caption'))
        pieces = self.inline(cap)
        rid = 'rId%d' % (100 + len(self.images))
        media = 'image%d.png' % (len(self.images) + 1)
        self.images.append((rid, media, png))
        self.docpr += 1
        alt = 'Fig. %d. %s' % (num, pieces_plain(pieces))
        drawing = (
            '<w:r><w:rPr><w:noProof/></w:rPr><w:drawing><wp:inline distT="0" distB="0" distL="0" distR="0">'
            '<wp:extent cx="%d" cy="%d"/><wp:effectExtent l="0" t="0" r="0" b="0"/>'
            '<wp:docPr id="%d" name="Figure %d" descr="%s"/>'
            '<wp:cNvGraphicFramePr><a:graphicFrameLocks xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" noChangeAspect="1"/></wp:cNvGraphicFramePr>'
            '<a:graphic xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main">'
            '<a:graphicData uri="http://schemas.openxmlformats.org/drawingml/2006/picture">'
            '<pic:pic xmlns:pic="http://schemas.openxmlformats.org/drawingml/2006/picture">'
            '<pic:nvPicPr><pic:cNvPr id="%d" name="%s"/><pic:cNvPicPr><a:picLocks noChangeAspect="1" noChangeArrowheads="1"/></pic:cNvPicPr></pic:nvPicPr>'
            '<pic:blipFill><a:blip r:embed="%s"/><a:stretch><a:fillRect/></a:stretch></pic:blipFill>'
            '<pic:spPr bwMode="auto"><a:xfrm><a:off x="0" y="0"/><a:ext cx="%d" cy="%d"/></a:xfrm>'
            '<a:prstGeom prst="rect"><a:avLst/></a:prstGeom><a:noFill/></pic:spPr>'
            '</pic:pic></a:graphicData></a:graphic></wp:inline></w:drawing></w:r>'
            % (cx, cy, self.docpr, num, esc_attr(alt), self.docpr, png.name, rid, cx, cy))
        self.stats['figures'] += 1
        return [{'style': 'Figure', 'keepNext': True,
                 'spacing': {'before': '240', 'after': '0', 'line': '240', 'lineRule': 'auto'}, 'runs': drawing},
                self.caption_block('FigureCaption', 'Fig. %d.' % num, pieces)]

    def table(self, body):
        self.counters['table'] += 1
        num = self.counters['table']
        k = body.index('\\tbl')
        cap, j = read_group(body, k + 4)
        inner, _ = read_group(body, j)
        self.check_label(cap, str(num))
        pieces = self.inline(cap)
        sep = re.search(r'\\setlength\{\\tabcolsep\}\{([\d.]+)pt\}', inner)
        mar = int(round(float(sep.group(1)) * 20)) if sep else 120
        b = inner.index('\\begin{tabular*}')
        _, j = read_group(inner, b + len('\\begin{tabular*}'))
        spec, j = read_group(inner, j)
        e = inner.index('\\end{tabular*}')
        rows_src = inner[j:e]
        # \noalign{\vskip Xpt} between body rows becomes X/2 pt of cell margin above and below
        gap = re.search(r'\\noalign\{\\vskip\s*([\d.]+)pt\}', rows_src)
        vmar = int(round(float(gap.group(1)) * 10)) if gap else 0
        aligns = []
        si = 0
        while si < len(spec):
            ch = spec[si]
            if ch == '@':
                _, si = read_group(spec, si + 1)
                continue
            if ch in 'lcr':
                aligns.append({'l': 'left', 'c': 'center', 'r': 'right'}[ch])
            elif ch in 'pLR':
                _, si = read_group(spec, si + 1)
                aligns.append('right' if ch == 'R' else 'left')
                continue
            si += 1
        ncol = len(aligns)
        rows, rules_after, top = [], {}, False
        for chunk in split_top(rows_src, '\\\\'):
            t = chunk.strip()
            om, t2 = read_opt(t, 0)
            if om is not None and t.startswith('['):
                t = t[t2:].strip()
            while t.startswith('\\noalign'):
                _, t2 = read_group(t, len('\\noalign'))
                t = t[t2:].strip()
            while True:
                m = re.match(r'\\(toprule|colrule|botrule|hline|midrule)\s*', t)
                if not m:
                    break
                if m.group(1) == 'toprule' or (m.group(1) == 'hline' and not rows):
                    top = True
                else:
                    rules_after[len(rows) - 1] = 'bot' if m.group(1) == 'botrule' else 'mid'
                t = t[m.end():].strip()
            if not t:
                continue
            cells = []
            for cell in split_top(t, '&'):
                c = cell.strip()
                span, align, parbox = 1, None, None
                mm = re.match(r'\\multicolumn\s*\{(\d+)\}\s*\{([^}]*)\}', c)
                if mm:
                    span = int(mm.group(1))
                    align = {'l': 'left', 'c': 'center', 'r': 'right'}[re.sub(r'[^lcr]', '', mm.group(2))[0]]
                    c, _ = read_group(c, mm.end())
                    c = c.strip()
                pm = re.match(r'\\parbox\s*(\[[^\]]*\])?\s*\{([\d.]*)\\textwidth\}', c)
                if pm:
                    parbox = TEXT_TW * float(pm.group(2) or 1.0)
                    c, _ = read_group(c, pm.end())
                    c = c.strip()
                cells.append({'pieces': self.inline(c), 'span': span, 'align': align, 'parbox': parbox})
            require(sum(x['span'] for x in cells) == ncol,
                    'table %d: row with %d columns, spec has %d' % (num, sum(x['span'] for x in cells), ncol))
            rows.append(cells)
        header_rows = min([r for r, kind in rules_after.items() if kind == 'mid'] or [-1]) + 1
        # Column widths from the natural widths of the cells.
        nat = [0.0] * ncol
        for row in rows:
            col = 0
            for cell in row:
                w = (cell['parbox'] if cell['parbox'] else width_tw(pieces_plain(cell['pieces']), 8) * 1.04 + 30)
                cell['need'] = w + 2 * mar
                if cell['span'] == 1:
                    nat[col] = max(nat[col], cell['need'])
                col += cell['span']
        for row in rows:
            col = 0
            for cell in row:
                if cell['span'] > 1:
                    have = sum(nat[col:col + cell['span']])
                    if cell['need'] > have:
                        for q in range(col, col + cell['span']):
                            nat[q] += (cell['need'] - have) / cell['span']
                col += cell['span']
        total = sum(nat)
        if total <= TEXT_TW:
            widths = [w + (TEXT_TW - total) / ncol for w in nat]
        else:
            widths = list(nat)
            over = total - TEXT_TW
            wrap = sorted(range(ncol), key=lambda q: -widths[q])
            for q in wrap:
                cut = min(over, widths[q] * 0.5)
                widths[q] -= cut
                over -= cut
                if over <= 0:
                    break
        widths = [int(w) for w in widths]
        widths[-1] += TEXT_TW - sum(widths)
        self.stats['tables'] += 1
        self.stats['table_rows'] += len(rows)
        trs = []
        for r, row in enumerate(rows):
            trpr = '<w:trPr><w:cantSplit/>%s<w:jc w:val="center"/></w:trPr>' % (
                '<w:tblHeader/>' if r < header_rows else '')
            tcs, col = [], 0
            for cell in row:
                w = sum(widths[col:col + cell['span']])
                borders = []
                if r == 0 and top:
                    borders.append('<w:top w:val="single" w:sz="6" w:space="0" w:color="auto"/>')
                if r in rules_after:
                    sz = 6 if rules_after[r] == 'bot' else 4
                    borders.append('<w:bottom w:val="single" w:sz="%d" w:space="0" w:color="auto"/>' % sz)
                tcpr = '<w:tcPr><w:tcW w:w="%d" w:type="dxa"/>%s%s<w:vAlign w:val="top"/></w:tcPr>' % (
                    w, '<w:gridSpan w:val="%d"/>' % cell['span'] if cell['span'] > 1 else '',
                    '<w:tcBorders>%s</w:tcBorders>' % ''.join(borders) if borders else '')
                align = cell['align'] or ('left' if cell['parbox'] else aligns[col])
                para = '<w:p>%s%s</w:p>' % (ppr_xml({'style': 'Table', 'ind': {'right': 0}, 'jc': align}),
                                           self.runs(cell['pieces']))
                tcs.append('<w:tc>%s%s</w:tc>' % (tcpr, para))
                col += cell['span']
            trs.append('<w:tr>%s%s</w:tr>' % (trpr, ''.join(tcs)))
        tblpr = ('<w:tblPr><w:tblW w:w="%d" w:type="dxa"/><w:jc w:val="center"/><w:tblLayout w:type="fixed"/>'
                 '<w:tblCellMar>%s<w:left w:w="%d" w:type="dxa"/>%s<w:right w:w="%d" w:type="dxa"/></w:tblCellMar>'
                 '<w:tblLook w:val="0000" w:firstRow="0" w:lastRow="0" w:firstColumn="0" w:lastColumn="0" '
                 'w:noHBand="0" w:noVBand="0"/></w:tblPr>'
                 % (TEXT_TW, '<w:top w:w="%d" w:type="dxa"/>' % vmar if vmar else '', mar,
                    '<w:bottom w:w="%d" w:type="dxa"/>' % vmar if vmar else '', mar))
        grid = '<w:tblGrid>%s</w:tblGrid>' % ''.join('<w:gridCol w:w="%d"/>' % w for w in widths)
        caption = self.caption_block('TableCaption', 'Table %d.' % num, pieces, lang='en-US')
        after = {'style': 'Text', 'spacing': {'before': '0', 'after': '0', 'line': '120', 'lineRule': 'exact'},
                 'runs': ''}
        return [caption, {'raw': '<w:tbl>%s%s%s</w:tbl>' % (tblpr, grid, ''.join(trs))}, after]

    def algorithm(self, body):
        self.counters['algorithm'] += 1
        num = self.counters['algorithm']
        self.check_label(body, str(num))
        k = body.index('\\caption')
        cap, _ = read_group(body, k + len('\\caption'))
        b = body.index('\\begin{algorithmic}')
        _, j = read_opt(body, b + len('\\begin{algorithmic}'))
        e = body.index('\\end{algorithmic}')
        src = body[j:e]
        out = [{'style': 'Text', 'keepNext': True, 'keepLines': True, 'jc': 'left',
                'bdr': {'top': 8, 'bottom': 4}, 'spacing': {'before': '240', 'after': '60'},
                'runs': t_run('Algorithm %d' % num, {'b'}) + t_run(' ') + self.runs(self.inline(cap))}]
        cmds = list(re.finditer(r'\\(Statex|State|Require|Ensure|EndFor|For|EndLoop|Loop|EndFunction|Function|EndIf|If|ElsIf|Else|EndWhile|While)\b', src))
        level, line = 0, 0
        step = 280
        for q, m in enumerate(cmds):
            name = m.group(1)
            stop = cmds[q + 1].start() if q + 1 < len(cmds) else len(src)
            rest = src[m.end():stop]
            pieces = []
            numbered = name not in ('Statex', 'Require', 'Ensure')
            if name in ('EndFor', 'EndLoop', 'EndFunction', 'EndIf', 'EndWhile', 'Else', 'ElsIf'):
                level -= 1
            if name in ('State', 'Statex'):
                pieces = self.inline(rest.strip())
            elif name in ('Require', 'Ensure'):
                pieces = [('t', name + ':', frozenset({'b'})), ('t', ' ', frozenset())] + self.inline(rest.strip())
            elif name in ('For', 'While', 'If', 'ElsIf'):
                arg, r2 = read_group(rest, 0)
                kw = {'For': ('for', 'do'), 'While': ('while', 'do'), 'If': ('if', 'then'),
                      'ElsIf': ('else if', 'then')}[name]
                pieces = ([('t', kw[0] + ' ', frozenset({'b'}))] + self.inline(arg)
                          + [('t', ' ' + kw[1], frozenset({'b'}))])
                tail = rest[r2:].strip()
                if tail:
                    pieces += [('t', ' ', frozenset())] + self.inline(tail)
            elif name == 'Function':
                fname, r2 = read_group(rest, 0)
                args, _ = read_group(rest, r2)
                pieces = ([('t', 'function ', frozenset({'b'})), ('t', fname, frozenset({'sc'})),
                           ('t', '(', frozenset())] + self.inline(args) + [('t', ')', frozenset())])
            elif name == 'Loop':
                pieces = [('t', 'loop', frozenset({'b'}))]
            elif name == 'Else':
                pieces = [('t', 'else', frozenset({'b'}))]
                tail = rest.strip()
                if tail.startswith('\\ '):
                    tail = tail[2:].strip()
                if tail:
                    pieces += [('t', ' ', frozenset())] + self.inline(tail)
            else:
                word = {'EndFor': 'end for', 'EndLoop': 'end loop', 'EndFunction': 'end function',
                        'EndIf': 'end if', 'EndWhile': 'end while'}[name]
                pieces = [('t', word, frozenset({'b'}))]
            if name in ('Require', 'Ensure'):
                left = 420
                runs = self.runs(tidy(pieces))
            else:
                left = 420 + step * level
                if numbered:
                    line += 1
                    for lab in re.findall(r'\\label\{([^}]*)\}', rest):
                        require(self.labels[lab] == str(line), 'algorithm %d: line of %s' % (num, lab))
                        self.stats['algorithm_line_labels_checked'] += 1
                    runs = TAB_RUN + t_run('%d:' % line, (), 16) + TAB_RUN + self.runs(tidy(pieces))
                else:
                    runs = TAB_RUN + self.runs(tidy(pieces)) if pieces else ''
            out.append({'style': 'Text', 'keepNext': True, 'keepLines': True, 'tabs': [('right', 300)],
                        'ind': {'left': left, 'hanging': left}, 'jc': 'left', 'runs': runs})
            if name in ('For', 'Loop', 'Function', 'If', 'While', 'Else', 'ElsIf'):
                level += 1
            self.stats['algorithm_lines'] += 1
        require(level == 0, 'algorithm %d: unbalanced blocks' % num)
        out[-1].pop('keepNext')
        out.append({'style': 'Text', 'bdr': {'top': 4}, 'ind': {'left': 0, 'firstLine': 0},
                    'spacing': {'before': '40', 'after': '200', 'line': '20', 'lineRule': 'exact'}, 'runs': ''})
        self.stats['algorithms'] += 1
        return out

    def references(self):
        out = [{'style': 'Heading1', 'numId': 0, 'ind': {'left': 342, 'hanging': 342},
                'runs': t_run('References')}]
        for k, (key, text) in enumerate(self.bib, 1):
            require(self.cites[key] == k, 'reference %s is %d in the aux file, %d in the bbl' % (key, self.cites[key], k))
            out.append({'style': 'Reference', 'runs': self.runs(self.inline(text))})
            self.stats['references'] += 1
        return out

    # ---- front matter --------------------------------------------------------

    def front(self, sect1):
        b = self.body

        def arg(cmd, start=0):
            k = b.index('\\' + cmd + '{', start)
            return read_group(b, k + len(cmd) + 1)

        title, _ = arg('title')
        author, _ = arg('author')
        address, _ = arg('address')
        pub1, j = arg('pub')
        pub2, _ = read_group(b, j)
        a0 = b.index('\\begin{abstract}') + len('\\begin{abstract}')
        abstract = b[a0:b.index('\\keywords', a0)]
        keywords, _ = arg('keywords')
        ccode, _ = arg('ccode')
        star = lambda s: s.replace('$^{*}$', '\\textsuperscript{*}')
        out = [
            {'style': 'ArticleTitle', 'runs': self.runs(self.inline(title))},
            {'style': 'Author', 'runs': self.runs(self.inline(star(author)))},
            {'style': 'Affiliation', 'runs': self.runs(self.inline(star(address)))},
            {'style': 'History', 'runs': self.runs(self.inline(pub1) + [('br',)] + self.inline(pub2))},
            {'style': 'Abstract', 'spacing': {'after': '0'}, 'runs': self.runs(self.inline(abstract))},
            {'style': 'Keywords', 'spacing': {'after': '240'},
             'runs': t_run('Keywords:', {'i'}) + t_run(' ') + self.runs(self.inline(keywords))},
            {'style': 'Keywords', 'spacing': {'before': '120'}, 'ctx': '1', 'sect': sect1,
             'runs': self.runs(self.inline(ccode))},
        ]
        self.stats['abstract_words'] = len(re.findall(r'\S+', pieces_plain(self.inline(abstract))))
        return out, title

    def running_heads(self):
        k = self.body.index('\\markboth')
        even, j = read_group(self.body, k + len('\\markboth'))
        odd, _ = read_group(self.body, j)
        return pieces_plain(self.inline(even)), pieces_plain(self.inline(odd))

    def build_body(self, sect1):
        front, title = self.front(sect1)
        start = self.body.index('\\section{')
        blocks = front + self.render(self.split_blocks(self.body[start:]))
        return blocks, title


# --------------------------------------------------------------------------
# Package
# --------------------------------------------------------------------------

def template_parts():
    require(hashlib.sha256(TEMPLATE.read_bytes()).hexdigest() == TEMPLATE_SHA256, 'the Word template changed')
    with zipfile.ZipFile(TEMPLATE) as z:
        return {n: z.read(n) for n in z.namelist()}


def strip_ns_decl(x):
    return re.sub(r' xmlns:\w+="[^"]+"', '', x)


def first_section(tdoc):
    root = etree.fromstring(tdoc)
    body = root.find('{%s}body' % W_NS)
    sects = [p.find('{%s}pPr/{%s}sectPr' % (W_NS, W_NS)) for p in body.findall('{%s}p' % W_NS)]
    sects = [s for s in sects if s is not None]
    require(len(sects) == 1, 'template: expected one section break in the body')
    final = body[-1]
    require(etree.QName(final).localname == 'sectPr', 'template: no final sectPr')
    return (strip_ns_decl(etree.tostring(sects[0], encoding='unicode')),
            strip_ns_decl(etree.tostring(final, encoding='unicode')))


def clean_settings(xml):
    root = etree.fromstring(xml)
    w14 = 'http://schemas.microsoft.com/office/word/2010/wordml'
    w15 = 'http://schemas.microsoft.com/office/word/2012/wordml'
    for tag in ('{%s}rsids' % W_NS, '{%s}documentProtection' % W_NS, '{%s}proofState' % W_NS,
                '{%s}savePreviewPicture' % W_NS, '{%s}docId' % w14, '{%s}docId' % w15,
                '{%s}attachedTemplate' % W_NS):
        for el in root.findall(tag):
            root.remove(el)
    anchor = root.find('{%s}doNotIncludeSubdocsInStats' % W_NS)
    require(anchor is not None, 'settings: no doNotIncludeSubdocsInStats')
    if root.find('{%s}doNotAutoCompressPictures' % W_NS) is None:
        anchor.addnext(etree.Element('{%s}doNotAutoCompressPictures' % W_NS))
    return etree.tostring(root, xml_declaration=True, encoding='UTF-8', standalone=True)


def clean_footnotes(xml):
    root = etree.fromstring(xml)
    for fn in root.findall('{%s}footnote' % W_NS):
        if int(fn.get('{%s}id' % W_NS)) > 0:
            root.remove(fn)
    return etree.tostring(root, xml_declaration=True, encoding='UTF-8', standalone=True)


RSID_ATTR = re.compile(rb' w:rsid[A-Za-z]*="[0-9A-Fa-f]*"')
RSID_ELEMENT = re.compile(rb'<w:rsid w:val="[0-9A-Fa-f]*"/>')


def scrub(data):
    """Drop the revision-save ids that the template carries from its own editing sessions."""
    return RSID_ELEMENT.sub(b'', RSID_ATTR.sub(b'', data))


def replace_once(xml, old, new):
    s = xml.decode('utf-8')
    require(s.count(old) == 1, 'expected one %r in a header' % old)
    return s.replace(old, new).encode('utf-8')


CT_MAIN = 'application/vnd.openxmlformats-officedocument.wordprocessingml.'
CONTENT_TYPES = {
    '/word/document.xml': CT_MAIN + 'document.main+xml',
    '/word/styles.xml': CT_MAIN + 'styles+xml',
    '/word/numbering.xml': CT_MAIN + 'numbering+xml',
    '/word/settings.xml': CT_MAIN + 'settings+xml',
    '/word/webSettings.xml': CT_MAIN + 'webSettings+xml',
    '/word/footnotes.xml': CT_MAIN + 'footnotes+xml',
    '/word/endnotes.xml': CT_MAIN + 'endnotes+xml',
    '/word/fontTable.xml': CT_MAIN + 'fontTable+xml',
    '/word/header1.xml': CT_MAIN + 'header+xml',
    '/word/header2.xml': CT_MAIN + 'header+xml',
    '/word/header3.xml': CT_MAIN + 'header+xml',
    '/word/footer1.xml': CT_MAIN + 'footer+xml',
    '/word/footer2.xml': CT_MAIN + 'footer+xml',
    '/word/footer3.xml': CT_MAIN + 'footer+xml',
    '/word/theme/theme1.xml': 'application/vnd.openxmlformats-officedocument.theme+xml',
    '/docProps/core.xml': 'application/vnd.openxmlformats-package.core-properties+xml',
    '/docProps/app.xml': 'application/vnd.openxmlformats-officedocument.extended-properties+xml',
}
DOC_RELS = [
    ('rId3', 'numbering', 'numbering.xml'), ('rId4', 'styles', 'styles.xml'),
    ('rId5', 'settings', 'settings.xml'), ('rId6', 'webSettings', 'webSettings.xml'),
    ('rId7', 'footnotes', 'footnotes.xml'), ('rId8', 'endnotes', 'endnotes.xml'),
    ('rId9', 'header', 'header1.xml'), ('rId10', 'header', 'header2.xml'),
    ('rId11', 'footer', 'footer1.xml'), ('rId12', 'footer', 'footer2.xml'),
    ('rId13', 'header', 'header3.xml'), ('rId14', 'footer', 'footer3.xml'),
    ('rId22', 'fontTable', 'fontTable.xml'), ('rId23', 'theme', 'theme/theme1.xml'),
]


def content_types_xml():
    parts = ['<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
             '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
             '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
             '<Default Extension="xml" ContentType="application/xml"/>'
             '<Default Extension="png" ContentType="image/png"/>']
    for name, ct in CONTENT_TYPES.items():
        parts.append('<Override PartName="%s" ContentType="%s"/>' % (name, ct))
    parts.append('</Types>')
    return ''.join(parts).encode('utf-8')


def package_rels_xml():
    return ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<Relationships xmlns="%s">'
            '<Relationship Id="rId1" Type="%s/officeDocument" Target="word/document.xml"/>'
            '<Relationship Id="rId2" Type="http://schemas.openxmlformats.org/package/2006/relationships/metadata/core-properties" Target="docProps/core.xml"/>'
            '<Relationship Id="rId3" Type="%s/extended-properties" Target="docProps/app.xml"/>'
            '</Relationships>' % (PKG_REL, OFF_REL, OFF_REL)).encode('utf-8')


def document_rels_xml(conv):
    rels = ['<Relationship Id="%s" Type="%s/%s" Target="%s"/>' % (rid, OFF_REL, kind, target)
            for rid, kind, target in DOC_RELS]
    rels += ['<Relationship Id="%s" Type="%s/image" Target="media/%s"/>' % (rid, OFF_REL, media)
             for rid, media, _ in conv.images]
    rels += ['<Relationship Id="%s" Type="%s/hyperlink" Target="%s" TargetMode="External"/>'
             % (rid, OFF_REL, esc_attr(url)) for rid, url in conv.links]
    return ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<Relationships xmlns="%s">%s</Relationships>'
            % (PKG_REL, ''.join(rels))).encode('utf-8')


def core_xml(title):
    return ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<cp:coreProperties xmlns:cp="http://schemas.openxmlformats.org/package/2006/metadata/core-properties" '
            'xmlns:dc="http://purl.org/dc/elements/1.1/" xmlns:dcterms="http://purl.org/dc/terms/" '
            'xmlns:dcmitype="http://purl.org/dc/dcmitype/" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance">'
            '<dc:title>%s</dc:title><dc:creator>%s</dc:creator><cp:lastModifiedBy>%s</cp:lastModifiedBy>'
            '<cp:revision>1</cp:revision><dc:language>en-US</dc:language>'
            '<dcterms:created xsi:type="dcterms:W3CDTF">%s</dcterms:created>'
            '<dcterms:modified xsi:type="dcterms:W3CDTF">%s</dcterms:modified>'
            '</cp:coreProperties>' % (esc(title), AUTHOR, AUTHOR, DOC_DATE, DOC_DATE)).encode('utf-8')


def app_xml():
    return ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n'
            '<Properties xmlns="http://schemas.openxmlformats.org/officeDocument/2006/extended-properties" '
            'xmlns:vt="http://schemas.openxmlformats.org/officeDocument/2006/docPropsVTypes">'
            '<Template>Normal.dotm</Template><DocSecurity>0</DocSecurity><ScaleCrop>false</ScaleCrop>'
            '<LinksUpToDate>false</LinksUpToDate><SharedDoc>false</SharedDoc>'
            '<HyperlinksChanged>false</HyperlinksChanged></Properties>').encode('utf-8')


def build():
    parts = template_parts()
    tdoc = parts['word/document.xml'].decode('utf-8')
    sect1, sect_final = first_section(parts['word/document.xml'])
    conv = Converter()
    blocks, title_src = conv.build_body(sect1)
    title = re.sub(r'\s+', ' ', conv.plain_text(title_src.replace('\\\\', ' '))).strip()
    root_open = tdoc[tdoc.index('<w:document'):tdoc.index('<w:body>')]
    document = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n' + root_open + '<w:body>'
                + ''.join(block_xml(b) for b in blocks) + sect_final + '</w:body></w:document>')
    even, odd = conv.running_heads()
    out = {
        '[Content_Types].xml': content_types_xml(),
        '_rels/.rels': package_rels_xml(),
        'docProps/core.xml': core_xml(title),
        'docProps/app.xml': app_xml(),
        'word/document.xml': document.encode('utf-8'),
        'word/_rels/document.xml.rels': document_rels_xml(conv),
        'word/settings.xml': clean_settings(parts['word/settings.xml']),
        'word/footnotes.xml': clean_footnotes(parts['word/footnotes.xml']),
        'word/header1.xml': replace_once(parts['word/header1.xml'], '<w:t>Authors’ Names</w:t>',
                                         '<w:t>%s</w:t>' % esc(even)),
        'word/header2.xml': replace_once(parts['word/header2.xml'],
                                         '<w:t>Instructions for Typing Manuscripts (Paper’s Title)</w:t>',
                                         '<w:t>%s</w:t>' % esc(odd)),
    }
    for name in KEEP_PARTS:
        out[name] = parts[name]
    for name in out:
        if name.startswith('word/') and name.endswith('.xml'):
            out[name] = scrub(out[name])
    for _, media, png in conv.images:
        out['word/media/' + media] = png.read_bytes()
    OUT_DIR.mkdir(exist_ok=True)
    SUMMARY.parent.mkdir(exist_ok=True)
    order = ['[Content_Types].xml', '_rels/.rels'] + sorted(k for k in out if k not in ('[Content_Types].xml', '_rels/.rels'))
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', zipfile.ZIP_DEFLATED) as z:
        for name in order:
            info = zipfile.ZipInfo(name, ZIP_DATE)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, out[name])
    OUT.write_bytes(buf.getvalue())
    return conv, title, even, odd


# --------------------------------------------------------------------------
# Checks
# --------------------------------------------------------------------------

NUM_RE = re.compile(r'\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d+(?:\.\d+)?')


ROMAN = [(1000, 'm'), (900, 'cm'), (500, 'd'), (400, 'cd'), (100, 'c'), (90, 'xc'), (50, 'l'),
         (40, 'xl'), (10, 'x'), (9, 'ix'), (5, 'v'), (4, 'iv'), (1, 'i')]


def fmt_number(n, fmt):
    if fmt == 'decimal':
        return str(n)
    if fmt in ('lowerRoman', 'upperRoman'):
        out = ''
        for v, r in ROMAN:
            while n >= v:
                out += r
                n -= v
        return out if fmt == 'lowerRoman' else out.upper()
    if fmt in ('lowerLetter', 'upperLetter'):
        c = chr(ord('a') + n - 1)
        return c if fmt == 'lowerLetter' else c.upper()
    raise BuildError('number format ' + fmt)


class Numbering:
    """Enough of Word's list numbering to reproduce the labels of this document."""

    def __init__(self, numbering_xml, styles_xml):
        nb, st = etree.fromstring(numbering_xml), etree.fromstring(styles_xml)
        w = lambda tag: '{%s}%s' % (W_NS, tag)
        self.abstract = {}
        for an in nb.findall(w('abstractNum')):
            levels = {}
            for lvl in an.findall(w('lvl')):
                levels[int(lvl.get(w('ilvl')))] = (
                    int(lvl.find(w('start')).get(w('val'))) if lvl.find(w('start')) is not None else 1,
                    lvl.find(w('numFmt')).get(w('val')), lvl.find(w('lvlText')).get(w('val')))
            self.abstract[an.get(w('abstractNumId'))] = levels
        self.nums = {n.get(w('numId')): n.find(w('abstractNumId')).get(w('val')) for n in nb.findall(w('num'))}
        self.style_num = {}
        for s in st.findall(w('style')):
            npr = s.find(w('pPr') + '/' + w('numPr'))
            if npr is not None and npr.find(w('numId')) is not None:
                ilvl = npr.find(w('ilvl'))
                self.style_num[s.get(w('styleId'))] = (npr.find(w('numId')).get(w('val')),
                                                       int(ilvl.get(w('val'))) if ilvl is not None else 0)
        self.counts = {}

    def label(self, p):
        w = lambda tag: '{%s}%s' % (W_NS, tag)
        ppr = p.find(w('pPr'))
        style = ppr.find(w('pStyle')).get(w('val')) if ppr is not None and ppr.find(w('pStyle')) is not None else None
        num_id, ilvl = self.style_num.get(style, (None, 0))
        npr = ppr.find(w('numPr')) if ppr is not None else None
        if npr is not None:
            if npr.find(w('numId')) is not None:
                num_id = npr.find(w('numId')).get(w('val'))
            if npr.find(w('ilvl')) is not None:
                ilvl = int(npr.find(w('ilvl')).get(w('val')))
        if not num_id or num_id == '0':
            return ''
        aid = self.nums[num_id]
        levels = self.abstract[aid]
        counts = self.counts.setdefault(aid, {})
        counts[ilvl] = counts.get(ilvl, levels[ilvl][0] - 1) + 1
        for deeper in [k for k in counts if k > ilvl]:
            del counts[deeper]
        text = levels[ilvl][2]
        for k in range(ilvl + 1):
            text = text.replace('%%%d' % (k + 1), fmt_number(counts.get(k, levels[k][0]), levels[k][1]))
        return text.strip() + ' '


def docx_paragraph_texts(document_xml, numbering_xml, styles_xml):
    """Paragraph texts as Word shows them: list labels included, scripts set apart by spaces."""
    root = etree.fromstring(document_xml)
    numbering = Numbering(numbering_xml, styles_xml)
    texts = []

    def walk(el, parts):
        q = etree.QName(el)
        if q.namespace == M_NS and q.localname in ('sub', 'sup'):
            parts.append(' ')
            for ch in el:
                walk(ch, parts)
            parts.append(' ')
            return
        if q.localname == 'r' and q.namespace == W_NS:
            va = el.find('{%s}rPr/{%s}vertAlign' % (W_NS, W_NS))
            if va is not None and va.get('{%s}val' % W_NS) == 'superscript':
                parts.append(' ')
                for ch in el:
                    walk(ch, parts)
                parts.append(' ')
                return
        if q.localname == 't' and q.namespace in (W_NS, M_NS):
            parts.append(el.text or '')
        elif q.localname in ('tab', 'br') and q.namespace == W_NS:
            parts.append(' ')
        for ch in el:
            walk(ch, parts)

    for p in root.iter('{%s}p' % W_NS):
        parts = [numbering.label(p)]
        for ch in p:
            if etree.QName(ch).localname != 'pPr':
                walk(ch, parts)
        texts.append(''.join(parts))
    return texts


def pdf_body_text():
    """Text of the LaTeX PDF inside the text block, without the figures' own text.

    Leaves out the slug line, the running heads and folios, the catchline of the
    first page, and the text inside the figures (DejaVu Sans), which the Word
    file holds as pictures.  A change of font size (a script) counts as a space.
    """
    doc = fitz.open(PDF)
    lines = []
    for pno, page in enumerate(doc):
        for block in page.get_text('dict')['blocks']:
            for line in block.get('lines', []):
                y0 = line['bbox'][1]
                if y0 < 160 or y0 > 730:
                    continue
                spans = [s for s in line['spans'] if 'DejaVu' not in s['font']]
                if not spans:
                    continue
                parts, prev = [], None
                for s in spans:
                    if prev is not None and abs(s['size'] - prev) > 1.2:
                        parts.append(' ')
                    parts.append(s['text'])
                    prev = s['size']
                text = ''.join(parts).replace('7\u2192', '\u21a6')
                if pno == 0 and ('Vietnam Journal of Computer Science' in text or 'World Scientific' in text):
                    continue
                lines.append(text)
    return lines


def join_hyphenated(lines, vocabulary):
    """Join a word broken at a line end with its rest, which may come a few lines later
    when a float caption sits in between; the joined word must occur in vocabulary."""
    lines = list(lines)
    for i, line in enumerate(lines):
        m = re.search(r'([A-Za-z]+)-\s*$', line)
        if not m:
            continue
        for j in range(i + 1, min(i + 9, len(lines))):
            n = re.match(r'\s*([A-Za-z]+)', lines[j])
            if n and (m.group(1) + n.group(1)).lower() in vocabulary:
                lines[i] = line[:m.start()] + m.group(1) + n.group(1)
                lines[j] = lines[j][n.end():]
                break
    return lines


def norm_words(text):
    text = unicodedata.normalize('NFKC', text)
    text = re.sub(r'(?<=[A-Za-z])-\s*\n\s*(?=[a-z])', '', text)
    text = re.sub(r'(?<=[A-Za-z])-(?=[A-Za-z])', '', text)
    return [w.lower() for w in re.findall(r'[A-Za-z]{2,}', text)]


def numbers(text):
    return Counter(NUM_RE.findall(unicodedata.normalize('NFKC', text).replace('\u2212', '-')))


def png_dpi(data):
    with Image.open(io.BytesIO(data)) as im:
        dpi = im.info.get('dpi', (0, 0))
    return min(dpi)


def verify(path=OUT):
    """Check the package and compare its text with the LaTeX PDF; return a dict of results."""
    res = {'file': path.name}
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        data = {n: z.read(n) for n in names}
    res['parts'] = len(names)
    require(not any(n.endswith('/') for n in names), 'folder entries in the zip')
    trees = {}
    for n in names:
        if n.endswith('.xml') or n.endswith('.rels'):
            trees[n] = etree.fromstring(data[n])
    # Content types.
    ct = trees['[Content_Types].xml']
    overrides = {e.get('PartName') for e in ct if etree.QName(e).localname == 'Override'}
    defaults = {e.get('Extension') for e in ct if etree.QName(e).localname == 'Default'}
    for n in names:
        if n == '[Content_Types].xml':
            continue
        require('/' + n in overrides or n.rsplit('.', 1)[-1] in defaults, 'no content type for ' + n)
    for o in overrides:
        require(o[1:] in names, 'content type for a missing part ' + o)
    # Relationships.
    rel_ids = {}
    for n in names:
        if not n.endswith('.rels'):
            continue
        base = n.replace('_rels/', '').replace('.rels', '')
        folder = base.rsplit('/', 1)[0] + '/' if '/' in base else ''
        ids = {}
        for rel in trees[n]:
            ids[rel.get('Id')] = rel.get('Target')
            if rel.get('TargetMode') != 'External':
                target = rel.get('Target')
                full = (folder + target) if not target.startswith('/') else target[1:]
                require(full in names, '%s: target %s missing' % (n, full))
        rel_ids[base] = ids
    doc = trees['word/document.xml']
    used = set()
    for el in doc.iter():
        for attr in ('{%s}id' % R_NS, '{%s}embed' % R_NS):
            if el.get(attr):
                used.add(el.get(attr))
    for rid in used:
        require(rid in rel_ids['word/document.xml'], 'document uses unknown ' + rid)
    # Styles and numbering.
    styles = {s.get('{%s}styleId' % W_NS) for s in trees['word/styles.xml'].iter('{%s}style' % W_NS)}
    style_use = Counter()
    for tag in ('pStyle', 'rStyle', 'tblStyle'):
        for el in doc.iter('{%s}%s' % (W_NS, tag)):
            v = el.get('{%s}val' % W_NS)
            require(v in styles, 'unknown style ' + v)
            style_use[v] += 1
    num_ids = {n.get('{%s}numId' % W_NS) for n in trees['word/numbering.xml'].iter('{%s}num' % W_NS)}
    for el in doc.iter('{%s}numId' % W_NS):
        v = el.get('{%s}val' % W_NS)
        require(v == '0' or v in num_ids, 'unknown numId ' + v)
    res['styles_used'] = dict(sorted(style_use.items()))
    # Images.
    dpis = {n: png_dpi(data[n]) for n in names if n.startswith('word/media/')}
    require(dpis and all(d >= 1199.5 for d in dpis.values()), 'image resolution below 1200 dpi: %s' % dpis)
    res['images'] = {n.split('/')[-1]: round(d, 1) for n, d in dpis.items()}
    # Metadata and tool names.
    core = trees['docProps/core.xml']
    dc = 'http://purl.org/dc/elements/1.1/'
    cp = 'http://schemas.openxmlformats.org/package/2006/metadata/core-properties'
    res['core'] = {'title': core.findtext('{%s}title' % dc), 'creator': core.findtext('{%s}creator' % dc),
                   'lastModifiedBy': core.findtext('{%s}lastModifiedBy' % cp)}
    require(res['core']['creator'] == AUTHOR and res['core']['lastModifiedBy'] == AUTHOR, 'docProps author')
    for n in names:
        low = data[n].lower()
        for name in TOOL_NAMES:
            require(name not in low, 'tool name %r in %s' % (name, n))
        for left in (b'rsid', b'rajesh', b'wspc.com', b'mathtype', b'instructions for typing'):
            require(left not in low, 'template leftover %r in %s' % (left, n))
    # Text against the LaTeX PDF.
    paras = docx_paragraph_texts(data['word/document.xml'], data['word/numbering.xml'], data['word/styles.xml'])
    docx_text = '\n'.join(paras)
    vocabulary = set(norm_words(docx_text))
    pdf_text = '\n'.join(join_hyphenated(pdf_body_text(), vocabulary))
    dn, pn = numbers(docx_text), numbers(pdf_text)
    res['numbers_docx'] = sum(dn.values())
    res['numbers_pdf'] = sum(pn.values())
    res['numbers_only_in_docx'] = dict(dn - pn)
    res['numbers_only_in_pdf'] = dict(pn - dn)
    dw, pw = norm_words(docx_text), norm_words(pdf_text)
    res['words_only_in_docx'] = dict(Counter(dw) - Counter(pw))
    res['words_only_in_pdf'] = dict(Counter(pw) - Counter(dw))
    sm = SequenceMatcher(None, dw, pw, autojunk=False)
    diffs = []
    for op, a0, a1, b0, b1 in sm.get_opcodes():
        if op != 'equal':
            diffs.append({'op': op, 'docx': ' '.join(dw[a0:a1])[:120], 'pdf': ' '.join(pw[b0:b1])[:120]})
    res['words_docx'] = len(dw)
    res['words_pdf'] = len(pw)
    res['word_ratio'] = round(sm.ratio(), 5)
    res['word_differences'] = diffs
    return res


def main():
    conv, title, even, odd = build()
    res = verify()
    summary = {
        'output': str(OUT.relative_to(HERE)).replace('\\', '/'),
        'title': title,
        'running_heads': {'even': even, 'odd': odd},
        'counts': dict(sorted(conv.stats.items())),
        'numbered': {k: v for k, v in sorted(conv.counters.items())},
        'equation_widths_pt': conv.eq_widths,
        'citations_unique': len(set(conv.cited)),
        'check': res,
    }
    SUMMARY.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding='utf-8')
    print('wrote', OUT.relative_to(HERE), '(%d bytes)' % OUT.stat().st_size)
    print('counts:', dict(sorted(conv.stats.items())))
    print('numbered:', dict(sorted(conv.counters.items())))
    print('equation widths (pt):', conv.eq_widths)
    print('numbers: docx %d, pdf %d; only in docx %s; only in pdf %s'
          % (res['numbers_docx'], res['numbers_pdf'], res['numbers_only_in_docx'], res['numbers_only_in_pdf']))
    print('words: docx %d, pdf %d, sequence ratio %.5f; only in docx %s; only in pdf %s'
          % (res['words_docx'], res['words_pdf'], res['word_ratio'], res['words_only_in_docx'],
             res['words_only_in_pdf']))
    problems = []
    if res['numbers_only_in_docx'] or res['numbers_only_in_pdf']:
        problems.append('numbers differ')
    if res['words_only_in_docx'] or res['words_only_in_pdf']:
        problems.append('words differ')
    if problems:
        print('PROBLEMS:', problems)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
