import sys; sys.dont_write_bytecode = True
r"""Builds the eight figures of the U6 manuscript from the result files of U1 to U5c.

    python -I -B -X utf8 build_figures.py            all figures
    python -I -B -X utf8 build_figures.py fig4_wan   one figure

Each figure is written as figures/<name>.pdf (vector, for LaTeX and Overleaf) and figures/<name>.png
(1200 dpi, for Word).  Every number is read through u7_facts; nothing is typed here.  Colour: the first
four slots of the validated categorical palette (blue, orange, aqua, yellow; adjacent-pair CVD
separation 11.8 and normal-vision separation 23.8 in OKLab x 100, light surface), always paired with a
marker, a line style or a hatch, so every figure stays readable in grey-scale print.  Texts use the ink
colours, never a series colour.  Metadata: Author and Creator are the corresponding author; no tool
string is written.
"""
import math
import struct
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import u7_facts as F                                         # noqa: E402

import matplotlib                                            # noqa: E402
matplotlib.use('Agg')
import matplotlib.pyplot as plt                              # noqa: E402
from matplotlib.lines import Line2D                          # noqa: E402
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Patch  # noqa: E402
from matplotlib.ticker import FuncFormatter, LogLocator, NullFormatter  # noqa: E402

OUT = HERE / 'figures'
DPI = 1200
WIDTH = 5.0                                                  # text width of ws-vjcs (inches)
AUTHOR = 'Duc-Hieu Nguyen'

BLUE, ORANGE, AQUA, YELLOW = '#257de0', '#f47230', '#00b894', '#f2a600'
INK, INK2, RULE, GRID = '#191919', '#5f5f5f', '#9a9a9a', '#e3e3e3'
BLUE_T, ORANGE_T, AQUA_T, YELLOW_T, GREY_T = '#dbe8f8', '#fde3d6', '#d2f1ea', '#fcefcf', '#efefef'

plt.rcParams.update({
    'font.family': 'DejaVu Sans', 'font.size': 6.8, 'axes.labelsize': 6.8, 'axes.titlesize': 6.8,
    'legend.fontsize': 6.1, 'xtick.labelsize': 6.1, 'ytick.labelsize': 6.1, 'axes.linewidth': 0.55,
    'axes.edgecolor': '#444444', 'axes.labelcolor': INK, 'text.color': INK, 'xtick.color': '#444444',
    'ytick.color': '#444444', 'xtick.major.width': 0.5, 'ytick.major.width': 0.5, 'xtick.minor.width': 0.4,
    'ytick.minor.width': 0.4, 'xtick.major.size': 2.4, 'ytick.major.size': 2.4, 'xtick.minor.size': 1.4,
    'ytick.minor.size': 1.4, 'grid.color': GRID, 'grid.linewidth': 0.45, 'lines.linewidth': 1.1,
    'lines.markersize': 3.6, 'axes.spines.top': False, 'axes.spines.right': False, 'legend.frameon': False,
    'legend.handlelength': 1.8, 'hatch.linewidth': 0.5, 'pdf.fonttype': 42, 'ps.fonttype': 42,
    'axes.titlepad': 3.0, 'axes.titleweight': 'bold', 'axes.axisbelow': True,
})


# ------------------------------------------------------------------ saving
def png_resolution(path, dpi=DPI):
    """PNG stores whole pixels per metre; write the count that reads back as at least 1200 dpi."""
    data = bytearray(path.read_bytes())
    i = data.index(b'pHYs') - 4
    ppm = math.ceil(dpi / 0.0254)
    body = b'pHYs' + struct.pack('>IIB', ppm, ppm, 1)
    data[i:i + 21] = struct.pack('>I', 9) + body + struct.pack('>I', zlib.crc32(body) & 0xffffffff)
    path.write_bytes(bytes(data))


def save(fig, name):
    OUT.mkdir(exist_ok=True)
    fig.savefig(OUT / f'{name}.pdf', metadata={'Title': name, 'Author': AUTHOR, 'Creator': AUTHOR,
                                               'Producer': AUTHOR, 'CreationDate': None, 'ModDate': None})
    fig.savefig(OUT / f'{name}.png', dpi=DPI, metadata={'Author': AUTHOR, 'Software': None})
    png_resolution(OUT / f'{name}.png')
    plt.close(fig)
    return name


def panel(ax, text):
    ax.set_title(text, loc='left', fontsize=6.8)


def grid_y(ax):
    ax.grid(axis='y', which='major')


def grid_x(ax):
    ax.grid(axis='x', which='major')


def fmt_plain(x, _pos=None):
    if x >= 1:
        return f'{x:,.0f}'
    return f'{x:g}'


# ------------------------------------------------------------------ Fig. 1: architecture (no data)
def box(ax, x, y, w, h, title, lines=(), fc=GREY_T, ec=RULE, title_size=6.3, body_size=5.75, lw=0.6, step=0.043):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.004,rounding_size=0.012', fc=fc, ec=ec, lw=lw,
                                transform=ax.transAxes, zorder=2))
    ax.text(x + w / 2, y + h - 0.014, title, ha='center', va='top', fontsize=title_size, fontweight='bold',
            transform=ax.transAxes, zorder=3)
    for i, ln in enumerate(lines):
        ax.text(x + w / 2, y + h - 0.062 - step * i, ln, ha='center', va='top', fontsize=body_size, color=INK,
                transform=ax.transAxes, zorder=3)


def arrow(ax, p, q, style='-|>', color=INK2, lw=0.7, ls='-', rad=0.0):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle=style, mutation_scale=6.5, color=color, lw=lw, ls=ls,
                                 connectionstyle=f'arc3,rad={rad}', transform=ax.transAxes, zorder=4,
                                 shrinkA=0.5, shrinkB=0.5))


def band(ax, y0, y1, title):
    ax.add_patch(FancyBboxPatch((0.006, y0), 0.988, y1 - y0, boxstyle='round,pad=0.002,rounding_size=0.014',
                                fc='white', ec=RULE, lw=0.6, ls=(0, (3, 2)), transform=ax.transAxes, zorder=1))
    ax.text(0.016, y1 - 0.012, title, fontsize=6.5, fontweight='bold', va='top', transform=ax.transAxes, zorder=3)


def fig1_architecture():
    fig = plt.figure(figsize=(WIDTH, 2.72))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    band(ax, 0.575, 0.992, 'Publisher: one signed epoch e at a time')
    box(ax, 0.018, 0.775, 0.225, 0.150, 'Policies', ['XACML 3.0, AWS IAM, Cedar'], fc=BLUE_T)
    box(ax, 0.018, 0.598, 0.225, 0.160, 'Bitemporal store', ['facts: valid time v,', 'recorded time t'], fc=YELLOW_T)
    box(ax, 0.268, 0.598, 0.225, 0.327, 'Compiler and index',
        ['ten combining folds', 'k-ary pages with salts', 'sealed headers: masks,', 'constraints, lifted masks',
         'two hasOb bits per slot'], fc=BLUE_T)
    box(ax, 0.518, 0.598, 0.225, 0.327, 'Signed manifest',
        ['Merkle root, key table', 'root page inlined', 'ob_mode, header mode (ii)', 'recorded-time watermark',
         'Ed25519 signature'], fc=BLUE_T)
    box(ax, 0.768, 0.598, 0.214, 0.327, 'Transparency log',
        ['RFC 9162 leaf per epoch', 'leaf index = e \u2212 e\u2080', 'witness cosignatures',
         '|trusted| + f < 2t'], fc=AQUA_T)
    arrow(ax, (0.245, 0.850), (0.266, 0.800))
    arrow(ax, (0.245, 0.678), (0.266, 0.722))
    arrow(ax, (0.495, 0.760), (0.516, 0.760))
    arrow(ax, (0.745, 0.760), (0.766, 0.760))
    band(ax, 0.012, 0.548, 'PEP: three deployment profiles, one verifier')
    box(ax, 0.018, 0.205, 0.312, 0.235, 'Profile V (verifiable)',
        ['untrusted prover builds a cut;', 'one-shot, lazy walk or HYB', 'with cached index levels'], fc=BLUE_T)
    box(ax, 0.344, 0.205, 0.312, 0.235, 'Profile P (store-private)',
        ['PEP walks the index itself;', 'pages through PIR, c queries,', 'every page padded to the largest'], fc=ORANGE_T)
    box(ax, 0.670, 0.205, 0.312, 0.235, 'Profile T (transparent)',
        ['manifest inclusion once per', 'epoch, consistency between', 'pinned checkpoints'], fc=AQUA_T)
    box(ax, 0.018, 0.030, 0.964, 0.130, 'Verifier (WIRE v2.2; Python, Java and Rust; trusted core proved in Lean 4)',
        ['decode pages, check links to the signed root, compute V(C) = {d}, walk the obligations, '
         'return the decision'], fc=GREY_T)
    for x in (0.174, 0.500, 0.826):
        arrow(ax, (x, 0.203), (x, 0.162))
    arrow(ax, (0.600, 0.596), (0.600, 0.442), ls=(0, (2, 1.5)))
    ax.text(0.612, 0.505, 'epoch e: pages, manifest, log evidence', fontsize=5.75, color=INK2, va='center',
            transform=ax.transAxes, zorder=3)
    return save(fig, 'fig1_architecture')


# ------------------------------------------------------------------ Fig. 2: header trap and fan-out
def fig2_trap_fanout():
    rows = []
    for r in F.trap_rows():
        if r['DUP']:
            rows.append((f"{F.nice(r['set'])} [{r['original']}→DUP]", r['DUP'] / r['requests'], 0.0))
        if r['PUD'] and r['set'] in ('kmarket-hier', 'itrust3'):
            rows.append((f"{F.nice(r['set'])} [{r['original']}→PUD]", r['PUD'] / r['requests'], 0.0))
    pp = F.get('iam', 'iam', 'per_policy', 'trie')
    F.claim(pp['naive_wrong_kinds'] == {'ImplicitDeny->NA': pp['naive_wrong']}, 'IAM single policies: naive gives NA for Deny')
    rows.append(('AWS IAM, one policy', pp['naive_wrong'] / pp['requests'], 0.0))
    idn = F.get('iam', 'iam', 'identities', 'trie_k16')
    rows.append(('AWS IAM, identities', idn['naive_wrong'] / idn['requests'], 0.0))
    bd = F.iam_boundary()
    F.claim(bd['naive_wrong_kinds']['ImplicitDeny->P'] == bd['naive_false_permits'], 'boundary false permits')
    rows.append(('AWS IAM + boundary', bd['naive_not_applicable'] / bd['requests'], bd['naive_false_permits'] / bd['requests']))
    F.claim(all(r['fixed'] == 0 for r in F.trap_rows()) and bd['mismatches'] == 0, 'repairs (i) and (ii) certify no wrong decision')

    fig, (a, b) = plt.subplots(1, 2, figsize=(WIDTH, 2.2), gridspec_kw={'width_ratios': [1.32, 1.0]})
    fig.subplots_adjust(left=0.235, right=0.985, bottom=0.17, top=0.9, wspace=0.42)
    ys = list(range(len(rows)))[::-1]
    for y, (lab, na, fp) in zip(ys, rows):
        a.barh(y, na * 100, height=0.62, color=BLUE, edgecolor='white', lw=0.6)
        if fp:
            a.barh(y, fp * 100, left=na * 100, height=0.62, color=ORANGE, edgecolor='white', lw=0.6, hatch='////')
    a.set_yticks(ys)
    a.set_yticklabels([r[0] for r in rows])
    a.set_xlabel('wrong certificates under naive headers (%)')
    a.set_xlim(0, 100)
    grid_x(a)
    a.legend(handles=[Patch(fc=BLUE, ec='white', label='false NotApplicable'),
                      Patch(fc=ORANGE, ec='white', hatch='////', label='false Permit (standard: Deny)')],
             loc='upper right', bbox_to_anchor=(1.03, 0.88), handlelength=1.4)
    a.text(98, ys[0] + 0.05, 'repairs (i) and (ii): none wrong', ha='right', va='center', fontsize=5.9, color=INK2)
    panel(a, '(a) the lifting trap')

    # (b) pages at k = 2 against k = 16
    xs, ys2, kinds = [], [], []
    for s in F.XACML13:
        if F.e2_pages(s, 16, 'OPT') > 0:
            xs.append(F.s1h_pages(s, 2))
            ys2.append(F.s1h_pages(s, 16))
            kinds.append('XACML')
    for grp in ('identities', 'bundles'):
        g = F.get('iam', 'iam', grp)
        xs.append(g['ablation_trie_k2']['mean_pages']['S1'])
        ys2.append(g['ablation_trie_k16']['mean_pages']['S1'])
        kinds.append('IAM')
    for s, c in F.get('iam', 'cedar', 'cases').items():
        if c['k2']['mean_pages']['S1'] > 0:
            xs.append(c['k2']['mean_pages']['S1'])
            ys2.append(c['k16']['mean_pages']['S1'])
            kinds.append('Cedar')
    F.claim(all(y <= x for x, y in zip(xs, ys2)), 'k = 16 never needs more pages than k = 2 (S1H / S1)')
    sty = {'XACML': (BLUE, 'o'), 'IAM': (ORANGE, 's'), 'Cedar': (AQUA, '^')}
    for kind in ('XACML', 'IAM', 'Cedar'):
        px = [x for x, k in zip(xs, kinds) if k == kind]
        py = [y for y, k in zip(ys2, kinds) if k == kind]
        b.scatter(px, py, s=13, color=sty[kind][0], marker=sty[kind][1], edgecolors='white', linewidths=0.5,
                  label=f'{kind} ({len(px)})', zorder=3)
    lo, hi = 1.0, max(xs) * 1.25
    b.plot([lo, hi], [lo, hi], color=RULE, lw=0.7, zorder=1)
    b.plot([lo, hi], [lo / 2, hi / 2], color=RULE, lw=0.7, ls=(0, (3, 2)), zorder=1)
    b.text(1.55, 1.75, 'equal', fontsize=5.8, color=INK2, rotation=38)
    b.text(1.62, 0.66, 'half', fontsize=5.8, color=INK2, rotation=38)
    b.set_xscale('log')
    b.set_yscale('log')
    b.set_xlim(lo, hi)
    b.set_ylim(lo / 2, hi)
    for ax_ in (b.xaxis, b.yaxis):
        ax_.set_major_formatter(FuncFormatter(fmt_plain))
        ax_.set_minor_formatter(NullFormatter())
    b.set_xlabel('mean pages, fan-out 2')
    b.set_ylabel('mean pages, fan-out 16')
    b.grid(which='major')
    b.legend(loc='upper left', handletextpad=0.3, borderaxespad=0.2)
    panel(b, '(b) pages per certificate')
    return save(fig, 'fig2_trap_fanout')


# ------------------------------------------------------------------ Fig. 3: distance to OPT and exactness
def fig3_opt_exact():
    sets = [s for s in F.XACML11 if F.e2_pages(s, 16, 'OPT') > 0]
    fig, (a, b) = plt.subplots(1, 2, figsize=(WIDTH, 2.38), sharey=True, gridspec_kw={'width_ratios': [1.3, 1.0]})
    fig.subplots_adjust(left=0.15, right=0.985, bottom=0.16, top=0.80, wspace=0.08)
    ys = list(range(len(sets)))[::-1]
    series = [('S1', BLUE, 'o', 0.22, lambda s: F.e2_pages(s, 16, 'S1')),
              ('S1D', ORANGE, 's', 0.0, lambda s: F.e2_pages(s, 16, 'S1D')),
              ('CERT*', AQUA, '^', -0.22, lambda s: F.e2_pages(s, 16, 'CERT*'))]
    for y in ys:
        a.axhline(y, color=GRID, lw=0.45, zorder=0)
    for lab, col, mk, dy, fn in series:
        vals = [100.0 * (fn(s) / F.e2_pages(s, 16, 'OPT') - 1) for s in sets]
        a.scatter(vals, [y + dy for y in ys], s=14, color=col, marker=mk, edgecolors='white', linewidths=0.5,
                  label=lab, zorder=3)
    lb = [100.0 * (F.e2_pages(s, 16, 'LB') / F.e2_pages(s, 16, 'OPT') - 1) for s in sets]
    a.scatter(lb, ys, s=30, color=INK2, marker='|', linewidths=1.1, label='LB', zorder=3)
    a.axvline(0, color=INK, lw=0.8, zorder=1)
    a.set_yticks(ys)
    a.set_yticklabels([F.nice(s) for s in sets])
    a.set_ylim(-0.7, len(sets) - 0.3)
    a.set_xlabel('mean pages relative to OPT (%), fan-out 16')
    grid_x(a)
    handles = [Line2D([], [], color=INK, lw=0.8, label='OPT')] + a.get_legend_handles_labels()[0]
    a.legend(handles=handles, loc='lower left', bbox_to_anchor=(-0.02, 1.0), ncol=5, columnspacing=0.9,
             handletextpad=0.3, borderaxespad=0.2)
    a.set_title('(a) provers and LB against OPT', loc='left', pad=16)

    tot = F.exactness_totals()
    for y, s in zip(ys, sets):
        x = F.e2(s, 16, 'exactness_on_S1_trace')
        ro = 100.0 * x['key_read_once'] / x['intermediate_and_final_cuts']
        bf = 100.0 * x['bag_free'] / x['intermediate_and_final_cuts']
        b.plot([ro, bf], [y, y], color=RULE, lw=1.1, zorder=1, solid_capstyle='butt')
        b.scatter([ro], [y], s=15, facecolors='white', edgecolors=BLUE, linewidths=0.9, marker='o', zorder=3,
                  label='key-read-once' if y == ys[0] else None)
        b.scatter([bf], [y], s=15, color=BLUE, marker='o', edgecolors='white', linewidths=0.5, zorder=3,
                  label='bag-free' if y == ys[0] else None)
    b.set_xlim(45, 102)
    b.set_xlabel('cuts proved exact (%), S1 traces')
    grid_x(b)
    b.legend(loc='lower left', bbox_to_anchor=(-0.02, 1.0), ncol=2, handletextpad=0.2, borderaxespad=0.2)
    F.claim(tot['bag_free'] > tot['read_once'], 'bag-free covers more cuts than key-read-once')
    b.set_title('(b) exact cuts (Theorem 2)', loc='left', pad=16)       # U7: the numbering of the manuscript
    return save(fig, 'fig3_opt_exact')


# ------------------------------------------------------------------ Fig. 4: WAN latency, Viet Nam to Hong Kong
def ecdf(ax, xs, color, ls, label, marker):
    xs = sorted(xs)
    m = len(xs)
    ys = [(i + 1) / m for i in range(m)]
    ax.step(xs, ys, where='post', color=color, ls=ls, lw=1.05, label=label)
    idx = [int(m * q) - 1 for q in (0.25, 0.5, 0.75)]
    ax.plot([xs[i] for i in idx], [ys[i] for i in idx], ls='none', marker=marker, color=color, ms=3.4,
            mec='white', mew=0.5)


def fig5_wan():
    store = 'xacml_itrust3_40'
    rtt = F.get('wan', 'wan', 'start', 'https_ping_rtt_ms', 'p50')
    fig, (a, b) = plt.subplots(1, 2, figsize=(WIDTH, 2.12), gridspec_kw={'width_ratios': [1.0, 1.0]})
    fig.subplots_adjust(left=0.09, right=0.985, bottom=0.18, top=0.9, wspace=0.28)
    for lab, col, ls, mk, name in (('B0-batch@k16', BLUE, '-', 'o', 'B0-batch'),
                                   ('S2@k16+root_inline', ORANGE, (0, (4, 1.5)), 's', 'S2, root inlined'),
                                   ('one-shot@k16+root_inline', AQUA, (0, (1.2, 1.2)), '^', 'one-shot'),
                                   ('HYB@k16+L2', YELLOW, (0, (5, 1.5, 1.2, 1.5)), 'D', 'HYB, L = 2')):
        ecdf(a, F.wan_requests(F.wan_cell(store, lab, 'keepalive', 'eager')), col, ls, name, mk)
    a.set_xscale('log')
    a.xaxis.set_major_formatter(FuncFormatter(fmt_plain))
    a.xaxis.set_minor_formatter(NullFormatter())
    a.set_xlabel(f'latency per request (ms), {F.nice(store)}, keep-alive')
    a.set_ylabel('share of requests')
    a.set_ylim(0, 1.02)
    a.grid(which='major')
    a.legend(loc='upper left', handlelength=2.2, borderaxespad=0.1)
    panel(a, '(a) per-request latency')

    xs, ys, labs = [], [], []
    for c in F.get('wan', 'e4', 'cells'):
        if c['tls'] != 'keepalive' or c['connect'] != 'eager':
            continue
        xs.append(c['round_trips_mean'])
        ys.append(c['latency']['mean_ms'])
        labs.append(c['strategy'])
    one = [(x, y) for x, y, l in zip(xs, ys, labs) if l in ('one-shot', 'HYB')]
    walk = [(x, y) for x, y, l in zip(xs, ys, labs) if l not in ('one-shot', 'HYB')]
    b.scatter([p[0] for p in walk], [p[1] for p in walk], s=9, color=BLUE, marker='o', edgecolors='white',
              linewidths=0.4, label='lazy and exhaustive walks', zorder=3)
    b.scatter([p[0] for p in one], [p[1] for p in one], s=11, color=ORANGE, marker='s', edgecolors='white',
              linewidths=0.4, label='one-shot and HYB', zorder=3)
    top = max(xs) * 1.05
    b.plot([0, top], [0, top * rtt], color=INK, lw=0.7, ls=(0, (3, 2)), zorder=2)
    b.text(top * 0.04, max(ys) * 0.82, f'dashed line: round trips × {rtt:.1f} ms', fontsize=5.9, color=INK2)
    b.set_xlabel('mean network round trips per request')
    b.set_ylabel('mean latency (ms)')
    b.set_xlim(0, top)
    b.set_ylim(0, max(ys) * 1.08)
    b.grid(which='major')
    b.legend(loc='upper left', borderaxespad=0.1)
    panel(b, '(b) latency follows round trips')
    return save(fig, 'fig5_wan')


# ------------------------------------------------------------------ Fig. 5: concurrency on two machines
def fig6_concurrency():
    fig, (a, b, c) = plt.subplots(1, 3, figsize=(WIDTH, 2.05), gridspec_kw={'width_ratios': [1.15, 1.0, 0.9]})
    fig.subplots_adjust(left=0.085, right=0.99, bottom=0.19, top=0.83, wspace=0.42)
    period = 1000
    for runs, sys_, col, ls, mk, lab in ((F.e6w_runs, 'cert-hier', BLUE, '-', 'o', 'Cert-Hier, laptop'),
                                         (F.e6w_runs, 'balana-swap', ORANGE, '-', 's', 'Balana (swap), laptop'),
                                         (F.e6l_runs, 'cert-hier', BLUE, (0, (3, 1.5)), 'o', 'Cert-Hier, cloud VM'),
                                         (F.e6l_runs, 'balana-swap', ORANGE, (0, (3, 1.5)), 's', 'Balana (swap), cloud VM')):
        rs = sorted(runs(sys_, period), key=lambda r: r['readers'])
        a.plot([r['readers'] for r in rs], [r['throughput_per_s'] / 1000 for r in rs], color=col, ls=ls, marker=mk,
               mfc=col if ls == '-' else 'white', mec=col, mew=0.7, ms=3.3, label=lab)
    a.set_xscale('log', base=2)
    a.set_yscale('log')
    a.xaxis.set_major_formatter(FuncFormatter(fmt_plain))
    a.yaxis.set_major_formatter(FuncFormatter(fmt_plain))
    a.yaxis.set_minor_formatter(NullFormatter())
    a.set_xlabel('reader threads')
    a.set_ylabel('throughput (thousand requests/s)')
    a.grid(which='major')
    fig.legend(*a.get_legend_handles_labels(), loc='upper center', bbox_to_anchor=(0.5, 1.0), ncol=4, columnspacing=0.9,
               handlelength=2.0)
    a.set_xticks([1, 2, 4, 8, 16, 32])
    a.xaxis.set_minor_formatter(NullFormatter())
    panel(a, '(a) throughput')

    rs = sorted(F.e6l_runs('cert-hier', period), key=lambda r: r['readers'])
    b.plot([r['readers'] for r in rs], [r['latency_us']['p50'] / 1000 for r in rs], color=BLUE, marker='o', ms=3.3,
           mec='white', mew=0.5, label='p50')
    b.plot([r['readers'] for r in rs], [r['latency_us']['p99'] / 1000 for r in rs], color=AQUA, ls=(0, (1.2, 1.2)),
           marker='^', ms=3.5, mec='white', mew=0.5, label='p99')
    b.set_xscale('log', base=2)
    b.set_yscale('log')
    b.xaxis.set_major_formatter(FuncFormatter(fmt_plain))
    b.yaxis.set_major_formatter(FuncFormatter(fmt_plain))
    b.yaxis.set_minor_formatter(NullFormatter())
    b.set_xticks([1, 2, 4, 8, 16, 32])
    b.xaxis.set_minor_formatter(NullFormatter())
    b.set_xlabel('reader threads')
    b.set_ylabel('Cert-Hier latency on the VM (ms)')
    b.grid(which='major')
    b.legend(loc='upper left', borderaxespad=0.1)
    panel(b, '(b) median and tail')

    sf = F.get('e6l', 'slice_fit')
    c.bar(range(len(sf)), [x['wait_share_of_thread_time'] * 100 for x in sf], width=0.62, color=BLUE,
          edgecolor='white', lw=0.6)
    c.set_xticks(range(len(sf)))
    c.set_xticklabels([str(x['readers']) for x in sf])
    c.set_ylim(0, 100)
    c.set_xlabel('reader threads')
    c.set_ylabel('time waiting for a CPU (%)')
    grid_y(c)
    panel(c, '(c) run queue')
    return save(fig, 'fig6_concurrency')


# ------------------------------------------------------------------ Fig. 6: bitemporal stores
def fig4_bitemporal():
    fig, (a, b) = plt.subplots(1, 2, figsize=(WIDTH, 2.0), gridspec_kw={'width_ratios': [1.45, 1.0]})
    fig.subplots_adjust(left=0.205, right=0.985, bottom=0.2, top=0.8, wspace=0.32)
    cfg = [('UCI, epoch 1 h', F.get('e7', 'uci', 'epochs', '1h')), ('UCI, epoch 1 day', F.get('e7', 'uci', 'epochs', '1d')),
           ('UCI, epoch 7 days', F.get('e7', 'uci', 'epochs', '7d')),
           ('IAMTrail, epoch 1 day', F.get('e7', 'iamtrail', 'epochs', '1d'))]
    ys = list(range(len(cfg)))[::-1]
    for y, (lab, e) in zip(ys, cfg):
        q = e['dirty_share_of_store_percent']
        a.plot([q['p50'], q['p99']], [y, y], color=RULE, lw=1.3, zorder=1, solid_capstyle='butt')
        a.scatter([q['p50']], [y], s=15, color=BLUE, marker='o', edgecolors='white', linewidths=0.5, zorder=3,
                  label='p50' if y == ys[0] else None)
        a.scatter([q['p90']], [y], s=13, color=ORANGE, marker='s', edgecolors='white', linewidths=0.5, zorder=3,
                  label='p90' if y == ys[0] else None)
        a.scatter([q['p99']], [y], s=15, color=AQUA, marker='^', edgecolors='white', linewidths=0.5, zorder=3,
                  label='p99' if y == ys[0] else None)
    a.set_xscale('log')
    a.xaxis.set_major_formatter(FuncFormatter(fmt_plain))
    a.xaxis.set_minor_formatter(NullFormatter())
    a.set_yticks(ys)
    a.set_yticklabels([c[0] for c in cfg])
    a.set_xlabel('pages rehashed per epoch (% of the store)')
    a.set_ylim(-0.6, len(cfg) - 0.4)
    grid_x(a)
    a.legend(loc='lower left', bbox_to_anchor=(-0.02, 1.0), ncol=3, columnspacing=0.7, handletextpad=0.2,
             borderaxespad=0.2)
    a.set_title('(a) dirty region of an epoch', loc='left', pad=15)

    r = F.get('e8', 'uci', 'reference', 'by_epoch', '1d', 'all')
    cert = F.get('e8', 'uci', 'certificates', 'audit_at_the_end')
    final_wrong = 100.0 * cert['final_store_differs_from_truth'] / r['queries']
    bars = [('online\nas-of', r['asof_online_differs_from_final_truth_percent'], BLUE, ''),
            ('one-axis\nsnapshot', r['one_axis_fresh_cache_differs_from_truth_percent'], ORANGE, '////'),
            ('bitemporal\nre-query', final_wrong, AQUA, '')]
    F.claim(r['asof_online_differs_from_final_truth_percent'] == r['one_axis_cache_differs_from_truth_percent'],
            'online, a one-axis store errs exactly as often as the bitemporal one')
    xs = list(range(len(bars)))
    for x, (lab, v, col, h) in zip(xs, bars):
        b.bar(x, v, width=0.58, color=col, edgecolor='white', lw=0.6, hatch=h)
        b.text(x, v + 0.25, f'{v:.2f}%', ha='center', va='bottom', fontsize=5.9, color=INK)
    b.set_xticks(xs)
    b.set_xticklabels([x[0] for x in bars])
    b.set_ylim(0, max(x[1] for x in bars) * 1.22)
    b.set_ylabel('off the final truth (%)')
    grid_y(b)
    b.set_title('(b) UCI, epoch 1 day', loc='left', pad=15)
    return save(fig, 'fig4_bitemporal')


# ------------------------------------------------------------------ Fig. 7: leakage and SimplePIR
def fig7_leakage_pir():
    fig, (a, b) = plt.subplots(1, 2, figsize=(WIDTH, 2.15), gridspec_kw={'width_ratios': [1.05, 1.0]})
    fig.subplots_adjust(left=0.135, right=0.985, bottom=0.18, top=0.80, wspace=0.42)
    ys = list(range(len(F.A1_STORES)))[::-1]
    for y in ys:
        a.axhline(y, color=GRID, lw=0.45, zorder=0)
    for y, s in zip(ys, F.A1_STORES):
        plain, padded = F.a1(s, 'plain'), F.a1(s, 'padded')
        a.plot([plain['I_decision_size_bits_plugin'], padded['I_decision_size_bits_plugin']], [y + 0.17, y],
               color=RULE, lw=0.9, zorder=1)
        a.scatter([plain['I_decision_size_bits_plugin']], [y + 0.17], s=14, color=ORANGE, marker='s', edgecolors='white',
                  linewidths=0.5, zorder=3, label='plain' if y == ys[0] else None)
        a.scatter([padded['I_decision_size_bits_plugin']], [y], s=15, color=BLUE, marker='o', edgecolors='white',
                  linewidths=0.5, zorder=3, label='padded' if y == ys[0] else None)
        a.scatter([padded['theorem2_bound_bits']], [y - 0.19], s=24, color=INK2, marker='|', linewidths=1.1, zorder=3,
                  label='bound log\u2082 m' if y == ys[0] else None)
        F.claim(padded['I_decision_size_bits_plugin'] <= padded['theorem2_bound_bits'] + 1e-9,
                f'measured information within the bound of Theorem 2 on {s}')
    a.set_yticks(ys)
    a.set_yticklabels([F.nice(s) for s in F.A1_STORES])
    a.set_ylim(-0.55, len(ys) - 0.5)
    a.set_xlabel('information on the decision in the size (bits)')
    a.set_xlim(-0.05, 2.05)
    grid_x(a)
    a.legend(loc='lower left', bbox_to_anchor=(-0.02, 1.0), ncol=3, columnspacing=0.8, handletextpad=0.2,
             borderaxespad=0.2)
    a.set_title('(a) size channel', loc='left', pad=15)

    tab = [t for t in F.get('pir4', 'table') if t.get('hint_mib')]
    F.claim(len(tab) == F.get('pir4', 'shapes_measured') == F.get('pir4', 'shapes_total'), 'every SimplePIR shape measured')
    xs = [t['record_bytes'] for t in tab]
    ys2 = [t['hint_mib'] for t in tab]
    ks = [t['id'].rsplit('@k', 1)[1] for t in tab]
    for kk, col, mk in (('2', ORANGE, 's'), ('16', BLUE, 'o')):
        b.scatter([x for x, k in zip(xs, ks) if k == kk], [y for y, k in zip(ys2, ks) if k == kk], s=13, color=col,
                  marker=mk, edgecolors='white', linewidths=0.5, label=f'fan-out {kk}', zorder=3)
    b.set_xscale('log')
    b.set_yscale('log')
    b.xaxis.set_major_formatter(FuncFormatter(fmt_plain))
    b.yaxis.set_major_formatter(FuncFormatter(fmt_plain))
    b.xaxis.set_minor_formatter(NullFormatter())
    b.yaxis.set_minor_formatter(NullFormatter())
    b.set_xlabel('largest page of the store (bytes)')
    b.set_ylabel('SimplePIR hint per epoch (MiB)')
    b.grid(which='major')
    b.legend(loc='upper left', borderaxespad=0.1)
    b.set_title('(b) Profile P, hint size', loc='left', pad=15)
    return save(fig, 'fig7_leakage_pir')


# ------------------------------------------------------------------ Fig. 8: complexity stress (Theorem 3)
def figS1_complexity():
    e3 = F.J('e3')
    vc = [r for r in e3['vertex_cover'] if 'edges' in r]
    es = e3['exact_stop']
    budget = e3['meta']['generic_solver_budget_seconds']
    fig, (a, b) = plt.subplots(1, 2, figsize=(WIDTH, 1.9))
    fig.subplots_adjust(left=0.1, right=0.985, bottom=0.2, top=0.9, wspace=0.32)
    done = [r for r in vc if r['generic_solver']['finished']]
    timed = [r for r in vc if not r['generic_solver']['finished']]
    a.scatter([r['edges'] for r in done], [r['generic_solver']['seconds'] for r in done], s=13, color=ORANGE, marker='s',
              edgecolors='white', linewidths=0.5, label='exact optimum, generic search', zorder=3)
    a.scatter([r['edges'] for r in timed], [budget for _ in timed], s=16, color=ORANGE, marker='x', linewidths=0.9,
              label=f'budget of {budget:.0f} s exhausted', zorder=3)
    a.scatter([r['edges'] for r in vc], [r['S1_seconds'] + r['shrink_seconds'] for r in vc], s=13, color=BLUE,
              marker='o', edgecolors='white', linewidths=0.5, label='S1 with greedy deletion', zorder=3)
    a.set_yscale('log')
    a.yaxis.set_major_locator(LogLocator(numticks=8))
    a.yaxis.set_major_formatter(FuncFormatter(fmt_plain))      # U7: plain decimals, no 4 pt exponents
    a.yaxis.set_minor_formatter(NullFormatter())
    a.set_xlabel('graph edges (Theorem 3(b) gadget)')
    a.set_ylabel('seconds')
    a.grid(which='major')
    a.legend(loc='center right', borderaxespad=0.1, handletextpad=0.3)
    panel(a, '(a) MIN-CERT')

    for form, col, mk, ls in (('one Condition', BLUE, 'o', '-'), ('tree of PO/DO/FA', AQUA, '^', (0, (3, 1.5)))):
        rs = [r for r in es if r['form'] == form and r['exact_test_seconds'] > 0]   # 0.0: below the timer resolution
        b.plot([r['variables'] for r in rs], [r['exact_test_seconds'] for r in rs], color=col, ls=ls,
               marker=mk, ms=3.3, mec='white', mew=0.5, label=f'exact test E(C), {"condition" if form == "one Condition" else "tree"}')
    rs = [r for r in es if r['form'] == 'one Condition']
    F.claim(all(r['abstract_test_seconds'] > 0 for r in rs), 'every abstract test time is above the timer resolution')
    b.plot([r['variables'] for r in rs], [r['abstract_test_seconds'] for r in rs], color=ORANGE,
           ls=(0, (1.2, 1.2)), marker='s', ms=3.2, mec='white', mew=0.5, label='abstract test V(C)')
    b.set_yscale('log')
    b.yaxis.set_major_formatter(FuncFormatter(fmt_plain))      # U7: plain decimals, no 4 pt exponents
    b.yaxis.set_minor_formatter(NullFormatter())
    b.set_xlabel('CNF variables (Theorem 3(a) gadget)')
    b.set_ylabel('seconds')
    b.grid(which='major')
    b.legend(loc='upper left', borderaxespad=0.1, handletextpad=0.3)
    panel(b, '(b) EXACT-STOP')
    return save(fig, 'figS1_complexity')


FIGURES = [fig1_architecture, fig2_trap_fanout, fig3_opt_exact, fig4_bitemporal, fig5_wan, fig6_concurrency,
           fig7_leakage_pir, figS1_complexity]
NAMES = [f.__name__ for f in FIGURES]


def main(argv):
    want = set(argv)
    made = []
    for f in FIGURES:
        if want and f.__name__ not in want:
            continue
        made.append(f())
    print('figures:', ', '.join(made))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
