import sys; sys.dont_write_bytecode = True
r"""Tables of the electronic supplementary material (ESM), generated from the result files of U1 to U5c.

Imported by build_latex.py when it renders source_esm/.  Every number comes from u7_facts; the names of the results
of the manuscript (Theorem 2, Lemma 6, ...) are read from latex_main/main.aux, so the ESM always quotes the numbering
of the manuscript it accompanies.
"""
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import u7_facts as F  # noqa: E402

n, word, pct, span = F.n, F.word, F.pct, F.span
KIND = {'thm': 'Theorem', 'lem': 'Lemma', 'prop': 'Proposition', 'cor': 'Corollary', 'def': 'Definition',
        'tab': 'Table', 'fig': 'Figure', 'sec': 'Section', 'alg': 'Algorithm', 'eq': 'Eq.'}
_AUX = {}


def aux_labels():
    if not _AUX:
        aux = (HERE / 'latex_main' / 'main.aux').read_text(encoding='utf-8', errors='replace')
        for m in re.finditer(r'\\newlabel\{([^}]*)\}\{\{([^}]*)\}', aux):
            _AUX[m.group(1)] = m.group(2)
    return _AUX


def paper(label):
    """'Theorem 2' for the label thm:exact of the manuscript."""
    num = aux_labels().get(label)
    if num is None:
        raise F.ClaimFailed(f'label {label} not in latex_main/main.aux')
    return f'{KIND[label.split(":")[0]]}~{num}'


def quotes(s):
    out, open_q = [], True
    for ch in s:
        if ch == '"':
            out.append('``' if open_q else "''")
            open_q = not open_q
        else:
            out.append(ch)
    return ''.join(out)


def tex(s):
    s = quotes(s)
    return (s.replace('\\', r'\textbackslash{}').replace('_', r'\_').replace('%', r'\%').replace('&', r'\&')
            .replace('#', r'\#').replace('{', r'\{').replace('}', r'\}').replace('~', r'\textasciitilde{}')
            .replace('\u2264', r'$\le$').replace('\u2265', r'$\ge$').replace('\u2192', r'$\to$'))


def table(label, caption, colspec, head, body, tabcolsep='3pt', place='!htbp'):
    out = [r'\begin{table}[' + place + ']', r'\tbl{' + caption + r'\label{' + label + '}}']
    out.append('{' + rf'\setlength{{\tabcolsep}}{{{tabcolsep}}}' + r'\begin{tabular*}{\textwidth}{@{\extracolsep{\fill}}'
               + colspec + r'@{}}\toprule')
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


# ------------------------------------------------------------------ S2: the Lean development
def tab_modules():
    mods = F.lean_modules()
    body = [[r'\texttt{CertHier.' + m + '}', n(lines), n(th)] for m, lines, th in mods]
    body.append(None)
    body.append([r'\textit{Total}', n(sum(m[1] for m in mods)), n(sum(m[2] for m in mods))])
    lean = F.J('lean')
    cap = (rf"The {n(len(mods))} theorem modules of the Lean~{lean['toolchain']['lean']} development (core library only, no "
           r'package in the Lake manifest). The module \texttt{CertHier.Obligations} holds definitions only.')
    return table('tab:modules', cap, 'lrr', [['Module', 'Lines', 'Theorems']], body)


def tab_axioms():
    rb = F.J('rebuild')                                    # U7: the complete kernel audit (every theorem declaration)
    sets = rb['axiom_sets_complete']
    body = [[r'\texttt{' + tex(k) + '}', n(v)] for k, v in sorted(sets.items(), key=lambda x: -x[1])]
    body.append(None)
    body.append([r'\textit{Total}', n(sum(sets.values()))])
    F.claim(sum(sets.values()) == rb['complete_audit_theorems'] == rb['theorem_declarations'], 'axiom sets cover every theorem')
    cap = (r'Axiom sets reported by \texttt{\#print axioms} for every theorem; no theorem depends on \texttt{sorryAx} or '
           r'on a declared axiom.')
    return table('tab:axioms', cap, 'lr', [['Axioms of the theorem', 'Theorems']], body)


GROUP_LABEL = {
    'Values and tables': None, 'Lemma 1': 'lem:folds', 'Lemma 2': 'lem:own', 'Lemma 3': 'lem:inv', 'Lemma 5': 'lem:nastrict',
    'Corollary 5.1': 'cor:trap', 'IAM permissions-boundary counterexample': None, 'Proposition 5.2': 'prop:refine',
    'Proposition 6': 'prop:collapse', 'Corollary 6.1': 'cor:iam', 'Lemma U2.1': 'lem:closure', 'Theorem 1': 'thm:sound',
    'Proposition 8': 'prop:mono', 'Theorem 4': 'thm:exact', 'Theorem 7': 'thm:obl', "Theorem 7'": 'prop:rulel',
    'Tier-identity law': 'prop:tier', 'HYB': 'prop:hyb', 'Lemma 4': 'lem:small', 'Theorem 3': 'thm:complexity',
    'Proposition 9': 'prop:lb', 'Theorem 2': 'thm:pad', 'Corollary 3 (paced queries)': 'cor:paced',
    'Corollary 4 (padding overhead)': 'cor:overhead', 'Proposition on epochs': 'prop:epoch',
    'End-to-end cryptographic binding': 'thm:binding'}


def tab_catalog():
    cat = F.J('lean')['catalog']
    groups = {}
    for c in cat:
        groups.setdefault(c['group'], []).append(c)
    F.claim(set(groups) == set(GROUP_LABEL), 'every catalogue group mapped to the manuscript')
    body = []
    for g, entries in groups.items():
        lab = GROUP_LABEL[g]
        where = paper(lab) if lab else ('values and tables' if g.startswith('Values') else 'IAM boundary instance')
        key = entries[0]['theorems'][0]
        th = sum(len(e['theorems']) for e in entries)
        module = key['file'].split('/')[-1]
        F.claim(module.endswith('.lean'), 'catalogue entries point to Lean files')
        body.append([where, tex(g), n(len(entries)), n(th), r'\Lean{' + tex(key['theorem']) + '}',
                     tex(module[:-len('.lean')]), n(key['line'])])
    cap = (r'Correspondence between the results of the manuscript and the groups of the Lean catalogue (named as in the '
           r'project files), with the number of catalogue entries and listed theorems and the first theorem of each group. '
           r'Module and line locate that theorem in the sources. Every group has scope \emph{complete}; '
           r'Table~\ref{tab:notmech} lists what stays outside the proofs.')
    return table('tab:catalog', cap, r'L{1.65cm}L{2.45cm}rrL{2.75cm}lr',
                 [['Manuscript', 'Catalogue group', 'Entries', 'Thms', 'First theorem', 'Module', 'Line']], body,
                 tabcolsep='2pt')


def tab_parity_lean():
    par = F.J('lean')['parity']
    u5c = F.J('lean')['u5c']['check']
    body = [[r'\multicolumn{3}{l}{\textit{Golden vectors of the Python reference}}']]
    body += [[r'\quad\texttt{' + tex(k) + '}', n(v['checks']), n(v['mismatches'])] for k, v in par['sections'].items()]
    body.append([r'\multicolumn{3}{l}{\textit{Reductions, tree program, padding, RFC 9162 trees, epoch trie}}'])
    body += [[r'\quad\texttt{' + tex(k) + '}', n(v['checks']), n(v['mismatches'])] for k, v in u5c['sections'].items()]
    body.append(None)
    body.append([r'\textit{Total}', n(par['total_checks'] + u5c['total_checks']),
                 n(par['total_mismatches'] + u5c['total_mismatches'])])
    F.claim(sum(v['checks'] for v in par['sections'].values()) == par['total_checks']
            and sum(v['checks'] for v in u5c['sections'].values()) == u5c['total_checks'], 'parity sections add up')
    cap = (r'Conformance of the executable compiled from the verified functions with the Python reference. Sections are '
           r'named as in the project files, which follow the numbering of the earlier theory notes (Table~\ref{tab:catalog} '
           r'gives the correspondence).')
    return table('tab:leanparity', cap, 'lrr', [['Section', 'Checks', 'Mismatches']], body)


FOUR_GROUPS = {'golden': 'Golden vectors', 'fixed': 'Fixed cases of E1', 'rule_L': 'Rule L', 'sets': 'XACML sets',
               'fa_exploit': 'First-applicable store, with and without the flag', 'pair': 'Stores with two-key atoms'}


def tab_fourway():
    g = F.J('four')['groups']
    F.claim(set(g) == set(FOUR_GROUPS), 'every four-way group named')
    body = []
    tot = acc = rej = 0
    for name, sub in g.items():
        c = sum(x['certificates'] for x in sub.values())
        a = sum(x['accepted'] for x in sub.values())
        r = sum(x['rejected'] for x in sub.values())
        codes = {}
        for x in sub.values():
            for k, v in x['reason_codes'].items():
                codes[k] = codes.get(k, 0) + v
        tot += c
        acc += a
        rej += r
        body.append([FOUR_GROUPS[name], n(c), n(a), n(r), ', '.join(f'{k}$\\times${n(v)}' for k, v in sorted(codes.items(), key=lambda z: int(z[0]))) or 'none'])
    F.claim(tot == F.J('four')['counts']['certificates'] and F.J('four')['disagreements_v21_count'] == 0, 'four-way groups add up')
    body.append(None)
    F.claim(acc + rej == tot, 'every certificate accepted or rejected')
    body.append([r'\textit{Total}', n(tot), n(acc), n(rej), r'disagreements: ' + n(F.J('four')['disagreements_v21_count'])])
    cap = (r'Certificates given to the Lean executable and to the Python, Java and Rust verifiers of WIRE~v2.1, and again to '
           r'those of WIRE~v2.2 with a Lean executable rebuilt from a copy of the sources; in both runs every implementation '
           r'printed the same verdict line, reason code included (codes as in Table~\ref{tab:codes}).')
    return table('tab:fourway', cap, r'L{2.6cm}rrrL{5.0cm}', [['Group', 'Certificates', 'Accepted', 'Rejected', 'Reason codes']],
                 body, tabcolsep='2pt')


def tab_notmech():
    items = F.J('lean')['not_mechanised']
    rfc = n(F.J('lean')['u5c']['check']['sections']['merkle_rfc9162']['checks'])
    mine = [
        ('two-key', 'A two-key atom with one key read keeps its static set in the checker, so a cut with such a half-read pair is sound but may be inexact; a sharper evaluator is not modeled.'),
        ('hardness', paper('thm:complexity') + ': the hardness of the source problems (satisfiability and its bounded-occurrence form, vertex cover on cubic graphs and its APX-hardness, the $\\exists\\forall$-3DNF problem) and the polynomial running time of the reductions are cited; part (b) is mechanized for the flat layout with the tests in the condition (the split layouts and the variant with the tests in the target are tested against brute force); the running time of the tree program and the $2^f\\cdot\\mathrm{poly}$ corollary are paper arguments.'),
        ('re-choosing', paper('lem:small') + ': the bound on the sizes of the bags is mechanized; the re-choice of the values that gives a witness of polynomial bit size is the paper argument of Section~\\ref{s1}.'),
        ('Hartley', 'Information theory: the entropy bound $\\log_2 m$ of ' + paper('thm:pad') + ', the data-processing step of pacing, and the expected overhead $(b-1)/\\ln b$ of padding.'),
        ('symbolic', 'Cryptography is symbolic: collision resistance with the four domain bytes, digest width, unforgeability and injective encodings of pages and manifests are hypotheses; Ed25519, the C2SP checkpoint notes and the bit-level iterative algorithms of RFC~9162 are not modeled (the iterative verifiers were compared with the recursive definitions on ' + rfc + ' cases).'),
        ('epoch', paper('prop:epoch') + ' is mechanized for a canonical full $k$-ary trie of fixed depth; the sparse trie and the validity intervals enter as leaf values, and the dirty region of the policy index follows from the same congruence of hashes.'),
        ('descriptions', 'The two descriptions of $E(C)$ (worlds, and the union of $V(C[\\rho])$ over completions) are not proved equivalent; the second is the definition used.'),
        ('layout', 'The fan-out-$k$ layout function of the compiler is not modeled; the theorems hold for every split layout.'),
        ('JSON', 'The JSON reader, SHA-256 and the port of the checker in the conformance executable are executable code, tested and not proved.'),
        ('wire format', 'The wire format itself (binary decoders, signature bytes, bundle layout): the Lean executable reads certificates at the level of canonical pages; transparency evidence is modeled at the level of hash trees.'),
    ]
    F.claim(len(mine) == len(items) and all(key.lower() in item.lower() for (key, _), item in zip(mine, items)),
            'the ESM list follows the recorded list item by item')
    body = [[n(i + 1), text] for i, (_, text) in enumerate(mine)]
    cap = r'What the Lean development does not prove, item by item as recorded with the catalogue.'
    return table('tab:notmech', cap, r'rL{11.9cm}', [['', 'Outside the proofs']], body)


# ------------------------------------------------------------------ S3: engines
D_EXTRA = [('D13', 'Balana', 'an obligation whose assignment evaluates to Indeterminate is returned without that assignment, '
            'and the decision stays Permit or Deny (Section 7.18 requires Indeterminate)'),
           ('D4-O', 'Balana', 'under deny-overrides policy combining, after a child with an Indeterminate target the engine '
            'returns a bare Deny; the obligations of a later child that denies are lost'),
           ('D8 one-sided', 'Balana', 'deviation D8 occurs under deny-overrides only; permit-overrides follows Appendix C.4 '
            '(a correction of the profile of the earlier version, which assumed the mirror case)'),
           ('AZ-FC', 'AuthzForce', 'at a vertex that combines rules by DO, PO, DUP or PUD and returns its overriding effect, '
            'the obligations of the first rule of that value that carries an expression for it (first carrier)'),
           ('AZ-TYPE', 'AuthzForce', 'Indeterminate{P} or Indeterminate{D} returned by the combining algorithm of a Policy or '
            'PolicySet whose target matches widens to Indeterminate{DP}')]


def tab_deviations():
    m1 = F.J('m1')['meta']['balana_deviations']
    F.claim(all(k.startswith('D') for k in m1) and all((e == 'AuthzForce') == k.startswith('AZ') for k, e, _ in D_EXTRA),
            'codes D are Balana, codes AZ AuthzForce')
    body = [[k, tex(v)] for k, v in m1.items()]
    body += [[k, tex(v)] for k, e, v in D_EXTRA]
    cap = (r'Behaviors of WSO2 Balana~1.2.29 and OW2 AuthzForce Core~21.0.1 that differ from XACML~3.0. D1--D12 were found '
           r'by reading the combining and matching classes of Balana and confirmed with probe policies; the last ' + F.values()['n_engine_behaviors'] + ' were '
           r'isolated by differential fuzzing with typed oracles and minimal policies (Table~\ref{tab:cases}). Codes '
           r'starting with D are behaviors of Balana, codes starting with AZ behaviors of AuthzForce.')
    return table('tab:deviations', cap, r'L{1.45cm}L{10.75cm}', [['Code', 'Behavior']], body)


CASE_PICK = [('az_', 'AZ-TYPE'), ('fc_', 'AZ-FC'), ('b4_', 'D4-O'), ('f5_rule_deny_do', 'D13'), ('f5_failopen_pud', 'D13 under PUD'),
             ('b8_', 'D8 one-sided')]


def fmt_out(x):
    if isinstance(x, list) and len(x) == 2 and isinstance(x[1], list):
        return f'{x[0]} ' + ('\\{' + ', '.join(tex(o) for o in x[1]) + '\\}' if x[1] else '\\{\\}')
    return str(x)


def tab_cases():
    tab = F.get('e1', 'cases', 'table')
    body = []
    for prefix, what in CASE_PICK:
        names = [k for k in tab if k.startswith(prefix)]
        F.claim(bool(names), f'fixed cases for {what}')
        hit = None
        for name in names:
            for row in tab[name]['rows']:
                if 'balana' not in row or 'authzforce' not in row:
                    continue
                std = [row['standard'], row['first']]
                if row['balana'] != row['balana_profile'] or row['authzforce'] != row['authzforce_profile']:
                    raise F.ClaimFailed(f'{name}: an engine differs from its profile')
                differs = (fmt_out(row['balana']) != fmt_out(std) if what.startswith(('D', 'b')) else
                           fmt_out(row['authzforce']) != fmt_out([row['standard'], row['fc']]) or
                           fmt_out(row['authzforce']) != fmt_out(std))
                if differs:
                    hit = (name, row)
                    break
            if hit:
                break
        F.claim(hit is not None, f'a fixed case shows {what}')
        name, row = hit
        body.append([what, r'\Lean{' + tex(name) + '}', fmt_out([row['standard'], row['first']]),
                     fmt_out(row['balana']), fmt_out(row['authzforce'])])
    cap = (r'Minimal reproductions: for each behavior, a fixed case of experiment E1 with the standard decision and '
           r'obligations (semantics first) and the answers of the two engines, which equal their profiles. Values: P, D, '
           r'NA, I (Indeterminate as the engines report it), ID, IP, IDP.')
    return table('tab:cases', cap, r'L{1.6cm}L{3.0cm}L{2.35cm}L{2.35cm}L{2.35cm}',
                 [['Behavior', 'Case', 'Standard', 'Balana', 'AuthzForce']], body, tabcolsep='2pt')


# ------------------------------------------------------------------ S4: wire format
def tab_codes():
    codes = [('0', 'OK'), ('1', 'R\\_PARSE'), ('2', 'R\\_OBMODE'), ('3', 'R\\_PAGE\\_PARSE'), ('4', 'R\\_PAGE\\_ORDER'),
             ('5', 'R\\_UNLINKED'), ('6', 'R\\_KIND'), ('7', 'R\\_KEY'), ('8', 'R\\_KEYPROOF'), ('9', 'R\\_UNSUPPORTED'),
             ('10', 'R\\_BAG'), ('11', 'R\\_ILLTYPED'), ('12', 'R\\_VALUE'), ('13', 'R\\_OB\\_CLAIM'), ('14', 'R\\_OB\\_OPEN'),
             ('15', 'R\\_OB\\_DIFF'), ('16', 'R\\_REQUEST'), ('20', 'R\\_BUNDLE\\_PARSE'), ('21', 'R\\_SIG'),
             ('22', 'R\\_MANIFEST'), ('23', 'R\\_TRANSPARENCY\\_MISSING'), ('24', 'R\\_CHECKPOINT'), ('25', 'R\\_WITNESS'),
             ('26', 'R\\_INCLUSION'), ('27', 'R\\_CONSISTENCY'), ('28', 'R\\_NO\\_EPOCH'), ('29', 'R\\_TRUST'),
             ('30', 'R\\_POSITION'), ('31', 'R\\_QUORUM')]
    half = (len(codes) + 1) // 2
    body = []
    for i in range(half):
        a = codes[i]
        b = codes[i + half] if i + half < len(codes) else ('', '')
        body.append([a[0], r'\texttt{' + a[1] + '}', b[0], r'\texttt{' + b[1] + '}' if b[1] else ''])
    cap = (r'Reason codes of the verifiers of the Cert-Hier Wire Format; codes 1--16 concern a certificate, 20--31 an epoch '
           r'bundle and the trust anchors. Rule 2.1-a refuses a first-applicable page without the flag \emph{ordered} with '
           r'code 3, or with code 22 when the page is the root page inlined in the manifest; rule 2.2-b refuses a manifest '
           r'that is not the leaf of its epoch with code 30, and rule 2.2-a refuses trust anchors with code 31.')
    return table('tab:codes', cap, 'rlrl', [['Code', 'Name', 'Code', 'Name']], body)


# ------------------------------------------------------------------ S5: complete result tables
def tab_e2():
    body = []
    for s in F.XACML13:
        m16, m2 = F.e2(s, 16, 'mean_pages'), F.e2(s, 2, 'mean_pages')
        body.append([F.nice(s), n(F.e2(s, 16, 'requests')), n(m16['B0'], 2), n(m16['S1'], 2), n(m16['S1D'], 2),
                     n(F.s1h_pages(s, 16), 2), n(m16['CERT*'], 2), n(m16['OPT'], 2), n(m16['LB'], 2), n(m2['OPT'], 2),
                     n(F.e2(s, 16, 'mean_padded_bytes')['S1'])])
    cap = (r'Experiment E2: mean pages per certificate at fan-out 16 for the exhaustive baseline B0, the provers and the '
           r'optimum, with the lower bound LB, the optimum at fan-out 2, and the mean padded bytes of S1 at fan-out 16 '
           r'(power-of-two page count, pages padded to $B_{\max}$). S1H is measured on the second half of the requests.')
    return table('tab:e2', cap, 'lrrrrrrrrrr', [['Set', 'Req.', 'B0', 'S1', 'S1D', 'S1H', 'CERT$^*$', 'OPT', 'LB', 'OPT$_2$', 'Bytes']],
                 body, tabcolsep='2pt')


def tab_workloads():
    w = F.get('wl', 'w1_vs_w2')
    body = []
    for s in F.XACML13:
        x = w[s]['16']
        row = [F.nice(s)]
        for wl in ('W1', 'W2', 'W3'):
            mp = x.get(wl, {}).get('mean_pages', {}) if isinstance(x.get(wl), dict) else {}
            row += [n(mp['S1H'], 2) if 'S1H' in mp else '', n(mp['OPT'], 2) if 'OPT' in mp else '']
        body.append(row)
    sc = F.get('wl', 'scale')
    for s in ('itrust3-20', 'itrust3-40'):
        x = sc[s]['16']
        row = [F.nice('xacml_' + s.replace('-', '_')) + f" ({n(sc[s]['rules'])} rules)"]
        for wl in ('W1', 'W2', 'W3'):
            mp = x.get(wl, {}).get('mean_pages', {}) if isinstance(x.get(wl), dict) else {}
            row += [n(mp['S1H'], 2) if 'S1H' in mp else '', n(mp['OPT'], 2) if 'OPT' in mp else '']
        body.append(row)
    gen = F.get('wl', 's1h_generalisation')
    cap = (r'Workloads W1 (independent Zipf values), W2 (rank-preserving map of the joint Amazon role tuples) and W3 '
           r'(role-consistent): mean pages of S1H and of the optimum at fan-out 16; empty cells were not run. The S1H bit '
           rf"calibrated on W1 picks the better rule on W2 in {n(gen['W1->W2']['bit_picks_the_better'])} of "
           rf"{n(gen['W1->W2']['configurations'])} configurations and on W3 in {n(gen['W1->W3']['bit_picks_the_better'])} of "
           rf"{n(gen['W1->W3']['configurations'])}.")
    return table('tab:workloads', cap, 'lrrrrrr', [['', r'\multicolumn{2}{c}{W1}', r'\multicolumn{2}{c}{W2}', r'\multicolumn{2}{c}{W3}'],
                                                     ['Set', 'S1H', 'OPT', 'S1H', 'OPT', 'S1H', 'OPT']], body)


def tab_cedar():
    cases = F.get('iam', 'cedar', 'cases')
    body = []
    for s, c in cases.items():
        body.append([F.nice(s), n(c['policies']), f"{n(c['permit'])}/{n(c['forbid'])}", n(c['k16']['requests']),
                     n(c['k2']['mean_pages']['S1'], 2), n(c['k16']['mean_pages']['S1'], 2), n(c['k16']['mean_pages']['CERT*'], 2),
                     n(c['k16']['mismatches'] + c['k2']['mismatches'])])
    cap = (r'The official Cedar example sets: policies (permit/forbid), requests, mean pages of S1 at fan-out 2 and 16 and '
           r'of CERT$^*$ at fan-out 16, and decisions that differ from the Cedar command-line tool.')
    return table('tab:cedar', cap, 'lrrrrrrr', [['Set', 'Policies', 'P/F', 'Requests', 'S1 ($k$=2)', 'S1 ($k$=16)', 'CERT$^*$', 'Diff.']],
                 body)


WAN_LABELS = [('B0-batch@k16', 'B0-batch'), ('S2@k16+root_inline', 'S2, root inlined'),
              ('one-shot@k16+root_inline', 'one-shot'), ('HYB@k16+L2', 'HYB, $L=2$')]


def tab_wan():
    cells = F.get('wan', 'e4', 'cells')
    stores = sorted({c['store'] for c in cells})
    best = F.get('wan', 'comparisons', 'best_by_mean', 'keepalive')
    body = []
    local = []
    for s in stores:
        row = [F.nice(s)]
        for lab, _ in WAN_LABELS:
            c = [x for x in cells if x['store'] == s and x['label'] == lab and x['tls'] == 'keepalive' and x['connect'] == 'eager']
            if c:
                L = c[0]['latency']
                shown = [L['median_ms'], *L['median_ci95_ms']]
                if any(round(x, 1) == 0 for x in shown):
                    F.claim(c[0]['zero_round_trip_share'] > 0, f'{s} {lab}: a zero latency comes from local decisions')
                    local.append(c[0]['zero_round_trip_share'])
                row.append(f"{n(L['median_ms'], 1)}" + r'\newline{\scriptsize[' + f"{n(L['median_ci95_ms'][0], 1)}, "
                           f"{n(L['median_ci95_ms'][1], 1)}" + ']}')
            else:
                row.append('')
        row.append(tex(best[s]['label'].replace('@k16', '')))
        body.append(row)
    cap = (r'Experiment E4 over the real link from Vietnam to Hong Kong, keep-alive connections: median latency in '
           r'milliseconds with its percentile-bootstrap 95\% confidence interval, and the configuration with the lowest '
           r'mean. A value of 0.0 comes from requests that the cached upper levels decide on the client, with no round '
           r'trip. Every configuration and connection mode is in the result files.')
    F.claim(bool(local), 'the note on local decisions is needed')
    return table('tab:wan', cap, r'lR{2.05cm}R{2.05cm}R{2.05cm}R{2.05cm}l',
                 [['Store'] + [x[1] for x in WAN_LABELS] + ['Best']], body, tabcolsep='2pt')


def tab_conc():
    body = []
    short = {x['readers']: x for x in F.get('e6l', 'publication_shortfall')
             if x['system'] == 'balana-swap' and x['period_ms'] == 1000}
    due = {x['epochs_due'] for x in short.values()}
    F.claim(len(due) == 1, 'one number of due epochs')
    due = due.pop()
    for x in F.e6l_runs('balana-swap', 1000):
        F.claim((x['readers'] in short) == (x['epochs_published'] < due), f"epochs of Balana at {x['readers']} readers")
    for r in sorted(F.e6w_runs('cert-hier', 1000), key=lambda x: x['readers']):
        sw = [x for x in F.e6w_runs('balana-swap', 1000) if x['readers'] == r['readers']][0]
        lv = [x for x in F.e6l_runs('cert-hier', 1000) if x['readers'] == r['readers']]
        lsw = [x for x in F.e6l_runs('balana-swap', 1000) if x['readers'] == r['readers']]
        body.append([n(r['readers']), n(r['throughput_per_s']), n(r['latency_us']['p99'] / 1000, 2), n(sw['throughput_per_s']),
                     n(lv[0]['throughput_per_s']) if lv else '', n(lv[0]['latency_us']['p50'] / 1000, 3) if lv else '',
                     n(lv[0]['latency_us']['p99'] / 1000, 1) if lv else '', n(lsw[0]['throughput_per_s']) if lsw else '',
                     f"{n(lsw[0]['epochs_published'])}/{n(due)}" if lsw else ''])
    cap = (r'Experiment E6 with an epoch published every second: throughput (requests per second) and latency (ms) of '
           rf"Cert-Hier and throughput of Balana with atomic swap, on the laptop ({n(F.get('e6w', 'meta', 'cpu_count'))} logical CPUs) and on the virtual "
           r'machine (two hardware threads of one core), and the epochs that Balana published on the virtual machine.')
    return table('tab:conc', cap, 'rrrrrrrrr', [['', r'\multicolumn{3}{c}{Laptop}', r'\multicolumn{5}{c}{Virtual machine}'],
                                                 ['Readers', 'Cert-Hier', 'p99', 'Balana', 'Cert-Hier', 'p50', 'p99', 'Balana',
                                                  'Epochs']], body, tabcolsep='2pt')


def tab_sched():
    body = [[n(x['readers']), n(x['p99_ms'], 2), n(x['runnable_waiting_threads'], 1), pct(100 * x['wait_share_of_thread_time'], 0),
             n(x['effective_slice_ms'], 2)] for x in F.get('e6l', 'slice_fit')]
    topo = F.get('e6l', 'topology')
    cap = (r'Run-queue measurement on the virtual machine (per-thread \texttt{schedstat} of the JVM): p99 latency of '
           r'Cert-Hier, mean number of runnable threads waiting for a CPU, share of thread time spent waiting, and the '
           rf"time slice that fits $p_{{99}}\approx(R/2-1)\,\tau$; the base slice of the scheduler is "
           rf"{n(topo['base_slice_ns'] / 1e6, 1)}~ms.")
    return table('tab:sched', cap, 'rrrrr', [['Readers $R$', 'p99 (ms)', 'Waiting', 'Wait share', r'$\tau$ (ms)']], body)


def tab_a1():
    body = []
    for s in F.A1_STORES:
        pl, pd, pp, pv = (F.a1(s, k) for k in ('plain', 'padded', 'padded+paced', 'padded+paced, variable-width headers'))
        body.append([F.nice(s), n(pl['distinct_response_sizes']), n(pd['distinct_response_sizes']), n(pv['distinct_response_sizes']),
                     n(pl['I_decision_size_bits_plugin'], 3), n(pd['I_decision_size_bits_plugin'], 3), n(pd['theorem2_bound_bits'], 3),
                     n(pp['I_decision_size_bits_plugin'], 3)])
    cap = (rf"Leakage measurement A1 over TLS~1.3 ({n(F.get('tls', 'a1', 'gpms', 'requests'))} requests per store): "
           r'distinct response sizes plain, padded, and padded with the decimal diagnostic headers of the first '
           r'measurement; plug-in information about the decision in the size, plain and padded, the bound $\log_2 m$ '
           r'of the padded profile, and the padded and paced profile.')
    return table('tab:a1', cap, 'lrrrrrrr', [['', r'\multicolumn{3}{c}{Distinct sizes}', r'\multicolumn{4}{c}{Bits about the decision}'],
                                              ['Store', 'plain', 'padded', 'decimal', 'plain', 'padded', 'bound', 'paced']], body)


PIR_NAMES = {'iam_corpus_1729': 'IAM corpus', 'uci_asof_150k': 'UCI history', 'itrust3-40': 'iTrust-40'}


def tab_pir():
    body = []
    for t in F.get('pir4', 'table'):
        c, g = t.get('u4_c_answer_ms_gomaxprocs1'), t.get('u4_purego_answer_ms_gomaxprocs1')
        store, rest = t['id'].split('@')
        k, _, chunks = rest.partition('/chunks')
        F.claim(k.startswith('k') and k[1:].isdigit() and (chunks == '' or chunks.isdigit()), f"PIR id {t['id']}")
        name = PIR_NAMES.get(store, F.nice(store))
        F.claim(name != store, f'display name for {store}')
        body.append([name, k[1:], chunks, n(t['records']), n(t['record_bytes']), n(t['hint_mib'], 2),
                     n(c, 3) if c is not None else '', n(g, 3) if g is not None else '',
                     n(g / c, 2) if (c and g and c >= 0.1) else ''])
    cap = (r'Experiment E9: SimplePIR with its C kernel on the Xeon virtual machine for every store and fan-out: records '
           r'(pages), record size $B_{\max}$, hint per epoch, single-thread answer time of the C kernel and of the pure Go '
           r'port, and their ratio where the C time is at least 0.1~ms; with chunks $c$, every page is split into $c$ '
           r'records; empty cells were not measured. Every configuration recovered every page byte for byte.')
    return table('tab:pir', cap, 'lrrrrrrrr', [['Store', '$k$', 'Chunks', 'Records', '$B_{\\max}$', 'Hint (MiB)', 'C (ms)',
                                                'Go (ms)', 'Ratio']], body, tabcolsep='2pt')


def tab_e7():
    rows = [('UCI', '1h'), ('UCI', '1d'), ('UCI', '7d'), ('IAMTrail', '1d')]
    body = []
    for name, ep in rows:
        e = F.get('e7', 'uci' if name == 'UCI' else 'iamtrail', 'epochs', ep)
        q = e['dirty_share_of_store_percent']
        fit = e['fit_dirty_equals_beta_changed_log16_pages']
        body.append([name, ep.replace('h', ' h').replace('d', ' d'), n(e['epochs']), n(e['facts_changed']), n(e['final_pages']),
                     pct(q['p50'], 3), pct(q['p99'], 2), n(e['saving_factor_vs_full_republication'], 1),
                     f"{n(fit['beta'], 3)} ({n(fit['r2'], 3)})"])
    cap = (r'Experiment E7: epoch maintenance on the real histories, every page rebuilt and hashed: epochs, changed facts, '
           r'pages of the final store, rehashed share of the store per epoch (median and 99th percentile), saving against '
           r'republishing every page, and the fit $\textit{dirty}=\beta\,\Delta\log_{16}N$ with its $R^2$.')
    return table('tab:e7', cap, 'llrrrrrrr', [['History', 'Epoch', 'Epochs', 'Changed', 'Pages', 'p50', 'p99', 'Saving', r'$\beta$ ($R^2$)']],
                 body, tabcolsep='2pt')


def tab_e8():
    fam = F.get('e8', 'uci', 'reference', 'by_epoch')
    body = []
    for ep in ('1h', '1d', '7d'):
        for f in ('A', 'B', 'C'):
            x = fam[ep][f]
            body.append([ep.replace('h', ' h').replace('d', ' d') if f == 'A' else '', f, n(x['queries']),
                         pct(x['asof_online_differs_from_final_truth_percent'], 2), pct(x['fresh_bitemporal_differs_from_truth_percent'], 2),
                         n(x['publication_lag_only']), pct(x['one_axis_fresh_cache_differs_from_truth_percent'], 2)])
    cap = (r'Experiment E8 on the UCI history: as-of queries of family A (an event pair asked within a day after it was '
           r'recorded), B (unrelated pairs) and C (anchored at valid time); share of online as-of answers that differ from '
           r'the final truth, share caused by retroactive events even with instantaneous publication, number caused by '
           r'the publication lag alone, and share that a one-axis snapshot keeps wrong when asked later.')
    return table('tab:e8', cap, 'llrrrrr', [['Epoch', 'Family', 'Queries', 'Online', 'Retroactive', 'Lag only', 'One-axis']], body)


TABLES = {f.__name__: f for f in (tab_modules, tab_axioms, tab_catalog, tab_parity_lean, tab_fourway, tab_notmech,
                                  tab_deviations, tab_cases, tab_codes, tab_e2, tab_workloads, tab_cedar, tab_wan, tab_conc,
                                  tab_sched, tab_a1, tab_pir, tab_e7, tab_e8)}
TABLES['paper'] = paper
