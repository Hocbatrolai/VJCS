import sys; sys.dont_write_bytecode = True
r"""Consolidation of the five audits: the findings of the u6 run, numbered F1 .. Fn, and their status after the u7 run.

    python -I -B -X utf8 audit/consolidate_findings.py

Keys that state one defect in several audits are grouped under one F number (GROUPS).  A finding is CLOSED when no key
of its group is raised by the u7 run of the same audits, OPEN otherwise (or NOT RUN when the u7 results are missing).
Outputs: audit/FINDINGS_F1_Fn.json and audit/FINDINGS_F1_Fn.md.
"""
import json
from pathlib import Path

AUDIT = Path(__file__).resolve().parent
RES = AUDIT / 'results'
SEV = {'major': 0, 'moderate': 1, 'minor': 2}
# one entry per defect: keys of the audits (audit:key) that state it; the first key gives where / title / fix
GROUPS = [
    ['a1:B-def5-two-key'], ['a1:B-cor1-existential'], ['a2:1-alg1-stop'], ['a2:2-alg2-position-in-code'],
    ['a2:2-alg2-quorum', 'a1:B-thm6-distinct'],
    ['a1:B-prop6-boundary'], ['a1:C-main-results-count'],
    ['a1:C-theorem-count', 'a1:C-esm-table-modules', 'a1:C-esm-table-axioms', 'a3:T-lean-theorems', 'a3:L-letter-theorems'],
    ['a1:D-abstract-scope'], ['a2:1-alg1-mixed'], ['a2:2-alg2-anchors'], ['a2:4-s4-v22'], ['a2:5-verifier-lines'],
    ['a2:5-campaign-version'], ['a3:X-laptop-peak'], ['a5:V-note-main_18'], ['a5:V-note-main_26'],
    ['a5:V-note-esm_06', 'a5:V-tiny-fonts'], ['a5:V-note-letter_01'], ['a5:P-verb-stronger-than-the-evidence'],
    ['a1:B-def5-nonempty-sets'], ['a1:B-thm1-invariants'], ['a1:B-lem5-finite'], ['a1:B-thm4-conditions'], ['a1:B-thm5-cap'],
    ['a1:D-scope-EC-equivalence'], ['a1:D-esm-lemma6-bits'], ['a3:X-ratio-span'],
    ['a3:X-fourway-fa-label', 'a3:X-fourway-pair-label'], ['a4:R-main-series'], ['a5:V-note-main_30'],
    ['a5:P-colloquial-or-tautological-phrase'], ['a5:P-long-sentences'], ['a3:X-setup-vpn'],
    ['a3:X-validity-synthetic-requests'],                                   # added in phase 7D (F35)
]


def u7_internal(u7):
    """Defects that U7 itself introduced and caught before delivery (not in the U6 package): numbered after the
    U6 findings.  The evidence is measured, not remembered: src/u7_ai_declaration_fit.py rebuilds U7 without the
    edits of phase 7D (u7pre) and measures U6 and the delivered U7 the same way."""
    res = AUDIT.parent / 'results'
    pre = json.loads((res / 'u7_ai_declaration_fit_u7pre.json').read_text(encoding='utf-8'))
    u6 = json.loads((res / 'u7_ai_declaration_fit_u6.json').read_text(encoding='utf-8'))
    if pre['templates']['concise']['fits_in_34_pages'] or not u6['templates']['concise']['fits_in_34_pages']:
        raise SystemExit('the measurements no longer show the regression of U7 (u7pre) against U6')
    closed = 'a4' in u7 and 'V-ai-declaration-room' not in u7['a4'] and any(
        c['key'] == 'V-ai-declaration-room' and c['ok'] for c in u7.get('a4:list', []))
    return [{'keys': ['a4:V-ai-declaration-room'], 'severity': 'moderate', 'where': 'main, back matter (U7 before phase 7D)',
             'title': 'the corrections of U7 had used up the last page: with a "Declaration of AI Use" section, which '
                      'World Scientific asks of journal articles whose authors used AI tools beyond copy-editing, the '
                      'manuscript ran to 35 pages (U6 had room)',
             'detail': (f"last text line of page 34 without the section: U6 {u6['without_section']['last_page_text_bottom_pt']} pt, "
                        f"U7 before 7D {pre['without_section']['last_page_text_bottom_pt']} pt; with the four-line template "
                        f"U6 {u6['templates']['concise']['pages']} pages, U7 before 7D {pre['templates']['concise']['pages']} pages"),
             'evidence': 'results/u7_ai_declaration_fit_u6.json, results/u7_ai_declaration_fit_u7pre.json, '
                         'results/u7_ai_declaration_fit.json',
             'fix': 'drop the back-matter section Supplementary Material (it repeats the last paragraph of the '
                    'introduction) and tighten Section 10',
             'status_after_u7': 'CLOSED' if closed else 'OPEN', 'origin': 'U7 (phase 7D)'}]


def load(target):
    out = {}
    for a in ('a1', 'a2', 'a3', 'a4', 'a5'):
        p = RES / f'{a}_{target}.json'
        if p.exists():
            d = json.loads(p.read_text(encoding='utf-8'))
            out[a] = {f['key']: f for f in d['findings']}
            out[a + ':checks'] = d['checks']
            out[a + ':list'] = d.get('check_list', [])
    return out


def main():
    u6, u7 = load('u6'), load('u7')
    raised = {f'{a}:{k}' for a in ('a1', 'a2', 'a3', 'a4', 'a5') for k in u6.get(a, {})}
    grouped = {k for g in GROUPS for k in g}
    missing = sorted(raised - grouped)
    if missing:
        raise SystemExit('findings of the u6 run without an F number: ' + ', '.join(missing))
    rows = []
    for g in GROUPS:
        live = [k for k in g if k in raised]
        if not live:
            continue
        a, key = live[0].split(':', 1)
        f = u6[a][key]
        sev = min((u6[x.split(':')[0]][x.split(':', 1)[1]]['severity'] for x in live), key=lambda s: SEV[s])
        if all(x.split(':')[0] in u7 for x in g):
            still = [x for x in g if x.split(':', 1)[1] in u7[x.split(':')[0]]]
            status = 'OPEN' if still else 'CLOSED'
        else:
            status = 'NOT RUN'
        rows.append({'keys': live, 'severity': sev, 'where': f['where'], 'title': f['title'], 'detail': f['detail'],
                     'evidence': f['evidence'], 'fix': f['fix'], 'status_after_u7': status})
    rows.sort(key=lambda r: SEV[r['severity']])
    for i, r in enumerate(rows, 1):
        r['id'] = f'F{i}'
        r['origin'] = 'U6 package'
    for r in u7_internal(u7):
        r['id'] = f'F{len(rows) + 1}'
        rows.append(r)
    doc = {'findings': rows, 'count': len(rows),
           'by_severity': {s: sum(1 for r in rows if r['severity'] == s) for s in SEV},
           'closed': sum(1 for r in rows if r['status_after_u7'] == 'CLOSED'),
           'checks_u6': {a: u6.get(a + ':checks') for a in ('a1', 'a2', 'a3', 'a4', 'a5')},
           'checks_u7': {a: u7.get(a + ':checks') for a in ('a1', 'a2', 'a3', 'a4', 'a5')},
           'u7_findings_left': {a: sorted(u7.get(a, {})) for a in ('a1', 'a2', 'a3', 'a4', 'a5')}}
    (AUDIT / 'FINDINGS_F1_Fn.json').write_text(json.dumps(doc, indent=1, ensure_ascii=False), encoding='utf-8')
    md = ['# Findings F1-F%d of the U7 red-team audit' % len(rows), '',
          'F1-F%d were raised by the audits run on the U6 package; F%d is a regression of U7 itself, caught in phase 7D '
          'before delivery.' % (len(rows) - 1, len(rows)), '',
          '| F | Severity | Origin | Where | Finding | Fix | After U7 |', '|---|---|---|---|---|---|---|']
    for r in rows:
        md.append(f"| {r['id']} | {r['severity']} | {r['origin']} | {r['where']} | {r['title']} | {r['fix'] or '-'} | {r['status_after_u7']} |")
    md += ['', 'Details, evidence and the audit keys of every finding are in FINDINGS_F1_Fn.json.']
    (AUDIT / 'FINDINGS_F1_Fn.md').write_text('\n'.join(md) + '\n', encoding='utf-8')
    print(f"{len(rows)} findings: {doc['by_severity']}; closed after U7: {doc['closed']}")
    return 0


if __name__ == '__main__':
    sys.exit(main())
