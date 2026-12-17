import sys; sys.dont_write_bytecode = True
r"""U1 -- fills the number fields of the two documents from the result files.

  templates/U1_FORMAL_THEORY_AND_PROOFS.tmpl.md  ->  U1_FORMAL_THEORY_AND_PROOFS.md
  templates/U1_SUMMARY_REPORT_VI.tmpl.md         ->  U1_SUMMARY_REPORT_VI.md

A field is {{expression}} or {{expression|format}}; the expression is evaluated over the JSON
files of results/ (T: test report by test id, S1: summary of E1, E1, E2, E10, GV).  Formats:
n (1,234), v (1.234), v1 / v3 (decimal comma), f3.  Edit the templates, never the outputs.

Run:  python -I -B -X utf8 build_reports.py        (after test_u1_all.py; refuses to write unless
      all 13 tests passed in a full run and E1 has no mismatch; add `draft` to override)
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
RES = HERE / 'results'


def load(name):
    return json.loads((RES / name).read_text(encoding='utf-8'))


def vn(x, d=0):
    s = f'{x:,.{d}f}'
    return s.replace(',', '\x00').replace('.', ',').replace('\x00', '.')


def fmt(x, f):
    if f is None:
        return str(x)
    if f == 'n':
        return f'{x:,d}'
    if f == 'v':
        return vn(x)
    if f[0] == 'v':
        return vn(x, int(f[1:]))
    if f[0] == 'f':
        return f'{x:.{int(f[1:])}f}'
    raise ValueError(f)


def table(head, rows):
    out = ['| ' + ' | '.join(head) + ' |', '|' + '---|' * len(head)]
    out += ['| ' + ' | '.join(str(c) for c in r) + ' |' for r in rows]
    return '\n'.join(out)


def context():
    rep = load('u1_test_report.json')
    T = {r['id']: r for r in rep['tests']}
    T['_summary'] = rep['summary']
    E1, E2 = load('u1_e1_engine_and_obligation_parity.json'), load('u1_e2_select_fanout_and_optimality.json')
    E10, GV = load('u1_e10_obligations_and_suppression.json'), load('u1_golden_vectors.json')
    S1 = E1['summary']
    ctx = dict(T=T, S1=S1, E1=E1, E2=E2, E3=load('u1_e3_complexity_stress.json'), E10=E10, GV=GV, len=len, sum=sum, CORPUS=160)

    def both(d):                       # "ok/requests" of one engine block
        if not isinstance(d, dict) or 'requests' not in d:
            return 'từ chối nạp'
        return f"{vn(d['decision_ok'])}/{vn(d['requests'])} · {vn(d['obligation_ok'])}/{vn(d['obligation_compared'])}"

    def add(acc, d):
        if isinstance(d, dict) and 'requests' in d:
            for k in ('requests', 'decision_ok', 'obligation_ok', 'obligation_compared'):
                acc[k] = acc.get(k, 0) + d[k]

    rows = []
    for part, items in (('13 tập XACML (1.000 yêu cầu/tập)', E1['real'].values()),):
        a, b = {}, {}
        for it in items:
            add(b, it['balana'])
            add(a, it['authzforce'])
        nb = sum('requests' in it['balana'] for it in E1['real'].values())
        na = sum('requests' in it['authzforce'] for it in E1['real'].values())
        rows.append([part, f'{both(b)} ({nb}/13 tập)', f'{both(a)} ({na}/13 tập; Continue-A là XACML 2.0, GPMS dùng thuật toán XACML 1.0)'])
    a, b = {}, {}
    for it in E1['trap'].values():
        for alg in ('DUP', 'PUD') if it.get('switched') else ():
            add(b, it[alg].get('balana'))
            add(a, it[alg].get('authzforce'))
    rows.append(['Biến thể bẫy DUP/PUD xuất được ra XACML', both(b), both(a)])
    cs = E1['cases']
    rows.append([f"{len(cs['table'])} ca cố định ({cs['balana']['requests']} yêu cầu)", both(cs['balana']), both(cs['authzforce'])])
    pol = 0
    for tag, it in E1['fuzz'].items():
        pol += it['policies']
        rows.append([f"Fuzz `{tag}` ({it['policies']} chính sách × {it['requests_each']})", both(it['balana']),
                     both(it['authzforce']) if 'authzforce' in it else 'không chạy (mã thuật toán XACML 1.0/2.0)'])
    ctx['FUZZPOL'] = pol
    fa, fb = {}, {}
    n_ok = n_all = 0
    for it in E1['facpl'].values():
        nf = it['normal_form_equivalent']
        n_ok += nf['decisions'][0] + nf['obligations'][0]
        n_all += nf['decisions'][1] + nf['obligations'][1]
        add(fb, it['normal_form'].get('balana'))
        add(fa, it['normal_form'].get('authzforce'))
    nb = sum('requests' in it['normal_form']['balana'] for it in E1['facpl'].values())
    na = sum('requests' in it['normal_form']['authzforce'] for it in E1['facpl'].values())
    rows.append(['5 tập FACPL (dạng chuẩn do U1 xuất)', f'{both(fb)} ({nb}/5 tập nạp được)', f'{both(fa)} ({na}/5 tập nạp được)'])
    rows.append(['**Tổng**', f"**{vn(S1['balana_decision_ok'])}/{vn(S1['balana_requests'])} · {vn(S1['balana_obligation_ok'])}/{vn(S1['balana_obligation_compared'])}**",
                 f"**{vn(S1['authzforce_decision_ok'])}/{vn(S1['authzforce_requests'])} · {vn(S1['authzforce_obligation_ok'])}/{vn(S1['authzforce_obligation_compared'])}**"])
    ctx['TABLE_E1'] = table(['Phần', 'Balana 1.2.29: quyết định · obligation', 'AuthzForce 21.0.1: quyết định · obligation'], rows) + (
        f"\n\nMỗi ô: số khớp/số so sánh, so với hồ sơ của động cơ. Tập obligation chỉ so khi quyết định là Permit hoặc Deny. "
        f"Dạng chuẩn FACPL so với ngữ nghĩa FACPL gốc: {vn(n_ok)}/{vn(n_all)} (quyết định và obligation).")

    rows, parts = [], []
    for name, it in E1['trap'].items():
        if not it.get('switched'):
            continue
        d, p, n = it['DUP'], it['PUD'], it['requests']
        rows.append([name, f"`{it['switched']}` ({it['original']})", vn(n), d['naive_wrong'], p['naive_wrong'],
                     d['i_wrong'] + p['i_wrong'], d['ii_wrong'] + p['ii_wrong']])
        if d['naive_wrong'] or p['naive_wrong']:
            parts.append((name, d['naive_wrong'], p['naive_wrong'], n))
    none = [nm for nm, it in E1['trap'].items() if not it.get('switched')]
    ctx['TABLE_TRAP'] = table(['Tập', 'Đỉnh đổi (thuật toán gốc)', 'Yêu cầu', 'Sai (DUP, ngây thơ)', 'Sai (PUD, ngây thơ)', 'Sai (i)', 'Sai (ii)'], rows) + (
        f"\n\nKhông có đỉnh nào mang ràng buộc nâng (không có gì để bẫy): {', '.join(none)}.")
    km = E1['trap']['kmarket-hier']
    lead = f"K-Market {km['DUP']['naive_wrong']}/{vn(km['requests'])} yêu cầu ({vn(100 * km['DUP']['naive_wrong'] / km['requests'], 1)}%) cho cả DUP và PUD"
    assert km['DUP']['naive_wrong'] == km['PUD']['naive_wrong']
    rest = '; '.join(f"{nm} {a}/{vn(n)} (DUP) và {b}/{vn(n)} (PUD)" for nm, a, b, n in parts if nm != 'kmarket-hier')
    ctx['TRAPLINE'] = lead + '; ' + rest

    cols = ('B0', 'S0', 'S1', 'S1D', 'S2', 'CERT*', 'OPT', 'LB')
    rows = []
    for name, ks in E2['sets'].items():
        a, b = ks['2']['mean_pages'], ks['16']['mean_pages']
        rows.append([name, ks['16']['requests']] + [f"{vn(a[c], 3)} → {vn(b[c], 3)}" for c in cols])
    ctx['TABLE_E2'] = table(['Tập', 'Yêu cầu'] + [c.replace('*', '\\*') for c in cols], rows)

    rows = []
    for name, it in E10['sets'].items():
        ex, c = it['exposure'], it['cost']['16']
        g = lambda key: vn(c[key]['mean_extra_pages'], 3)  # noqa: E731
        rows.append([name, f"{vn(ex['permit_or_deny'])}/{vn(ex['requests'])}", vn(ex['with_duty_first']), ex['first_differs_from_all'],
                     ex['first_differs_from_fc'], f"{g('S1_first_bits')} / {g('S1_first_nobits')}", f"{g('S0_first_bits')} / {g('S0_first_nobits')}",
                     f"{g('S1_all_bits')} / {g('S1_all_nobits')}"])
    ctx['TABLE_E10'] = table(['Tập', 'P/D trên yêu cầu', 'Có nghĩa vụ (`first`)', '`first` ≠ `all`', '`first` ≠ `fc`',
                              'Trang phụ S1 `first` (có bit / không)', 'Trang phụ S0 `first`', 'Trang phụ S1 `all`'], rows) + (
        '\n\nTrang phụ: số trang trung bình phải mở thêm sau khi quyết định đã được chứng nhận, k = 16; số liệu k = 2 và k = 8 có trong JSON.')

    l5 = GV['lemma5']
    masks = next(v for k, v in l5.items() if k.startswith('lifted_mask'))
    size = {'values': f"{len(GV['values'])} bảng",
            'folds': f"{len(GV['folds'])} họ, {vn(sum(len(v['combined']) for v in GV['folds'].values()))} dãy giá trị con kèm kết quả gộp",
            'lemma5': f"{vn(len(masks))} mặt nạ nâng, 1 chính sách bẫy với phán quyết của ba chế độ header",
            'proposition6': f"đồng nhất thức trên {vn(GV['proposition6']['identity_checked_on_sequences'])} dãy, 2 chính sách phản ví dụ, "
                            f"{len(GV['proposition6']['iam_cedar__statements_to_decision'])} dòng IAM/Cedar",
            'theorem1': f"{len(GV['theorem1'])} kho, {sum(len(x['cuts']) for x in GV['theorem1'])} lát cắt",
            'theorem7': f"{len(GV['theorem7'])} ca, {sum(len(v['rows']) for v in GV['theorem7'].values())} dòng yêu cầu",
            'certificates': f"{len(GV['certificates'])} chứng chỉ trung thực, {sum(len(x['forged']) for x in GV['certificates'])} bản giả"}
    assert set(size) == set(GV) - {'meta'} == set(GV_NOTE)
    ctx['TABLE_GV'] = table(['Mục', 'Nội dung', 'Kích thước'], [[f'`{k}`', GV_NOTE[k], size[k]] for k in GV if k != 'meta'])
    ctx['GVBYTES'] = (RES / 'u1_golden_vectors.json').stat().st_size

    rows = [[r['id'], r['title'], r['status'], vn(r['checks']), vn(r['seconds'], 1)] for r in rep['tests']]
    rows.append(['**Tổng**', '', f"**{rep['summary']['passed']}/{rep['summary']['tests']}**", f"**{vn(rep['summary']['checks'])}**",
                 f"**{vn(rep['summary']['seconds'], 1)}**"])
    ctx['TABLE_TESTS'] = table(['Mã', 'Nội dung', 'Kết quả', 'Số phép kiểm', 'Giây'], rows)
    for i, ln in enumerate(T['T13']['notes']['seal']):
        ctx[f'SEAL{i}'] = ln
    return ctx


GV_NOTE = {'values': 'V6, ψ, swap, κ, bảng 4 và 7', 'folds': 'mười fold: trạng thái, đơn vị, ⊕, γ, φ, hấp thụ, giá trị gộp',
           'lemma5': 'mặt nạ nâng và ca bẫy', 'proposition6': 'đồng nhất thức, phản ví dụ, bảng IAM/Cedar',
           'theorem1': 'kho ngẫu nhiên, lát cắt với V(C), E(C), cờ bag-free',
           'theorem7': 'ca cố định: XML, kết quả chuẩn / first / fc / all, hai hồ sơ, đầu ra động cơ',
           'certificates': 'chứng chỉ trung thực và bản giả kèm phán quyết mong đợi'}

FIELD = re.compile(r'\{\{(.+?)\}\}')


def render(text, ctx):
    def one(m):
        expr, f = m.group(1), None
        if '|' in expr and expr.rsplit('|', 1)[1].strip() in ('n', 'v', 'v1', 'v2', 'v3', 'f1', 'f3'):
            expr, f = expr.rsplit('|', 1)
            f = f.strip()
        return fmt(eval(expr, {'__builtins__': {}}, ctx), f)
    out = FIELD.sub(one, text)
    assert '{{' not in out and '}}' not in out
    return out


def main():
    ctx = context()
    summary = ctx['T']['_summary']
    if 'draft' not in sys.argv:        # both documents state that every test passes and that E1 has no mismatch
        assert summary['all_pass'] and not summary['quick'] and summary['tests'] == 13, summary
        assert not ctx['S1']['mismatch_examples'], 'E1 has open mismatches'
    for name in ('U1_FORMAL_THEORY_AND_PROOFS', 'U1_SUMMARY_REPORT_VI'):
        src = (HERE / 'templates' / f'{name}.tmpl.md').read_text(encoding='utf-8')
        out = render(src, ctx)
        (HERE / f'{name}.md').write_text(out, encoding='utf-8', newline='\n')
        print(f'{name}.md: {len(FIELD.findall(src))} fields, {len(out):,d} characters')


if __name__ == '__main__':
    main()
