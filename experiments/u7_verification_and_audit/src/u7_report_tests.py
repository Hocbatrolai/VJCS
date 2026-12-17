import sys; sys.dont_write_bytecode = True
r"""Write the results of the last full run of test_u7_all.py into the report (section 7 and the seal line of
section 8), so that the report quotes the run instead of a memory of it.

    python -I -B -X utf8 src/u7_report_tests.py

Reads work/test_u7_results.json (written only when every test ran) and rewrites, in
U7_FINAL_Q1_REDTEAM_REVIEW_REPORT_VI.md, the table of section 7 and the bullet of section 8 that starts with
"Lần so cuối". Durations are left out of the details, so two runs with the same outcome give the same report.
Rebuild the package and the OOXML evidence afterwards (the Word copy of the report changes).
"""
import json
import re
from pathlib import Path

U7 = Path(__file__).resolve().parent.parent
REPORT = U7 / 'U7_FINAL_Q1_REDTEAM_REVIEW_REPORT_VI.md'
RESULTS = U7 / 'work' / 'test_u7_results.json'
TITLE = {
    'T01': 'Script có dòng chặn bytecode, 0 __pycache__', 'T02': 'Chạy lại năm script kiểm toán, F1..Fn đều đóng',
    'T03': 'Ba bộ kiểm v2.2 sinh lại từng byte', 'T04': 'Chiến dịch WIRE v2.2', 'T05': 'Dựng lại Lean',
    'T06': 'Nguồn U7 = nguồn U6 + danh sách sửa', 'T07': 'Nguồn dựng ra đúng main.tex, esm.tex',
    'T08': 'Giới hạn trang đầu VJCS', 'T09': 'Tài liệu tham khảo', 'T10': 'Nhật ký biên dịch',
    'T11': 'Bố cục trang', 'T12': 'Hình', 'T13': 'Word khớp PDF', 'T14': 'Giá trị JSON có trong PDF',
    'T15': 'Không số gõ tay', 'T16': 'Văn phong', 'T17': 'Không tên công cụ', 'T18': 'OOXML XSD',
    'T19': 'Gói Overleaf tự biên dịch', 'T20': 'Gói nộp và SHA256SUMS', 'T21': 'Thư gửi Tổng biên tập',
    'T22': 'Danh mục bắt buộc trong bài', 'T23': 'Chỗ cho mục khai báo AI', 'T24': 'Báo cáo và hướng dẫn nộp',
    'T25': 'Niêm phong'}


def no_time(s):
    s = re.sub(r'\s*\(\d+(?:\.\d+)? s\)', '', s)
    s = re.sub(r' in \d+(?:\.\d+)? s', '', s)
    s = re.sub(r'lake build \d+(?:\.\d+)? s, ', 'lake build ', s)
    s = re.sub(r'report: [\d,]+ words, ', 'report: ', s)      # the report length changes with this table
    return s.replace('|', '/')


def main():
    res = json.loads(RESULTS.read_text(encoding='utf-8'))
    if res['total'] != 25:
        raise SystemExit('the results are not those of a full run')
    rows = ['| Mã | Phép kiểm | Kết quả | Chi tiết |', '|---|---|---|---|']
    for r in res['results']:
        rows.append(f"| {r['id']} | {TITLE.get(r['id'], r['test'])} | {r['status']} | {no_time(r['detail'])} |")
    camp = 'đầy đủ' if res.get('full_campaign') else 'rút gọn'
    body = (f"Bộ kiểm gồm 25 phép kiểm; lần chạy đầy đủ gần nhất (chiến dịch v2.2 {camp}): "
            f"**{res['passed']}/{res['total']} PASS** (`work/test_u7_results.json`). Lệnh chạy đầy đủ:\n\n"
            "```\npython -I -B -X utf8 test_u7_all.py --full --ooxml <bộ kiểm OOXML cục bộ>\n```\n\n"
            + '\n'.join(rows) + '\n\n')
    md = REPORT.read_text(encoding='utf-8')
    a, b = md.index('# 7. Kiểm thử tự động\n'), md.index('# 8. ')
    md = md[:a] + '# 7. Kiểm thử tự động\n\n' + body + md[b:]
    seal = next((r for r in res['results'] if r['id'] == 'T25'), None)
    if seal is None or seal['status'] != 'PASS':
        raise SystemExit('the seal test did not pass')
    line = f"- Lần so cuối bằng `src/u7_guard.py compare` (phép kiểm T25): {no_time(seal['detail'])}."
    md = re.sub(r'(?m)^- Lần so cuối bằng .*$', lambda m: line, md) if '- Lần so cuối bằng' in md else \
        md.replace('\n- Mọi script U7 mở đầu', '\n' + line + '\n- Mọi script U7 mở đầu', 1)
    REPORT.write_text(md, encoding='utf-8', newline='\n')
    print(f"report: section 7 with {res['passed']}/{res['total']} PASS; seal line updated")
    return 0


if __name__ == '__main__':
    sys.exit(main())
