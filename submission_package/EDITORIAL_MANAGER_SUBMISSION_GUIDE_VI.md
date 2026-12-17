# HƯỚNG DẪN NỘP BÀI VJCS TRÊN EDITORIAL MANAGER

Gói nộp: `FINAL_ULTIMATE_VJCS_SUBMISSION_PACKAGE/` (Chặng U7, ngày 14/12/2026). Cổng nộp duy nhất của tạp chí: https://www.editorialmanager.com/wspc-vjcs/login.asp

| Mục | Giá trị |
|---|---|
| Tạp chí | Vietnam Journal of Computer Science (World Scientific), Diamond Open Access, không thu phí nộp và phí xuất bản |
| Bài | Certifying Access Decisions from Partial Evidence in Hierarchical and Bitemporal Policy Stores |
| Tác giả liên hệ | Duc-Hieu Nguyen, ndhieu@actvn.edu.vn |
| Chuyên mục | Information systems and knowledge engineering |
| Hình thức phản biện | Single-blind: giữ nguyên tên, đơn vị và email của sáu tác giả trên bản thảo |
| Bản thảo chính | 34 trang (trần 35), Abstract 146 từ (trần 150), 6 từ khóa, tiêu đề chạy 6 từ, 7 hình, 5 bảng, 50 tài liệu |
| ESM | 23 trang, 19 bảng, Hình S1, 4 tài liệu riêng |

## A. Ba việc phải xong trước khi bấm nộp

1. **Mục "Declaration of AI Use" trong bản thảo.** Chính sách hiện hành của World Scientific về AI (trang https://www.worldscientific.com/authors/position-statements/ai-tools) yêu cầu: công cụ AI không được đứng tên tác giả; việc dùng AI chỉ để soát chính tả, ngữ pháp, độ dễ đọc thì không bắt buộc khai báo; nếu dùng AI để sinh hoặc sửa đáng kể văn bản, hình, mã chương trình, hoặc để thu thập, phân tích dữ liệu thì phải khai báo rõ tên công cụ, mục đích và mức độ sử dụng. Với bài tạp chí, lời khai báo đặt trong một mục riêng tên "Declaration of AI Use", thường ngay trước Acknowledgements hoặc References. Tác giả vẫn chịu trách nhiệm kiểm chứng mọi đầu ra của AI, và việc khai báo không có nghĩa là tạp chí mặc nhiên chấp nhận cách dùng đó. Nội dung khai báo là lời của tác giả nên gói nộp **chưa** chèn mục này; mẫu câu và cách chèn ở Mục D. Đã đo trên bản sao của bản dựng: chèn mục với lời khai báo dài tới 89 từ vẫn giữ đúng 34 trang (`results/u7_ai_declaration_fit.json`).
2. **Quan hệ với bản V3.3 (khuôn Springer).** Thư gửi Tổng biên tập cam kết bài chưa công bố và không gửi song song nơi khác. Nếu V3.3 đã nộp hoặc đang được xét ở bất kỳ đâu, phải rút bản đó trước, hoặc khai báo quan hệ và sửa câu tương ứng trong thư.
3. **Xung đột lợi ích và tài trợ.** Thư ghi không có xung đột lợi ích. Nếu đề tài có tài trợ, thêm nguồn tài trợ vào Acknowledgments và khai báo đúng như vậy trên cổng.

Nên làm thêm: tải `VJCS_Overleaf_Submission.zip` lên Overleaf một lần (trình biên dịch pdfLaTeX) và xác nhận ra 34 trang; mở `VJCS_Paper1_Q1_Manuscript.docx` một lần bằng Microsoft Word. Gói đã được biên dịch lại từ đầu bằng Tectonic (XeTeX) và tệp Word đã qua kiểm tra lược đồ OOXML, nhưng chưa chạy trên hai môi trường này.

## B. Năm bước trên Editorial Manager

**Bước 1. Đăng nhập.** Tác giả liên hệ mở trang cổng, chọn đăng nhập với vai trò tác giả (hoặc đăng ký tài khoản mới nếu chưa có), kiểm tra hồ sơ cá nhân: họ tên viết đúng như trên bài (Duc-Hieu Nguyen), email ndhieu@actvn.edu.vn, đơn vị Academy of Cryptography Techniques, Hanoi 12510, Vietnam, và liên kết ORCID iD.

**Bước 2. Tạo bài nộp mới.** Chọn mục nộp bài mới, chọn loại bài nghiên cứu (research article, tên trên cổng có thể khác đôi chút) và chuyên mục Information systems and knowledge engineering.

**Bước 3. Tải tệp lên theo đúng loại.** Chọn loại tệp gần nhất trong danh sách của cổng cho từng tệp:

| Tệp trong gói | Loại tệp trên cổng | Ghi chú |
|---|---|---|
| `VJCS_Cover_Letter.docx` | Cover Letter | Thư một trang A4 gửi GS.TSKH. Nguyễn Ngọc Thành; bản `.md` chỉ để sửa, không tải lên |
| `VJCS_Paper1_Q1_Manuscript.pdf` | Main Manuscript | Bản để phản biện, 34 trang |
| `VJCS_Overleaf_Submission.zip` | LaTeX source files (nếu cổng có mục này) | Nguồn LaTeX đầy đủ: `main.tex`, `references.bib`, `main.bbl`, lớp và kiểu ws-vjcs, 7 hình PDF |
| `VJCS_Electronic_Supplementary_Material.pdf` | Electronic Supplementary Material | Phụ lục S1 đến S5, 23 trang, xin công bố trực tuyến kèm bài |
| `figures/fig1_architecture.pdf` … `figures/fig7_leakage_pir.pdf` (hoặc bản `.png` 1200 dpi) | Figure | Chỉ khi cổng yêu cầu tệp hình rời; Hình S1 đã nằm trong ESM |
| `VJCS_Paper1_Q1_Manuscript.docx` | Chỉ dùng khi tòa soạn yêu cầu tệp Word | Khớp PDF: 1.277 con số và 13.243 từ trùng nhau |

Không tải lên `SHA256SUMS.txt`, `EDITORIAL_MANAGER_SUBMISSION_GUIDE_VI.md` và báo cáo phản biện nội bộ.

**Bước 4. Nhập thông tin bài.** Tiêu đề và Abstract chép từ PDF (Abstract là văn bản thuần, không trích dẫn, không công thức); sáu từ khóa: Access control; XACML; authorization certificates; bitemporal policy stores; computational complexity; mechanized proofs. Nhập sáu tác giả đúng thứ tự trên bài, đánh dấu tác giả liên hệ, điền email và ORCID theo bảng ở Mục C. Trả lời các câu hỏi bổ sung của cổng (tính nguyên gốc, xung đột lợi ích, tài trợ, công cụ AI) nhất quán với thư và với mục "Declaration of AI Use" trong bản thảo. Ô ghi chú gửi tòa soạn có thể để trống vì thư đã đủ ý.

**Bước 5. Dựng PDF, soát và phê duyệt.** Cổng ghép các tệp thành một PDF. Mở bản ghép, soát đủ 34 trang bài chính và 23 trang ESM, hình, bảng, công thức và ký tự đặc biệt không bị lỗi, rồi mới phê duyệt bài nộp. Lưu email xác nhận và mã bài do cổng cấp; theo dõi trạng thái ở mục bài đã nộp.

## C. Bảng kiểm ORCID và email của sáu tác giả

Email ghi theo đúng thứ tự in trên trang đầu của bản thảo. Mỗi tác giả tự xác nhận email của mình còn nhận thư trong suốt thời gian phản biện (các hộp thư dạng mã sinh viên có thể bị khóa sau khi tốt nghiệp) và cung cấp ORCID iD dạng 0000-0000-0000-000X, kiểm tra trên orcid.org.

| Thứ tự | Tác giả | Email trên bản thảo | ORCID iD | Đã xác nhận |
|---|---|---|---|---|
| 1 | Duc-Hieu Nguyen (tác giả liên hệ) | ndhieu@actvn.edu.vn | (cần điền) | [ ] |
| 2 | Ba-Sang Nguyen | CT090338@actvn.edu.vn | (cần điền) | [ ] |
| 3 | Quoc-Trung Bui | CT080257@actvn.edu.vn | (cần điền) | [ ] |
| 4 | Van-Thanh Do | CT080251@actvn.edu.vn | (cần điền) | [ ] |
| 5 | Anh-Vu Nguyen | CT090350@actvn.edu.vn | (cần điền) | [ ] |
| 6 | Nhu-Dat Do | CT090111@actvn.edu.vn | (cần điền) | [ ] |

Nếu email nào không khớp người, sửa đồng thời trên trang đầu (`source_main/00_front.tex`), trong thư và trên cổng.

## D. Mẫu câu khai báo AI và cách chèn

Mẫu khuyến nghị (56 từ, bốn dòng in). Thay phần trong ngoặc vuông bằng sự thật: tên, phiên bản, nhà cung cấp công cụ, và mọi việc công cụ đã làm. Khai báo thiếu so với thực tế cũng là vi phạm, nên nếu AI đã sinh phần lớn mã, chứng minh hoặc văn bản thì phải nói rõ như vậy. Không ghi công cụ vào danh sách tác giả.

```
\section*{Declaration of AI Use}

The authors used [AI tool, version and provider] to [write and revise program code, draft Lean proofs, and draft and edit the text of the manuscript]. They checked all output (code by tests, proofs by the Lean kernel, numbers by regenerating them from the result files) and take full responsibility for the content of this article.
```

Đặt mục này ngay trước `\section*{Acknowledgments}`. Đã thử trên bản sao của bản dựng hiện tại: mẫu 56 từ, mẫu 72 từ và mẫu 89 từ đều giữ đúng 34 trang (`src/u7_ai_declaration_fit.py`). Lời khai báo dài hơn 89 từ thì phải đo lại.

Cách chèn để chuỗi dựng lại và bộ kiểm thử vẫn đúng:

1. Thêm vào cuối danh sách sửa trong `src/u7_fix_sources.py` một lệnh `edit(M + '11_back.tex', ...)` thay chuỗi `\section*{Acknowledgments}` bằng mục khai báo đặt trước nó, gắn nhãn `AI`.
2. Chạy lại chuỗi dựng: `src/u7_fix_sources.py`, rồi trong `manuscript_src/`: `build_latex.py main`, `build_latex.py esm`, `build_docx.py`, `build_package.py`; sau đó `src/u7_ai_declaration_fit.py`, bằng chứng OOXML và `test_u7_all.py` (mọi lệnh chạy với `python -I -B -X utf8`).
3. Phép kiểm "không có tên công cụ" bỏ qua đúng mục khai báo (từ tiêu đề mục tới Acknowledgments) vì tên công cụ ở đó là chủ đích; mọi chỗ khác vẫn bị kiểm.

Trên Microsoft Word: chèn tiêu đề "Declaration of AI Use" cùng kiểu với "Acknowledgments", đặt ngay trước Acknowledgments, rồi dán đoạn văn. Trên cổng: nếu biểu mẫu có câu hỏi về AI, trả lời cùng nội dung.

Trang chính sách của World Scientific có mẫu câu gợi ý riêng; lúc soạn hướng dẫn này trang đó chặn truy cập tự động, nên mẫu trên được viết theo các yêu cầu của chính sách (tên công cụ, mục đích, mức độ, trách nhiệm của tác giả). Chủ nhiệm nên mở trang bằng trình duyệt và đối chiếu trước khi nộp.

## E. Kiểm tra toàn vẹn gói trước khi tải lên

`SHA256SUMS.txt` ghi mã băm SHA-256 của mọi tệp trong gói. Trên Windows, chạy trong thư mục gói:

```
Get-FileHash -Algorithm SHA256 VJCS_Paper1_Q1_Manuscript.pdf
```

So với dòng tương ứng trong `SHA256SUMS.txt`; làm tương tự với các tệp sẽ tải lên. Mã băm khác nghĩa là tệp đã bị sửa sau khi đóng gói: dựng lại gói theo chuỗi ở Mục D thay vì sửa tay.

## F. Sau khi nộp

1. Lưu email xác nhận và mã bài; mọi thư từ về sau dẫn mã này.
2. Khi nhận ý kiến phản biện, sửa trong nguồn (`source_main/`, `source_esm/`, `u7_facts.py`) và dựng lại; không sửa tay PDF hay Word, để số liệu luôn đến từ tệp kết quả.
3. Nếu bài được nhận, tòa soạn sẽ hỏi nguồn LaTeX và hình gốc: dùng gói Overleaf và thư mục `figures/` của gói (hình vector PDF và PNG 1200 dpi).
