import sys; sys.dont_write_bytecode = True
r"""OOXML schema evidence for the three Word files of U7 (manuscript, cover letter, red-team report).

    python -I -B -X utf8 manuscript_src/src/u7_ooxml_evidence.py <validator runner>

The runner is a local copy of an OOXML validator (XSD schemas of ECMA-376 / ISO/IEC 29500, transitional, with the
Word 2010+ extensions) that takes one .docx path and prints "All validations PASSED!" when the package is valid.
Its location is machine-specific and is not recorded.  For each Word file the script records the SHA-256 of the
validated bytes, the result and the summary line in 07_u7_review_seal/work/ooxml_validation.json; test_u7_all.py
accepts the evidence only for the current bytes of each file (the copies in the final package must have the same
bytes).
"""
import hashlib
import json
import subprocess
from pathlib import Path

MS = Path(__file__).resolve().parent.parent
U7 = MS.parent
FILES = {'VJCS_Paper1_Q1_Manuscript.docx': MS / 'VJCS_Paper1_Q1_Manuscript.docx',
         'VJCS_Cover_Letter.docx': MS / 'VJCS_Cover_Letter.docx',
         'U7_FINAL_Q1_REDTEAM_REVIEW_REPORT_VI.docx': U7 / 'U7_FINAL_Q1_REDTEAM_REVIEW_REPORT_VI.docx'}
OUT = U7 / 'work' / 'ooxml_validation.json'


def main(argv):
    if len(argv) != 1:
        raise SystemExit(__doc__)
    runner = Path(argv[0])
    files, ok = {}, True
    for name, p in FILES.items():
        r = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', str(runner), str(p)], cwd=str(U7),
                           capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=600)
        out = (r.stdout + r.stderr).strip().splitlines()
        passed = r.returncode == 0 and any('All validations PASSED' in x for x in out)
        ok &= passed
        files[name] = {'path': p.relative_to(U7).as_posix(), 'sha256': hashlib.sha256(p.read_bytes()).hexdigest(),
                       'result': 'PASSED' if passed else 'FAILED', 'summary': [x for x in out if x.strip()][-2:]}
        print(f'{name}: {files[name]["result"]}  {" | ".join(files[name]["summary"])}')
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps({'validator': 'OOXML XSD validation, ECMA-376 transitional schemas', 'files': files},
                              indent=1), encoding='utf-8')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
