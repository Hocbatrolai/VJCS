import sys; sys.dont_write_bytecode = True
r"""U7 phase 7C, step 1: copy the manuscript sources and builders of U6 (read-only) into manuscript_src/.

    python -I -B -X utf8 src/u7_copy_sources.py          (once; refuses to overwrite an existing copy)

Copied: the five builders, the facts layer (renamed u7_facts.py), source_main/, source_esm/, source_letter/,
templates/ (ws-vjcs class, style and Word template), figures/ and src/u6_style.py, src/u6_ooxml_evidence.py (renamed
u7_*).  The only automatic changes are path constants (the copy sits one folder deeper) and the module name of the
facts layer; every later change is made by hand in manuscript_src/ and is listed in the U7 report.  The SHA-256 of
every U6 original and of the copy as first written are recorded in manuscript_src/COPY_MANIFEST.json, so the edits of
U7 can always be diffed against U6.
"""
import hashlib
import json
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
U7 = HERE.parent
U6 = U7.parent / '06_u6_manuscript'
DST = U7 / 'manuscript_src'
assert U7.name == '07_u7_review_seal' and U6.is_dir()

FILES = {'build_latex.py': 'build_latex.py', 'build_esm_tables.py': 'build_esm_tables.py',
         'build_figures.py': 'build_figures.py', 'build_docx.py': 'build_docx.py', 'build_package.py': 'build_package.py',
         'u6_facts.py': 'u7_facts.py', 'src/u6_style.py': 'src/u7_style.py',
         'src/u6_ooxml_evidence.py': 'src/u7_ooxml_evidence.py'}
DIRS = ['source_main', 'source_esm', 'source_letter', 'templates', 'figures']
PATCH = {
    'u7_facts.py': [('PROJECT = HERE.parent\n', 'PROJECT = HERE.parents[1]                 # U7: the copy sits in 07_u7_review_seal/manuscript_src\n')],
    'build_latex.py': [("M3 = (HERE.parents[1] / 'Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027'",
                        "M3 = (HERE.parents[2] / 'Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027'")],
}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def main():
    if DST.exists():
        raise SystemExit('manuscript_src/ exists; the copy is made once')
    man = {'source': '06_u6_manuscript (read-only)', 'files': {}}
    for src, dst in FILES.items():
        data = (U6 / src).read_bytes()
        text = data.decode('utf-8').replace('u6_facts', 'u7_facts')
        nl = '\r\n' if '\r\n' in text else '\n'                  # keep the line endings of the U6 file
        for old, new in PATCH.get(dst, []):
            old, new = old.replace('\n', nl), new.replace('\n', nl)
            assert text.count(old) == 1, (dst, old)
            text = text.replace(old, new)
        out = DST / dst
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(text.encode('utf-8'))
        man['files'][dst] = {'from': src, 'u6_sha256': sha(data), 'copy_sha256': sha(text.encode('utf-8'))}
    for d in DIRS:
        for p in sorted((U6 / d).rglob('*')):
            if p.is_file():
                rel = p.relative_to(U6).as_posix()
                out = DST / rel
                out.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(p, out)
                man['files'][rel] = {'from': rel, 'u6_sha256': sha(p.read_bytes()), 'copy_sha256': sha(out.read_bytes())}
    (DST / 'COPY_MANIFEST.json').write_text(json.dumps(man, indent=1, ensure_ascii=False), encoding='utf-8', newline='\n')
    print(len(man['files']), 'files copied into', DST.relative_to(U7))


if __name__ == '__main__':
    main()
