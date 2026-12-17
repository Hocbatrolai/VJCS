import sys; sys.dont_write_bytecode = True
r"""U5b common layer: paths, the read-only import of the U1 / U2 / U3 code, the builds of the
Java and Rust verifiers, and the runners of the four implementations.

Nothing of 00_u0 .. 04_u4 is written.  The scratch folders of the earlier stages are redirected
into 05_u5_lean_core/work/u5b before anything can be written, the v2.0 sources of U3 are
COPIED to work/u5b/v20_src before they are compiled, and every binary lands under work/u5b.

  v2.0 as shipped   03_u3_systems/work/java/classes, 03_u3_systems/work/rust/verifier.exe: only
                    executed (read-only), when they are there;
  v2.0 rebuilt      the unchanged sources of U3, compiled here (so that the binary is known to
                    be the source);
  v2.1              05_u5_lean_core/v21_verifiers/, compiled here.
"""
import hashlib
import json
import os
import shutil
import struct
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
U5 = HERE.parent
PROJECT = U5.parent
U1 = PROJECT / '01_u1_theory_compiler'
U3 = PROJECT / '03_u3_systems'
V21 = U5 / 'v21_verifiers'
WORK = U5 / 'work' / 'u5b'
RESULTS = U5 / 'results'
LEAN_EXE = U5 / 'lean' / '.lake' / 'build' / 'bin' / ('u5_golden_check.exe' if os.name == 'nt' else 'u5_golden_check')
EXE = '.exe' if os.name == 'nt' else ''
os.environ['TEMP'] = os.environ['TMP'] = r'D:\DevTools\tmp'
assert U5 in WORK.parents

for _p in (str(HERE), str(V21), str(U3 / 'src')):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import u3_common as U  # noqa: E402  (U3, read-only; imports U2 and U1 read-only)

C, S, A = U.C, U.S, U.A
U.WORK = WORK                         # nothing of the earlier stages may be written
U.K.WORK = WORK
C.WORK = WORK / 'u1'

import u3_crypto as X  # noqa: E402
import u3_wire as W  # noqa: E402
import u3_ref as R20  # noqa: E402     the reference verifier of WIRE v2.0 (U3)
import u3_stores as ST  # noqa: E402
import u1_xml as XM  # noqa: E402
import u3_ref_v21 as R21  # noqa: E402  the reference verifier of WIRE v2.1 (v21_verifiers/)

P, D, NA = A.P, A.D, A.NA


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def dump(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1, ensure_ascii=False), encoding='utf-8', newline='\n')
    return path


def rel(path, base=None):
    """An ASCII path relative to the working folder (the JDK tools cannot take this project's
    non-ASCII absolute path on a Windows command line)."""
    return os.path.relpath(path, base or WORK).replace('\\', '/')


# ------------------------------------------------------------------ builds
def _run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True)
    if r.returncode:
        raise RuntimeError(' '.join(map(str, cmd)) + ' failed:\n' + (r.stdout + r.stderr).decode('utf-8', 'replace')[-3000:])


def build_java(source, out):
    """javac --release 21 on one source file, class files under `out`."""
    out.mkdir(parents=True, exist_ok=True)
    _run(['javac', '--release', '21', '-encoding', 'UTF-8', '-nowarn', '-d', rel(out, source.parent), source.name], source.parent)
    return out


def build_rust(source, out):
    """rustc -O --edition 2021 on one source file, the executable under `out`."""
    out.mkdir(parents=True, exist_ok=True)
    _run(['rustc', '-O', '--edition', '2021', '-o', 'verifier' + EXE, rel(source, out)], out)
    return out / ('verifier' + EXE)


def build_all(log=print):
    """Compile v2.0 (a copy of the U3 sources, unchanged) and v2.1.  Returns the runner table
    {name: (kind, path)} and a provenance record."""
    v20 = WORK / 'v20_src'
    v20.mkdir(parents=True, exist_ok=True)
    src = {'java': U3 / 'src' / 'java' / 'StandaloneVerifier.java', 'rust': U3 / 'src' / 'rust' / 'verifier.rs'}
    prov = {}
    for lang, path in src.items():
        shutil.copyfile(path, v20 / path.name)
        assert sha(v20 / path.name) == sha(path)
        prov[lang + '_v20_source_sha256'] = sha(path)
        prov[lang + '_v21_source_sha256'] = sha(V21 / path.name)
    run = {}
    log(' javac v2.0 (copy of the U3 source) ...')
    run['java_v20'] = ('java', build_java(v20 / 'StandaloneVerifier.java', WORK / 'v20' / 'java'))
    log(' rustc v2.0 (copy of the U3 source) ...')
    run['rust_v20'] = ('rust', build_rust(v20 / 'verifier.rs', WORK / 'v20' / 'rust'))
    log(' javac v2.1 ...')
    run['java_v21'] = ('java', build_java(V21 / 'StandaloneVerifier.java', WORK / 'v21' / 'java'))
    log(' rustc v2.1 ...')
    run['rust_v21'] = ('rust', build_rust(V21 / 'verifier.rs', WORK / 'v21' / 'rust'))
    shipped_java, shipped_rust = U3 / 'work' / 'java' / 'classes', U3 / 'work' / 'rust' / ('verifier' + EXE)
    if (shipped_java / 'StandaloneVerifier.class').exists():
        run['java_v20_as_shipped_by_U3'] = ('java', shipped_java)
    if shipped_rust.exists():
        run['rust_v20_as_shipped_by_U3'] = ('rust', shipped_rust)
        prov['rust_v20_shipped_exe_sha256'] = sha(shipped_rust)
    jv = subprocess.run(['java', '-version'], capture_output=True)
    rv = subprocess.run(['rustc', '--version'], capture_output=True)
    prov['java'] = (jv.stderr or jv.stdout).decode('utf-8', 'replace').splitlines()[0]
    prov['javac_release'] = 21
    prov['rustc'] = rv.stdout.decode('utf-8', 'replace').strip()
    return run, prov


# ------------------------------------------------------------------ runners
def split_frames(data):
    out, i = [], 0
    while i < len(data):
        n = struct.unpack_from('>I', data, i)[0]
        out.append(data[i + 4:i + 4 + n])
        i += 4 + n
    return out


def _parts(rec):
    r = W.Rd(rec, 1)
    out = []
    while r.i < r.n:
        out.append(r.bytes())
    return out


def ref_lines(data, R):
    """Verdict lines of a Python reference (R20 or R21) for a frame stream."""
    trust, ep, out = b'', None, []
    for rec in split_frames(data):
        k, p = chr(rec[0]), _parts(rec)
        if k == 'T':
            trust = p[0]
        elif k == 'B':
            code, e = R.verify_bundle(trust, p[0], None)
            ep = e if code == W.OK else None
            out.append(str(code))
        elif k == 'C':
            out.append(R.line(*R.verify_cert(ep, p[0], p[1])))
        else:
            raise ValueError('frame kind')
    return out


def run_stream(runner, stream):
    """Verdict lines of a Java or Rust verifier for a frame file under WORK."""
    kind, path = runner
    if kind == 'java':
        cmd = ['java', '-cp', rel(path), 'StandaloneVerifier', 'stream', rel(stream)]
    else:
        cmd = [str(path), 'stream', rel(stream)]
    r = subprocess.run(cmd, cwd=WORK, capture_output=True)
    if r.returncode:
        raise RuntimeError(' '.join(cmd) + ' failed: ' + r.stderr.decode('utf-8', 'replace')[-2000:])
    return r.stdout.decode('utf-8').replace('\r', '').split('\n')[:-1]


def run_lean(cases_file, out_file):
    """The Lean executable in its four-way mode; returns (exit code, stdout, output object)."""
    r = subprocess.run([str(LEAN_EXE), 'fourway', str(cases_file), str(out_file)], capture_output=True)
    out = json.loads(Path(out_file).read_text(encoding='utf-8')) if Path(out_file).exists() else None
    return r.returncode, r.stdout.decode('utf-8', 'replace'), out
