import sys; sys.dont_write_bytecode = True
r"""U7 common layer for phase 7A: paths, the read-only import of the U1 / U2 / U3 code and of the
WIRE v2.1 reference of U5b, the builds of the Java and Rust verifiers (v2.0, v2.1, v2.2), and the
runners of the implementations.

Nothing outside 07_u7_review_seal is written.  The scratch folders of the earlier stages are
redirected into 07_u7_review_seal/work/v22 before anything can be written; the v2.0 sources of U3
and the v2.1 sources of U5b are COPIED under work/v22/src_copies before they are compiled, and every
binary lands under work/v22/bin.  The binaries shipped by U3 (03_u3_systems/work/java/classes,
03_u3_systems/work/rust/verifier.exe) are only executed, when they are there.
"""
import hashlib
import json
import os
import shutil
import struct
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
U7 = HERE.parent
PROJECT = U7.parent
U1 = PROJECT / '01_u1_theory_compiler'
U3 = PROJECT / '03_u3_systems'
U5 = PROJECT / '05_u5_lean_core'
V21 = U5 / 'v21_verifiers'
V22 = U7 / 'v22_verifiers'
WORK = U7 / 'work' / 'v22'
RESULTS = U7 / 'results'
EXE = '.exe' if os.name == 'nt' else ''
os.environ['TEMP'] = os.environ['TMP'] = r'D:\DevTools\tmp'
assert U7.name == '07_u7_review_seal' and U7 in WORK.parents
WORK.mkdir(parents=True, exist_ok=True)

for _p in (str(HERE), str(V21), str(V22), str(U3 / 'src')):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import u3_common as U  # noqa: E402  (U3, read-only; imports U2 and U1 read-only)

C, S, A = U.C, U.S, U.A
U.WORK = WORK                          # nothing of the earlier stages may be written
U.K.WORK = WORK
C.WORK = WORK / 'u1'

import u3_crypto as X  # noqa: E402
import u3_wire as W  # noqa: E402
import u3_ref as R20  # noqa: E402      the reference verifier of WIRE v2.0 (U3)
import u3_stores as ST  # noqa: E402
import u3_mutate as M  # noqa: E402
import u1_xml as XM  # noqa: E402
import u3_ref_v21 as R21  # noqa: E402  the reference verifier of WIRE v2.1 (U5b, read-only)
import u3_ref_v22 as R22  # noqa: E402  the reference verifier of WIRE v2.2 (generated here)

R_POSITION, R_QUORUM = R22.R_POSITION, R22.R_QUORUM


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
    return (r.stdout + r.stderr).decode('utf-8', 'replace')


def build_java(source, out):
    """javac --release 21 on one source file (warnings shown, not hidden), class files under `out`."""
    out.mkdir(parents=True, exist_ok=True)
    log = _run(['javac', '--release', '21', '-encoding', 'UTF-8', '-Xlint:all', '-d', rel(out, source.parent), source.name],
               source.parent)
    return out, log


def build_rust(source, out):
    """rustc -O --edition 2021 on one source file (std only), the executable under `out`."""
    out.mkdir(parents=True, exist_ok=True)
    log = _run(['rustc', '-O', '--edition', '2021', '-o', 'verifier' + EXE, rel(source, out)], out)
    return out / ('verifier' + EXE), log


def build_all(log=print):
    """Compile v2.0 (copy of the U3 sources), v2.1 (copy of the U5b sources) and v2.2.  Returns the
    runner table {name: (kind, path)} and a provenance record."""
    copies = WORK / 'src_copies'
    srcs = {'v20': {'java': U3 / 'src' / 'java' / 'StandaloneVerifier.java', 'rust': U3 / 'src' / 'rust' / 'verifier.rs'},
            'v21': {'java': V21 / 'StandaloneVerifier.java', 'rust': V21 / 'verifier.rs'},
            'v22': {'java': V22 / 'StandaloneVerifier.java', 'rust': V22 / 'verifier.rs'}}
    run, prov = {}, {'sources_sha256': {}, 'compiler_output': {}}
    for ver, d in srcs.items():
        for lang, path in d.items():
            dst = copies / ver / path.name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dst)
            assert sha(dst) == sha(path)
            prov['sources_sha256'][f'{lang}_{ver}'] = sha(path)
            log(f' {"javac" if lang == "java" else "rustc"} {ver} ...')
            if lang == 'java':
                out, out_log = build_java(dst, WORK / 'bin' / ver / 'java')
                run[f'java_{ver}'] = ('java', out)
            else:
                out, out_log = build_rust(dst, WORK / 'bin' / ver / 'rust')
                run[f'rust_{ver}'] = ('rust', out)
            prov['compiler_output'][f'{lang}_{ver}'] = out_log.strip()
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


# ------------------------------------------------------------------ streams and runners
def split_frames(data):
    out, i = [], 0
    while i < len(data):
        n = struct.unpack_from('>I', data, i)[0]
        out.append(data[i + 4:i + 4 + n])
        i += 4 + n
    return out


def parts(rec):
    r = W.Rd(rec, 1)
    out = []
    while r.i < r.n:
        out.append(r.bytes())
    return out


def pin_frame(pin=None):
    return W.frame('P') if pin is None else W.frame('P', str(pin[0]).encode('ascii'), pin[1])


def ref_lines(data, R):
    """Verdict lines of a Python reference (R20, R21 or R22) for a frame stream, with the semantics of
    the stream mode of the Java and Rust verifiers (T trust, P pin, B bundle, C certificate)."""
    trust, ep, pin, out = b'', None, None, []
    for rec in split_frames(data):
        k, p = chr(rec[0]), parts(rec)
        if k == 'T':
            trust = p[0]
        elif k == 'P':
            pin = None if not p else (int(p[0].decode('ascii')), p[1])
        elif k == 'B':
            code, e = R.verify_bundle(trust, p[0], pin)
            ep = e if code == W.OK else None
            out.append(str(code))
        elif k == 'C':
            out.append(R.line(*R.verify_cert(ep, p[0], p[1])))
        else:
            raise ValueError('frame kind ' + k)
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


# ------------------------------------------------------------------ trust anchors and witnesses
EXTRA_WITNESSES = [('w%d.u3.example/witness' % i, ST.seed('witness-%d' % i)) for i in (4, 5)]
ALL_WITNESSES = list(ST.WITNESSES) + EXTRA_WITNESSES          # (name, seed), the first three are those of U3


def trust_dict(witnesses=None, threshold=None):
    ws = ST.WITNESSES if witnesses is None else witnesses
    return {'publisher': ST.PUB_PK, 'log': {'origin': ST.ORIGIN, 'pk': ST.LOG_PK,
                                            'threshold': ST.THRESHOLD if threshold is None else threshold,
                                            'witnesses': [(n, X.ed_public(s)) for n, s in ws]}}


def trust21(witnesses=None, threshold=None):
    """Anchors of v2.0 / v2.1 (no tail)."""
    return W.enc_trust(trust_dict(witnesses, threshold))


def trust22(epoch0=0, max_faulty=0, witnesses=None, threshold=None):
    """Anchors of v2.2 (the tail with epoch0 and max_faulty)."""
    return R22.enc_trust22(trust_dict(witnesses, threshold), epoch0, max_faulty)


def sign(man, seed=None):
    return X.ed_sign(ST.PUB_SEED if seed is None else seed, W.SIGN_CONTEXT + man)


def evidence(log, index, size=None, old=None, witnesses=None):
    """Transparency evidence of the leaf `index` under a checkpoint of `size` cosigned by `witnesses`."""
    return log.evidence(index, size=size, old=old, witnesses=ST.WITNESSES if witnesses is None else witnesses)


def checkpoint_with(log, size, witnesses):
    return X.sign_checkpoint(ST.ORIGIN, size, log.tree.root(size), ST.LOG_SEED, witnesses, log.time)
