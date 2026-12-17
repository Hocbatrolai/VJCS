import sys; sys.dont_write_bytecode = True
r"""U3 harness: builds the Java and Rust verifiers, runs frame streams through the three
implementations (Python reference, Java, Rust) and compares their verdict lines.

Frames (u3_wire.frame):  T trust | P pin | B bundle | C certificate, request |
                         F bundle, certificate, request | S Ed25519 public key, message, signature
"""
import os
import struct
import subprocess
from pathlib import Path

import u3_common as U
import u3_crypto as X
import u3_ref as R
import u3_wire as W

JAVA_SRC = U.HERE / 'java'
RUST_SRC = U.HERE / 'rust' / 'verifier.rs'
CLASSES = U.WORK / 'java' / 'classes'
RUST_EXE = U.WORK / 'rust' / ('verifier.exe' if os.name == 'nt' else 'verifier')
STREAMS = U.WORK / 'streams'


def build_java(sources=('StandaloneVerifier.java',), out=CLASSES, classpath=None, src=JAVA_SRC):
    """javac --release 21 with relative ASCII paths (the JDK tools cannot take this project's
    non-ASCII absolute path on a Windows command line)."""
    out.mkdir(parents=True, exist_ok=True)
    cmd = ['javac', '--release', '21', '-encoding', 'UTF-8', '-nowarn', '-d', os.path.relpath(out, src)]
    if classpath:
        cmd += ['-cp', classpath]
    r = subprocess.run(cmd + list(sources), cwd=src, capture_output=True)
    if r.returncode:
        raise RuntimeError('javac failed:\n' + (r.stdout + r.stderr).decode('utf-8', 'replace'))
    return out


def build_rust():
    RUST_EXE.parent.mkdir(parents=True, exist_ok=True)
    r = subprocess.run(['rustc', '-O', '--edition', '2021', '-o', RUST_EXE.name, os.path.relpath(RUST_SRC, RUST_EXE.parent)],
                       cwd=RUST_EXE.parent, capture_output=True)
    if r.returncode:
        raise RuntimeError('rustc failed:\n' + (r.stdout + r.stderr).decode('utf-8', 'replace'))
    return RUST_EXE


def rel(a):
    """Arguments as ASCII paths relative to work/ (the JVM cannot take this project's
    non-ASCII absolute path on a Windows command line)."""
    if isinstance(a, Path):
        return os.path.relpath(a, U.WORK).replace('\\', '/')
    return str(a)


def run_java(args, cp=CLASSES, main='StandaloneVerifier', jvm=(), timeout=None):
    r = subprocess.run(['java', *jvm, '-cp', rel(Path(cp)), main, *map(rel, args)], cwd=U.WORK, capture_output=True, timeout=timeout)
    if r.returncode:
        raise RuntimeError('java failed: ' + r.stderr.decode('utf-8', 'replace')[-2000:])
    return r.stdout.decode('utf-8').replace('\r', '').split('\n')[:-1]


def run_rust(args, timeout=None):
    r = subprocess.run([str(RUST_EXE), *map(rel, args)], cwd=U.WORK, capture_output=True, timeout=timeout)
    if r.returncode:
        raise RuntimeError('rust failed: ' + r.stderr.decode('utf-8', 'replace')[-2000:])
    return r.stdout.decode('utf-8').replace('\r', '').split('\n')[:-1]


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


def ref_lines(data):
    """Verdict lines of the Python reference for a stream."""
    trust, pin, ep, out = b'', None, None, []
    for rec in split_frames(data):
        k, p = chr(rec[0]), parts(rec)
        if k == 'T':
            trust = p[0]
        elif k == 'P':
            pin = (int(p[0]), p[1]) if p else None
        elif k == 'B':
            code, e = R.verify_bundle(trust, p[0], pin)
            ep = e if code == W.OK else None
            out.append(str(code))
        elif k == 'C':
            out.append(R.line(*R.verify_cert(ep, p[0], p[1])))
        elif k == 'F':
            code, e = R.verify_bundle(trust, p[0], pin)
            out.append(str(code) if code != W.OK else R.line(*R.verify_cert(e, p[1], p[2])))
        elif k == 'S':
            out.append('1' if X.ed_verify(p[0], p[1], p[2]) else '0')
        else:
            raise ValueError('frame kind')
    return out


def pin_frame(pin=None):
    return W.frame('P') if pin is None else W.frame('P', str(pin[0]).encode('ascii'), pin[1])


def compare(name, data, impls=('java', 'rust'), keep=False):
    """Run one stream through the reference and the given implementations.
    Returns {'frames', 'python': lines, impl: lines, 'diff': {impl: count}}."""
    STREAMS.mkdir(parents=True, exist_ok=True)
    path = STREAMS / (name + '.frames')
    path.write_bytes(data)
    res = {'python': ref_lines(data)}
    res['frames'] = len(res['python'])
    res['diff'] = {}
    for impl in impls:
        lines = run_java(['stream', path]) if impl == 'java' else run_rust(['stream', path])
        res[impl] = lines
        res['diff'][impl] = sum(a != b for a, b in zip(lines, res['python'])) + abs(len(lines) - len(res['python']))
    if not keep:
        path.unlink()
    return res


def ref_file(path):
    """Verdict lines of the Python reference for a stream file (a worker of the process pool)."""
    return ref_lines(Path(path).read_bytes())


def run_all(path):
    """(java lines, rust lines) for a stream file."""
    return run_java(['stream', Path(path)]), run_rust(['stream', Path(path)])
