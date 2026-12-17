import sys; sys.dont_write_bytecode = True
r"""U4, Scenario A on Windows 11 today (same bundle copy): SHA-256 of the verdict lines of the Java and Rust
verifiers, and the Java provers on the 26 stores against provers_expected.txt.  Writes work/windows_scenario_a.json.

    python -I -B -X utf8 src/windows_scenario_a.py
"""
import hashlib
import json
import subprocess
import time
from pathlib import Path

U4 = Path(__file__).resolve().parent.parent
B = U4 / 'work' / 'azure_bundle'
JAVA = r'C:\Program Files\Java\jdk-24\bin\java.exe'
EXPECTED = '45e9ebf6423bf509323254e392ffcb91d45cfc4ceb8cb2033293be35a0b39223'


def run(cmd):
    r = subprocess.run(cmd, cwd=B, capture_output=True, timeout=3600)
    if r.returncode != 0:
        raise RuntimeError(r.stderr.decode('utf-8', 'replace')[-2000:])
    return r.stdout.replace(b'\r', b'')


def main():
    t0 = time.time()
    res = {'when': time.strftime('%Y-%m-%d %H:%M:%S'), 'expected_sha256': EXPECTED}
    jv = subprocess.run([JAVA, '-version'], capture_output=True, text=True).stderr.splitlines()[0]
    rv = subprocess.run(['rustc', '--version'], capture_output=True, text=True).stdout.strip()
    res['java'], res['rustc'] = jv, rv
    j = run([JAVA, '-Xmx1536m', '-cp', 'u3.jar', 'StandaloneVerifier', 'stream', 'streams/scenario_a.frames'])
    r = run([str(B / 'out_win' / 'verifier.exe'), 'stream', 'streams/scenario_a.frames'])
    exp = (B / 'streams' / 'scenario_a.expected').read_bytes()
    res['java_sha256'], res['rust_sha256'] = hashlib.sha256(j).hexdigest(), hashlib.sha256(r).hexdigest()
    res['java_lines'], res['rust_lines'] = j.count(b'\n'), r.count(b'\n')
    res['java_identical'], res['rust_identical'] = j == exp, r == exp
    bad, lines, n = [], 0, 0
    for d in sorted((B / 'stores').iterdir()):
        if not d.is_dir():
            continue
        out = run([JAVA, '-Xmx2g', '-cp', 'u3.jar', 'U3Prover', 'prove-all', 'stores/' + d.name, '100', 'S0', 'S1', 'S1D', 'S2', 'B0'])
        if out != (d / 'provers_expected.txt').read_bytes().replace(b'\r', b''):
            bad.append(d.name)
        lines += out.count(b'\n')
        n += 1
    res['stores'], res['prover_lines'], res['prover_mismatches'] = n, lines, bad
    res['pass'] = res['java_identical'] and res['rust_identical'] and not bad and res['java_sha256'] == EXPECTED
    res['seconds'] = round(time.time() - t0, 1)
    (U4 / 'work' / 'windows_scenario_a.json').write_text(json.dumps(res, indent=1), encoding='utf-8')
    print('WINDOWS_SCENARIO_A', 'PASS' if res['pass'] else 'FAIL', res['java_sha256'][:16], res['rust_sha256'][:16], n, 'stores', lines, 'lines',
          res['seconds'], 's')


if __name__ == '__main__':
    main()
