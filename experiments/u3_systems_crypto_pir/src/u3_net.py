import sys; sys.dont_write_bytecode = True
r"""U3 network harness: starts the TLS 1.3 store / prover (a JVM of its own), the round-trip
emulators (one JVM per RTT) and the client JVM, all with relative ASCII paths under work/.

    with Net(stores) as net:
        rows = net.cells('e4', specs, rtt=20, threads=12)

Ports: 18443 server; 18444 + i relays.  The keystore is a self-signed test certificate
generated per machine with keytool; the client pins its SHA-256.
"""
import json
import os
import subprocess
import time
from pathlib import Path

import u3_common as U
import u3_harness as H

NET = U.WORK / 'java' / 'net'
TLS = U.WORK / 'tls'
STORES = U.WORK / 'stores'
PORT = 18443
SOURCES = ('StandaloneVerifier.java', 'U3Prover.java', 'U3Net.java')


def build():
    H.build_java(SOURCES, NET)


def keystore():
    ks = TLS / 'server.p12'
    if not ks.exists():
        TLS.mkdir(parents=True, exist_ok=True)
        r = subprocess.run(['keytool', '-genkeypair', '-alias', 'u3', '-keyalg', 'EC', '-groupname', 'secp256r1', '-sigalg',
                            'SHA256withECDSA', '-dname', 'CN=u3-store', '-validity', '3650', '-storetype', 'PKCS12', '-keystore',
                            'server.p12', '-storepass', 'changeit', '-keypass', 'changeit', '-ext', 'san=dns:localhost,ip:127.0.0.1'],
                           cwd=TLS, capture_output=True)
        if r.returncode:
            raise RuntimeError('keytool failed: ' + (r.stdout + r.stderr).decode('utf-8', 'replace'))
    return ks


class Net:
    def __init__(self, stores, rtts=(), port=PORT, jvm=('-Xms1g', '-Xmx4g')):
        self.stores, self.rtts, self.port, self.jvm = list(stores), list(rtts), port, jvm
        self.procs, self.ports = [], {0: port}

    def _start(self, args, tag):
        log = open(U.WORK / f'net_{tag}.log', 'w', encoding='utf-8')
        p = subprocess.Popen(['java', *self.jvm, '-cp', 'java/net', 'U3Net', *map(str, args)], cwd=U.WORK, stdout=subprocess.PIPE,
                             stderr=log)
        line = p.stdout.readline().decode('utf-8', 'replace').strip()
        if not line.startswith('READY'):
            p.kill()
            raise RuntimeError(f'{tag} did not start: {line!r}')
        self.procs.append((p, log))
        return line

    def __enter__(self):
        build()
        keystore()
        self.ready = self._start(['server', 'stores', self.port, 'tls/server.p12', *self.stores], 'server')
        for i, rtt in enumerate(self.rtts):
            self.ports[rtt] = self.port + 1 + i
            self._start(['relay', self.ports[rtt], '127.0.0.1', self.port, rtt], f'relay_{rtt}')
        return self

    def __exit__(self, *exc):
        for p, log in self.procs:
            if os.name == 'nt':                     # `java` on PATH may be a launcher: end the process tree
                subprocess.run(['taskkill', '/PID', str(p.pid), '/T', '/F'], capture_output=True)
            else:
                p.kill()
            p.wait()
            log.close()

    def cells(self, kind, specs, rtt=0, threads=4, tag='cells', timeout=3600):
        """Run cell specifications through the client JVM; returns the parsed JSON rows."""
        cf_, of = U.WORK / f'net_{tag}.cells', U.WORK / f'net_{tag}.out'
        cf_.write_text('\n'.join(specs) + '\n', encoding='utf-8')
        r = subprocess.run(['java', '-Xms512m', '-Xmx3g', '-cp', 'java/net', 'U3Net', kind, 'stores', '127.0.0.1', str(self.ports[rtt]),
                            'tls/server.p12', cf_.name, of.name, str(threads)], cwd=U.WORK, capture_output=True, timeout=timeout)
        if r.returncode:
            raise RuntimeError('client failed: ' + r.stderr.decode('utf-8', 'replace')[-2000:])
        rows = [json.loads(x) for x in of.read_text(encoding='utf-8').split('\n') if x.strip()]
        cf_.unlink()
        of.unlink()
        return rows

    def fetch(self, target, reps, rtt=0):
        r = subprocess.run(['java', '-cp', 'java/net', 'U3Net', 'fetch', '127.0.0.1', str(self.ports[rtt]), 'tls/server.p12', target,
                            str(reps)], cwd=U.WORK, capture_output=True)
        if r.returncode:
            raise RuntimeError('fetch failed: ' + r.stderr.decode('utf-8', 'replace')[-1500:])
        return json.loads(r.stdout.decode('utf-8'))


def spec(store, strategy, variant='', tls='keepalive', n=100, warm=10, label='', pad=0, pace=0, req_pad=0, var_headers=False):
    return '|'.join(str(x) for x in (store, strategy, variant, tls, n, warm, label, pad or '', pace or '', req_pad or '',
                                     'vw' if var_headers else 'fw'))
