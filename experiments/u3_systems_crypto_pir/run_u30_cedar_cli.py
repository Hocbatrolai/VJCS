import sys; sys.dont_write_bytecode = True
r"""U3.0 -- the real Cedar engine (cedar-policy-cli 4.15.0) against the U2 interpreter and Cert-Hier.

Part A  the 11 official cedar-examples sets of U2: the 72 shipped requests and the request grid
        (1,522 requests, the list of 02_u2_data/run_c2_iam_cedar.py), each run through
        `cedar authorize -v` in four modes (src/u3_cedar_cli.py), compared with
          * the U2 reference interpreter (decision, erroring policies, determining policies),
          * the Cert-Hier decision at k = 2 and k = 16 (certificate checked by u1_algebra.verify);
        the U2 error figures (202 / 128 / 27) recounted from the engine's own output.
Part B  leaf parity: every (leaf expression, request) pair of the U2 compiler against
        `cedar evaluate` -- the leaf evaluator is what U2 shared between interpreter and compiler.
Part C  extended cases written here (work/cedar/ext): 180+ expression probes on ip, decimal,
        datetime, duration, long arithmetic, like, has, is, in, sets, tags; five policy sets
        (deep diamond hierarchy, missing context keys, ip / decimal, datetime / duration,
        arithmetic and type errors) with request grids; the same three-way comparison, plus
        Cert-Hier with the leaves evaluated by the real engine.

Output: results/u3_e1_cedar_live_cli_parity.json      Run: python -I -B -X utf8 run_u30_cedar_cli.py [quick]
Nothing is written outside 03_u3_systems; cedar-examples is only read (no git, no cd).
"""
import collections
import json
import random
import re
import shutil
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u3_common as U  # noqa: E402
import u3_cedar_cli as L  # noqa: E402

K, C, S, A = U.K, U.C, U.S, U.A
X, CO = L.X, L.CO
QUICK = 'quick' in sys.argv[1:]
OUT = U.RESULTS / ('u3_e1_cedar_live_cli_parity_quick.json' if QUICK else 'u3_e1_cedar_live_cli_parity.json')
N_GRID = 150 if QUICK else 1500
NAME = {U.P: 'Allow', U.D: 'Deny'}
LETTER = {'Allow': 'A', 'Deny': 'D', None: 'R', 'refused': 'R', 'crash': 'X'}
Counter = collections.Counter


def vec(xs):
    return ''.join(LETTER.get(x, '?') for x in xs)


def err_stats(rows, eff):
    """rows: (decision or None, erroring policy ids).  The three U2 figures on decided requests."""
    c = Counter(decided=0, requests_with_a_policy_error=0, requests_with_a_forbid_skipped_by_error=0,
                allow_while_a_forbid_was_skipped=0)
    for dec, errs in rows:
        if dec is None:
            continue
        ef = [p for p in errs if eff.get(p) == 'forbid']
        c['decided'] += 1
        c['requests_with_a_policy_error'] += bool(errs)
        c['requests_with_a_forbid_skipped_by_error'] += bool(ef)
        c['allow_while_a_forbid_was_skipped'] += bool(ef) and dec == 'Allow'
    return dict(c)


def cert_run(e, req, view):
    d, _, run, _ = S.prove(e, req, 'S1')
    cert = e.certificate(run.cut, req, d, run.read)
    ok, _ = A.verify(cert, e.manifest(), view)
    return NAME.get(d, str(d)), ok, e.cost(run.cut.opened, run.read)


# ====================================================================== Part A and B: official sets
def official(name):
    t0 = time.time()
    b = L.Bench(name, N_GRID)
    case, n = b.case, len(b.reqs)
    eff = {p.pid: p.effect for p in case.policies}
    orc = [CO.authorize(case.policies, r, case.store) for r in b.reqs]      # (decision, permits, forbids, errors)
    cli = {m: L.pmap(lambda i, m=m: b.authorize(m, i), range(n)) for m in L.MODES}
    row = {'policies': len(case.policies), 'permit': sum(p.effect == 'permit' for p in case.policies),
           'forbid': sum(p.effect == 'forbid' for p in case.policies), 'template_links': len(case.links),
           'entities': len(case.store.attrs), 'requests': n, 'shipped_requests': len(b.shipped),
           'grid_requests': n - len(b.shipped), 'upstream_run_sh_passes_schema': name not in L.UPSTREAM_NO_SCHEMA}
    # raw checkout bytes: does the engine parse the policy file as it lies on this disk (CRLF)?
    raw = (X.ROOT / X.CASES[name][0] / X.CASES[name][1]).read_bytes()
    (b.dir / 'policies_as_checked_out.cedar').write_bytes(raw)
    code_raw, text_raw = L.cedar(['check-parse', '--policies', 'policies_as_checked_out.cedar'], b.dir)
    code_lf, _ = L.cedar(['check-parse', '--policies', 'policies.cedar'], b.dir)
    row['checkout'] = {'policy_file_has_crlf': b'\r\n' in raw, 'engine_parses_checked_out_bytes': code_raw == 0,
                       'engine_parses_lf_bytes': code_lf == 0,
                       'refusal': None if code_raw == 0 else L.refusal_class(text_raw)[1]}
    row['oracle'] = dict(Counter(o[0] for o in orc)) | err_stats([(o[0], o[3]) for o in orc], eff)
    row['cli'] = {}
    for m, res in cli.items():
        dec = [r for r in res if r['decision'] is not None]
        mm = [i for i, (r, o) in enumerate(zip(res, orc)) if r['decision'] is not None and r['decision'] != o[0]]
        em = [i for i, (r, o) in enumerate(zip(res, orc)) if r['decision'] is not None and r['errors'] != sorted(o[3])]
        dm = [i for i, (r, o) in enumerate(zip(res, orc)) if r['decision'] is not None
              and r['due'] != sorted(o[1] if o[0] == 'Allow' else o[2])]
        row['cli'][m] = {
            'exit_codes': {str(k): v for k, v in sorted(Counter(r['exit'] for r in res).items())},
            'decided': len(dec), 'Allow': sum(r['decision'] == 'Allow' for r in dec),
            'Deny': sum(r['decision'] == 'Deny' for r in dec), 'refused': n - len(dec),
            'refusals': dict(Counter(r['refusal'][0] for r in res if r['refusal'])),
            'decision_mismatch_vs_oracle': len(mm), 'error_set_mismatch_vs_oracle': len(em),
            'determining_policies_mismatch_vs_oracle': len(dm), 'first_mismatches': (mm or em or dm)[:5],
            'errors': err_stats([(r['decision'], r['errors']) for r in res], eff),
            'shipped_matching_expected': sum(cli[m][i]['decision'] == exp for i, (_, exp, _) in enumerate(b.shipped))}
    chk = L.pmap(lambda i: b.authorize('schema_request_check', i), range(n))
    row['schema_request_check'] = {'accepted': sum(r['decision'] is not None for r in chk),
                                   'refused': sum(r['decision'] is None for r in chk),
                                   'refusals': dict(Counter(r['refusal'][0] for r in chk if r['refusal']))}
    up = 'schema' if row['upstream_run_sh_passes_schema'] else 'noschema_asis'
    row['shipped_matching_expected_upstream_invocation'] = row['cli'][up]['shipped_matching_expected']
    row['refused_only_by_request_validation'] = sum(a['decision'] is None and v['decision'] is not None
                                                    for a, v in zip(cli['schema'], cli['schema_noval']))
    # what the schema-mode engine does with the requests behind the U2 error figures
    cross = {}
    for tag, pick in (('requests_with_a_policy_error', lambda o: bool(o[3])),
                      ('requests_with_a_forbid_skipped_by_error', lambda o: any(eff[p] == 'forbid' for p in o[3])),
                      ('allow_while_a_forbid_was_skipped',
                       lambda o: o[0] == 'Allow' and any(eff[p] == 'forbid' for p in o[3]))):
        idx = [i for i, o in enumerate(orc) if pick(o)]
        cross[tag] = {'requests': len(idx)}
        for m in ('schema', 'schema_noval'):
            cross[tag][m] = dict(Counter(cli[m][i]['decision'] or ('refused:' + cli[m][i]['refusal'][0]) for i in idx))
        cross[tag]['schema_request_check'] = dict(Counter(
            'request accepted' if chk[i]['decision'] else ('refused:' + chk[i]['refusal'][0]) for i in idx))
    row['error_requests_under_schema'] = cross
    idx = [i for i, o in enumerate(orc) if o[0] == 'Allow' and any(eff[p] == 'forbid' for p in o[3])]
    row['allow_while_a_forbid_was_skipped_examples'] = [
        {'request': b.raw[i], 'skipped_forbid': [p for p in orc[i][3] if eff[p] == 'forbid'],
         'engine_plain': {'decision': cli['plain'][i]['decision'], 'due': cli['plain'][i]['due'],
                          'errors': cli['plain'][i]['error_text']},
         'engine_schema': cli['schema'][i]['decision'] or ('refused: ' + cli['schema'][i]['refusal'][1]),
         'engine_schema_request_check': 'request accepted' if chk[i]['decision'] else ('refused: ' + chk[i]['refusal'][1])}
        for i in idx[:3]]
    # ---- Cert-Hier
    tree = X.policy_tree(name, case.policies)
    cvec = {}
    for k in (2, 16):
        e = X.engine(tree, k)
        decs, rej, pages = [], 0, 0
        for r in b.reqs:
            ctx = X.CedarCtx(case.store, r)
            d, ok, cost = cert_run(e, K.DReq(ctx), K.View(ctx))
            decs.append(d)
            rej += not ok
            pages += cost
        cvec[k] = decs
        row[f'cert_k{k}'] = {
            'index_pages': len(e.pages), 'mean_pages_S1': round(pages / n, 3), 'certificates_rejected': rej,
            'mismatch_vs_oracle': sum(d != o[0] for d, o in zip(decs, orc)),
            'mismatch_vs_cli_plain': sum(r['decision'] is not None and d != r['decision'] for d, r in zip(decs, cli['plain'])),
            'compared_with_cli_plain': sum(r['decision'] is not None for r in cli['plain']),
            'mismatch_vs_cli_schema': sum(r['decision'] is not None and d != r['decision'] for d, r in zip(decs, cli['schema'])),
            'compared_with_cli_schema': sum(r['decision'] is not None for r in cli['schema'])}
    # ---- leaf parity (Part B)
    leaves = sorted(K.spec_of(k)[1] for k in tree.keys if K.spec_of(k)[0] == 'cl')
    pairs = [(i, t) for i in range(n) for t in leaves]
    if QUICK:
        pairs = random.Random(U.SEED).sample(pairs, min(len(pairs), 300))
    ctxs = {}
    u2 = []
    for i, t in pairs:
        ctx = ctxs.get(i) or ctxs.setdefault(i, X.CedarCtx(case.store, b.reqs[i]))
        u2.append(K.derive(['cl', t], ctx)[0])
    eng = L.pmap(lambda p: b.evaluate(*p), pairs)
    bad = [(p, u, g) for p, u, g in zip(pairs, u2, eng) if u != g[0]]
    row['leaf'] = {'leaf_keys': len(leaves), 'pairs': len(pairs), 'mismatches': len(bad),
                   'u2_bags': dict(Counter(u2)), 'engine': dict(Counter(g[1] for g in eng)),
                   'first_mismatches': [{'request': b.raw[p[0]], 'leaf': p[1], 'u2': u, 'engine': g} for p, u, g in bad[:5]]}
    row['vectors'] = {'oracle': vec(o[0] for o in orc), 'cert_k2': vec(cvec[2]), 'cert_k16': vec(cvec[16])} | {
        'cli_' + m: vec(r['decision'] for r in res) for m, res in cli.items()}
    row['seconds'] = round(time.time() - t0, 1)
    print(name, n, {m: row['cli'][m]['exit_codes'] for m in L.MODES}, 'plain mm', row['cli']['plain']['decision_mismatch_vs_oracle'],
          row['cli']['plain']['error_set_mismatch_vs_oracle'], 'cert', row['cert_k2']['mismatch_vs_cli_plain'],
          row['cert_k16']['mismatch_vs_cli_plain'], 'leaf', row['leaf']['pairs'], row['leaf']['mismatches'], row['seconds'], 's', flush=True)
    return row, leaves


# ====================================================================== Part C: extended cases
def ent(t, i, parents=(), _tags=None, **attrs):
    e = {'uid': {'type': t, 'id': i}, 'attrs': attrs, 'parents': [{'type': p[0], 'id': p[1]} for p in parents]}
    if _tags:
        e['tags'] = _tags
    return e


def IP(s):
    return {'__extn': {'fn': 'ip', 'arg': s}}


def DEC(s):
    return {'__extn': {'fn': 'decimal', 'arg': s}}


def DT(s):
    return {'__extn': {'fn': 'datetime', 'arg': s}}


def DUR(s):
    return {'__extn': {'fn': 'duration', 'arg': s}}


def REF(t, i):
    return {'__entity': {'type': t, 'id': i}}


BIG, SMALL = 9223372036854775807, -9223372036854775808
PROBE_ENT = [
    ent('User', 'a', [('Group', 'g')], age=30, name='alice', limit=DEC('500.0'), home=IP('10.1.2.3'), boss=REF('User', 'b'),
        tags=['x', 'y'], rec={'k': 1}),
    ent('User', 'b', age=41),
    ent('Group', 'g'),
    ent('Doc', 'd', _tags={'env': 'prod', 'n': 3}, owner=REF('User', 'a')),
]
PROBE_REQ = {'principal': 'User::"a"', 'action': 'Action::"view"', 'resource': 'Doc::"d"',
             'context': {'n': 5, 's': 'hello', 'big': BIG, 'small': SMALL, 'ip4': IP('192.168.1.10'), 'ip6': IP('2001:db8::1'),
                         'dec': DEC('12.3400'), 't': DT('2025-03-05T10:15:30.500Z'), 'dur': DUR('1d2h3m4s5ms'), 'flag': True,
                         'lst': [1, 2, 3], 'rec': {'a': {'b': 1}}}}
PROBES = {
    'ip': [
        'ip("10.0.0.1").isInRange(ip("10.0.0.0/8"))', 'ip("10.0.0.1/8") == ip("10.0.0.0/8")', 'ip("10.0.0.1") == ip("10.0.0.1/32")',
        'ip("10.0.0.1/24").isInRange(ip("10.0.0.200/24"))', 'ip("10.0.0.0/8").isInRange(ip("10.0.0.0/16"))',
        'ip("10.0.0.0/16").isInRange(ip("10.0.0.0/8"))', 'ip("127.0.0.1").isLoopback()', 'ip("127.0.0.1/8").isLoopback()',
        'ip("127.0.0.0/7").isLoopback()', 'ip("::1").isLoopback()', 'ip("::1/127").isLoopback()', 'ip("224.0.0.1").isMulticast()',
        'ip("224.0.0.0/3").isMulticast()', 'ip("239.255.255.255").isMulticast()', 'ip("ff02::1").isMulticast()',
        'ip("ff00::/7").isMulticast()', 'ip("::ffff:1.2.3.4").isIpv6()', 'ip("::ffff:102:304").isIpv4()',
        'ip("::ffff:102:304").isIpv6()', 'ip("::ffff:7f00:1").isLoopback()', 'ip("::ffff:e000:1").isMulticast()',
        'ip("010.0.0.1").isIpv4()', 'ip("10.0.0.1/33").isIpv4()', 'ip("10.0.0").isIpv4()', 'ip("10.0.0.1/").isIpv4()',
        'ip("1.2.3.4/032").isIpv4()', 'ip("1.2.3.4/+8").isIpv4()', 'ip(" 10.0.0.1").isIpv4()', 'ip("10.0.0.1 ").isIpv4()',
        'ip("::/0").isIpv6()', 'ip("0.0.0.0/0").isIpv4()', 'ip("10.0.0.1").isInRange(ip("::/0"))', 'ip("FE80::1").isIpv6()',
        'ip("fe80::1%eth0").isIpv6()', 'ip("1::2::3").isIpv6()', 'ip("10.0.0.1/255.0.0.0").isInRange(ip("10.0.0.0/8"))',
        'ip("10.0.0.1/0.0.0.255").isIpv4()', 'ip("256.0.0.1").isIpv4()', 'ip("1.2.3.4.5").isIpv4()', 'ip("0x10.0.0.1").isIpv4()',
        'ip("::1/129").isIpv6()', 'ip("2001:db8::1/64") == ip("2001:db8::/64")', 'ip("2001:DB8::1") == ip("2001:db8::1")',
        'ip("2001:db8:0:0:0:0:0:1") == ip("2001:db8::1")', 'ip("192.168.1.10") == context.ip4',
        'context.ip4.isInRange(ip("192.168.0.0/16"))', 'ip("192.168.1.10").isInRange(context.ip4)',
        'context.ip4 < ip("192.168.1.11")', 'context.ip6.isInRange(ip("2001:db8::/32"))', 'context.ip4.isInRange(context.ip6)',
        'principal.home.isInRange(ip("10.0.0.0/8"))', 'ip("10.0.0.0/8").isInRange(ip("10.0.0.1/8"))',
        'ip("10.0.0.1").isInRange(ip("10.0.0.1"))', 'ip("10.0.0.1").isLoopback(1)', 'ip(context.s).isIpv4()',
        'ip("１０.0.0.1").isIpv4()'],
    'decimal': [
        'decimal("1.23").lessThan(decimal("1.3"))', 'decimal("1.0") == decimal("1.00")', 'decimal("-0.0") == decimal("0.0")',
        'decimal("1.23456").lessThan(decimal("2.0"))', 'decimal("1").lessThan(decimal("2.0"))', 'decimal("1.").lessThan(decimal("2.0"))',
        'decimal(".5").lessThan(decimal("2.0"))', 'decimal("+1.5").lessThan(decimal("2.0"))',
        'decimal("922337203685477.5807").greaterThan(decimal("0.0"))', 'decimal("922337203685477.5808").greaterThan(decimal("0.0"))',
        'decimal("-922337203685477.5808").lessThan(decimal("0.0"))', 'decimal("-922337203685477.5809").lessThan(decimal("0.0"))',
        'decimal("99999999999999999999.0").greaterThan(decimal("0.0"))', 'decimal("1e2").greaterThan(decimal("0.0"))',
        'decimal("0001.5") == decimal("1.5")', 'decimal("1.5") < decimal("2.5")', 'context.dec.greaterThanOrEqual(decimal("12.34"))',
        'context.dec == decimal("12.34")', 'decimal("1.5").lessThan(2)', 'decimal("١.٥").lessThan(decimal("2.0"))',
        'decimal("1.5 ").lessThan(decimal("2.0"))', 'decimal("-1.5").lessThanOrEqual(decimal("-1.5000"))',
        'decimal("1.5").greaterThan(decimal("1.4999"))', 'principal.limit.greaterThan(context.dec)', 'decimal("1_0.5").lessThan(decimal("2.0"))',
        'decimal("--1.5").lessThan(decimal("2.0"))', 'decimal("1.5").lessThan(decimal("2.0"), decimal("3.0"))'],
    'datetime': [
        'datetime("2024-10-15") < datetime("2024-10-16")', 'datetime("2024-10-15T11:35:00Z") == datetime("2024-10-15T11:35:00.000Z")',
        'datetime("2024-10-15T11:35:00+0530") == datetime("2024-10-15T06:05:00Z")',
        'datetime("2024-10-15T11:35:00.000-0100") == datetime("2024-10-15T12:35:00Z")', 'datetime("2024-02-30") < datetime("2024-03-01")',
        'datetime("2024-02-29") < datetime("2024-03-01")', 'datetime("2023-02-29") < datetime("2024-03-01")',
        'datetime("2024-13-01") < datetime("2025-01-01")', 'datetime("2024-10-15T24:00:00Z") > datetime("2024-10-15")',
        'datetime("2024-10-15T23:59:60Z") > datetime("2024-10-15")', 'datetime("2024-10-15T11:35Z") > datetime("2024-10-15")',
        'datetime("2024-10-15T11:35:00") > datetime("2024-10-15")', 'datetime("2024-10-15T11:35:00+2400") < datetime("2024-10-15")',
        'datetime("2024-10-15T11:35:00+0060") < datetime("2024-10-16")', 'datetime("2024-10-15T11:35:00+2359") < datetime("2024-10-16")',
        'datetime("2024-10-15T11:35:00+05:30") < datetime("2024-10-16")', 'datetime("2024-10-15 11:35:00Z") > datetime("2024-10-15")',
        'datetime("0000-01-01") < datetime("0001-01-01")', 'datetime("9999-12-31T23:59:59.999Z") > datetime("2024-01-01")',
        'datetime("10000-01-01") > datetime("2024-01-01")', 'datetime("2024-10-15T11:35:00.1Z") > datetime("2024-10-15")',
        'datetime("2024-10-15T11:35:00.1234Z") > datetime("2024-10-15")', 'datetime("2024-1-5") < datetime("2024-10-16")',
        'datetime("2024-10-15").toDate() == datetime("2024-10-15")', 'datetime("2024-10-15T11:35:00Z").toTime() == duration("11h35m")',
        'datetime("1969-12-31T23:00:00Z").toTime() == duration("23h")', 'datetime("1969-12-31T23:00:00Z").toDate() == datetime("1969-12-31")',
        'datetime("1969-12-31T23:00:00Z") < datetime("1970-01-01")', 'datetime("2024-10-15").offset(duration("1d")) == datetime("2024-10-16")',
        'datetime("2024-10-16").durationSince(datetime("2024-10-15")) == duration("24h")',
        'datetime("2024-10-15").durationSince(datetime("2024-10-16")).toDays() == -1', 'datetime("2024-10-15") == datetime("2024-10-15T00:00:00Z")',
        'datetime("2024-10-15T00:00:00+0000") == datetime("2024-10-15T00:00:00Z")', 'context.t > datetime("2025-03-05")',
        'context.t.toTime() == duration("10h15m30s500ms")', 'context.t < context.dur', 'context.t.offset(context.dur) > context.t',
        'datetime("2024-10-15").offset(1) > context.t', 'datetime("2024-10-15") < "2024-10-16"', 'datetime(context.s) > context.t',
        'datetime("２０２４-10-15") < datetime("2024-10-16")', 'datetime("9999-12-31T23:59:59.999Z").offset(duration("300000000000d")) > context.t'],
    'duration': [
        'duration("1d2h3m4s5ms").toMilliseconds() == 93784005', 'duration("-1d12h").toHours() == -36', 'duration("-36h").toDays() == -1',
        'duration("90m").toHours() == 1', 'duration("-90m").toHours() == -1', 'duration("1h1d").toHours() == 25',
        'duration("").toMilliseconds() == 0', 'duration("-").toMilliseconds() == 0', 'duration("1d1d").toDays() == 2',
        'duration("1.5h").toMinutes() == 90', 'duration("5ms") < duration("1s")', 'duration("1m") == duration("60s")',
        'duration("60000ms") == duration("1m")', 'duration("1D").toDays() == 1', 'duration("+1d").toDays() == 1',
        'duration("9223372036854775807ms").toMilliseconds() > 0', 'duration("9223372036854775808ms").toMilliseconds() > 0',
        'duration("106751991168d").toDays() > 0', 'duration("-9223372036854775808ms").toMilliseconds() < 0',
        'duration("1m1ms").toMilliseconds() == 60001', 'duration("1ms1s").toMilliseconds() == 1001', 'duration("0d").toDays() == 0',
        'duration("1h").toMinutes() == 60', 'duration("59s999ms").toMinutes() == 0', 'context.dur.toSeconds() == 93784',
        'context.dur > duration("1d")', 'duration("1d") + duration("1d") == duration("2d")', 'duration("1 d").toDays() == 1',
        'duration("١d").toDays() == 1', 'duration("d").toDays() == 0', 'duration("1s").toDays(1) == 0'],
    'long': [
        '9223372036854775807 + 1 > 0', 'context.big + 1 > 0', 'context.small - 1 < 0', 'context.big * 2 > 0', '-context.small > 0',
        '9223372036854775808 > 0', '-9223372036854775808 < 0', '-9223372036854775809 < 0', '3 * context.n == 15',
        'context.n * context.n == 25', '7 - 10 == -3', '1 + 2 * 3 == 7', '2 * 3 + 1 == 7', '10 - 2 - 3 == 5', '--5 == 5',
        'context.big - context.small > 0', 'context.small * -1 > 0', 'context.big + context.small == -1', '0 * context.big == 0',
        'context.n + context.s == 5', 'context.n < context.s', '1 < 2 && 2 <= 2 && 3 > 2 && 3 >= 3', '1 == 1.0'],
    'types': [
        '1 == "1"', '"a" < "b"', 'true < false', '[1, 2] == [2, 1, 1]', '{"a": 1} == {"a": 1}', '{"a": 1} == {"a": 1, "b": 2}',
        'context.rec == {"a": {"b": 1}}', 'context.lst.contains(2)', 'context.lst.containsAll([1, 3])', 'context.lst.containsAny([9, 3])',
        '[].isEmpty()', 'context.lst.isEmpty()', 'context.s.contains("h")', '[1, "a"].contains("a")', '[1, [2]].contains([2])',
        'context.lst.containsAll(2)', 'context.lst.containsAny([])', 'context.lst.containsAll([])', 'principal == User::"a"',
        'principal == Group::"g"', 'principal in Group::"g"', 'principal in [Group::"g", Group::"zz"]', 'principal in principal',
        'principal in "g"', 'principal in []', 'principal in [Group::"g", 1]', 'User::"ghost" in Group::"g"', 'User::"ghost" in User::"ghost"',
        'principal is User', 'principal is Group', 'principal is User in Group::"g"', 'principal is Nope', 'context.s is User',
        'resource.owner == principal', 'resource.owner.age == 30', 'principal.boss.name == "b"', 'principal.boss.age == 41',
        'principal has age', 'principal has "age"', 'principal has nope', 'User::"ghost" has age', 'User::"ghost".age == 1',
        'context has rec.a.b', 'context has rec.a.zz', 'context has zz.a.b', 'context has rec && context.rec has a', 'context.s has a',
        'context.rec.a.b == 1', 'context["rec"]["a"]["b"] == 1', 'principal.rec.k == 1', 'principal.tags.contains("x")',
        'context.missing == 1', 'context has missing && context.missing == 1', 'if context.flag then 1 == 1 else 1 + "a" == 2',
        'if context.n then true else false', 'false && (1 + "a" == 2)', 'true || (1 + "a" == 2)', 'true && 5', 'false || "x"',
        '(1 + "a" == 2) && false', '!context.flag', '!!context.flag', '!context.n', 'context.flag == true', 'context.flag && context.flag',
        'true && (false || true)', 'principal.name == "alice" && context.n == 5'],
    'like': [
        'principal.name like "al*"', '"a*c" like "a\\*c"', '"abc" like "a\\*c"', 'context.s like "*ll*"', 'context.s like "h?llo"',
        'context.n like "5"', '"héllo" like "h*o"', '"" like "*"', '"" like ""', '"a\\nb" like "a*b"', '"abc" like "a*b*c*"',
        '"abc" like "*a*b*c"', '"ABC" like "abc"', '"a\\\\b" like "a\\\\b"', '"aXb" like "a*b" && "ab" like "a*b"',
        '"\\u{1F600}x" like "*x"', '"x*" like "x\\*"', '"**" like "\\*\\*"', '"abc" like "a**c"'],
    'tags': [
        'resource.hasTag("env")', 'resource.getTag("env") == "prod"', 'resource.getTag("zz") == "x"', 'principal.hasTag("x")',
        'resource.hasTag(context.s)', 'resource.getTag("n") == 3', 'resource.hasTag(1)', 'context.rec.hasTag("a")',
        'User::"ghost".hasTag("x")', 'resource.hasTag("env") && resource.getTag("env") like "pr*"'],
}

EXT_SETS = {}
EXT_SETS['deep_hierarchy'] = {
    'policies': '''@id("p-top") permit (principal in Group::"g7", action in Action::"any", resource in Folder::"f7");
@id("f-write") forbid (principal in Group::"g2b", action == Action::"write", resource in Folder::"f3");
@id("p-g3") permit (principal in Group::"g3", action in [Action::"readish", Action::"write"], resource);
@id("f-x1") forbid (principal, action, resource in Folder::"f5") when { principal in Group::"x1" };
@id("p-del") permit (principal is User in Group::"g5", action == Action::"delete", resource is Doc in Folder::"f2");
@id("p-home") permit (principal, action == Action::"read", resource) when { resource in principal.home_folder };
@id("f-g1-any") forbid (principal == Group::"g1", action in Action::"any", resource);
''',
    'entities': [
        ent('User', 'u0', [('Group', 'g1')]), ent('User', 'u1', [('Group', 'g4')]), ent('User', 'u2', home_folder=REF('Folder', 'f6')),
        ent('User', 'u3', [('Group', 'g2b'), ('Group', 'x1')]), ent('User', 'u4', [('Group', 'g7')]),
        ent('Group', 'g1', [('Group', 'g2a'), ('Group', 'g2b')]), ent('Group', 'g2a', [('Group', 'g3')]),
        ent('Group', 'g2b', [('Group', 'g3')]), ent('Group', 'g3', [('Group', 'g4')]), ent('Group', 'g4', [('Group', 'g5')]),
        ent('Group', 'g5', [('Group', 'g6')]), ent('Group', 'g6', [('Group', 'g7')]), ent('Group', 'g7'), ent('Group', 'x1'),
        ent('Doc', 'd0', [('Folder', 'f1')]), ent('Doc', 'd1', [('Folder', 'f3')]), ent('Doc', 'd2'),
        ent('Doc', 'd3', [('Folder', 'f6'), ('Folder', 'fx')]), ent('Folder', 'fx', [('Folder', 'f2')]),
        ent('Folder', 'f1', [('Folder', 'f2')]), ent('Folder', 'f2', [('Folder', 'f3')]), ent('Folder', 'f3', [('Folder', 'f4')]),
        ent('Folder', 'f4', [('Folder', 'f5')]), ent('Folder', 'f5', [('Folder', 'f6')]), ent('Folder', 'f6', [('Folder', 'f7')]),
        ent('Folder', 'f7'), ent('Action', 'read', [('Action', 'readish')]), ent('Action', 'readish', [('Action', 'any')]),
        ent('Action', 'write', [('Action', 'any')]), ent('Action', 'any'), ent('Action', 'delete')],
    'grid': (['User::"u0"', 'User::"u1"', 'User::"u2"', 'User::"u3"', 'User::"u4"', 'User::"ghost"', 'Group::"g1"'],
             ['Action::"read"', 'Action::"write"', 'Action::"delete"', 'Action::"readish"', 'Action::"any"', 'Action::"other"'],
             ['Doc::"d0"', 'Doc::"d1"', 'Doc::"d2"', 'Doc::"d3"', 'Doc::"ghost"', 'Folder::"f4"'], [{}]),
}
EXT_SETS['missing_context'] = {
    'policies': '''@id("p-mfa") permit (principal, action == Action::"view", resource) when { context.mfa };
@id("p-role") permit (principal, action == Action::"view", resource) when { context has role && context.role == "admin" };
@id("f-consent") forbid (principal, action == Action::"view", resource) unless { context.consent.given };
@id("f-risk") forbid (principal, action == Action::"edit", resource) when { context.risk > 5 };
@id("p-edit") permit (principal, action == Action::"edit", resource) unless { context.locked };
@id("p-owner") permit (principal, action == Action::"edit", resource) when { resource.owner == principal };
@id("f-tags") forbid (principal, action, resource) when { context.tags.contains("blocked") };
@id("p-pub") permit (principal, action == Action::"list", resource) when { resource has public && resource.public };
@id("f-guard") forbid (principal, action == Action::"list", resource) when { context has consent && !context.consent.given };
@id("p-if") permit (principal, action == Action::"list", resource) when { if context has mfa then context.mfa else false };
''',
    'entities': [ent('User', 'a'), ent('User', 'b'), ent('Doc', 'x', owner=REF('User', 'a'), public=False), ent('Doc', 'y', public=True)],
    'grid': (['User::"a"', 'User::"b"'], ['Action::"view"', 'Action::"edit"', 'Action::"list"'], ['Doc::"x"', 'Doc::"y"'],
             [{}, {'mfa': True}, {'mfa': False}, {'mfa': 'yes'}, {'role': 'admin'}, {'role': 'user', 'mfa': True},
              {'consent': {'given': True}, 'mfa': True}, {'consent': {'given': False}, 'mfa': True}, {'consent': {}, 'mfa': True},
              {'consent': {'given': 'no'}, 'mfa': True}, {'risk': 9}, {'risk': 'high'}, {'risk': 1, 'locked': True},
              {'locked': False, 'risk': 1}, {'locked': 0}, {'tags': ['blocked'], 'mfa': True, 'consent': {'given': True}},
              {'tags': 'blocked', 'mfa': True, 'consent': {'given': True}}, {'tags': [], 'mfa': True, 'consent': {'given': True}}]),
}
_SRC = [IP('10.1.2.3'), IP('127.0.0.1'), IP('127.0.0.1/8'), IP('126.0.0.0/7'), IP('224.0.0.5'), IP('224.0.0.0/3'), IP('2001:db8::1'),
        IP('::1'), IP('10.0.0.0/8'), IP('10.0.0.0/7'), IP('192.168.1.7/24'), IP('192.168.1.1/24'), IP('192.168.1.0/24'),
        IP('0.0.0.0/0'), IP('::ffff:7f00:1'), '10.1.2.3', None]
_AMT = [DEC('10.5'), DEC('500.0'), DEC('500.0001'), DEC('1000.0'), DEC('1000.0001'), DEC('-0.0001'), DEC('0.5'), '10.5', None]
EXT_SETS['ip_decimal'] = {
    'policies': '''@id("p-lan") permit (principal, action == Action::"connect", resource) when { context.src.isInRange(ip("10.0.0.0/8")) };
@id("f-loop") forbid (principal, action == Action::"connect", resource) when { context.src.isLoopback() };
@id("f-multi") forbid (principal, action == Action::"connect", resource) when { context.src.isMulticast() };
@id("p-v6") permit (principal, action == Action::"connect", resource) when { context.src.isIpv6() && context.src.isInRange(ip("2001:db8::/32")) };
@id("p-home") permit (principal, action == Action::"connect", resource) when { context.src == principal.home };
@id("p-exact") permit (principal, action == Action::"probe", resource) when { context.src == ip("192.168.1.1/24") };
@id("p-range") permit (principal, action == Action::"probe", resource) when { ip("192.168.1.77").isInRange(context.src) };
@id("f-mapped") forbid (principal, action == Action::"probe", resource) when { context.src.isLoopback() };
@id("p-pay") permit (principal, action == Action::"pay", resource) when { context.amount.lessThanOrEqual(principal.limit) };
@id("f-big") forbid (principal, action == Action::"pay", resource) when { context.amount.greaterThan(decimal("1000.0")) };
@id("f-neg") forbid (principal, action == Action::"pay", resource) when { context.amount.lessThan(decimal("0.0")) };
''',
    'entities': [ent('User', 'a', limit=DEC('500.0'), home=IP('10.1.2.3')), ent('User', 'b', limit=DEC('0.5'), home=IP('192.168.1.1')),
                 ent('User', 'c'), ent('Host', 'h')],
    'requests': [{'principal': p, 'action': a, 'resource': 'Host::"h"', 'context': ({} if s is None else {'src': s})}
                 for p in ('User::"a"', 'User::"b"', 'User::"c"') for a in ('Action::"connect"', 'Action::"probe"') for s in _SRC]
    + [{'principal': p, 'action': 'Action::"pay"', 'resource': 'Host::"h"', 'context': ({} if m is None else {'amount': m})}
       for p in ('User::"a"', 'User::"b"', 'User::"c"') for m in _AMT]
    + [{'principal': 'User::"a"', 'action': a, 'resource': 'Host::"h"', 'context': c} for a, c in (
        ('Action::"connect"', {'src': IP('300.1.1.1')}), ('Action::"connect"', {'src': IP('::ffff:10.1.2.3')}),
        ('Action::"connect"', {'src': IP('010.1.2.3')}), ('Action::"connect"', {'src': IP('10.1.2.3/255.0.0.0')}),
        ('Action::"connect"', {'src': IP('10.1.2.3/08')}), ('Action::"pay"', {'amount': DEC('1.23456')}),
        ('Action::"pay"', {'amount': DEC('922337203685477.5808')}), ('Action::"pay"', {'amount': DEC('10')}),
        ('Action::"pay"', {'amount': DEC('١٠.٥')}))],
}
_NOW = [DT('2025-03-05'), DT('2025-03-08'), DT('2025-03-08T00:00:00Z'), DT('2025-03-07T23:59:59.999Z'), DT('2024-12-31T23:59:59Z'),
        DT('2025-12-31T23:59:59Z'), DT('2025-05-01T10:15:00+0200'), DT('2025-05-01T10:15:00-0930'), DT('1969-12-31T23:00:00Z'),
        DT('2025-05-01T08:59:59.999Z'), DT('2025-05-01T17:30:00.000Z'), '2025-03-05', None]
_GRACE = [DUR('2d'), DUR('1d23h59m59s999ms'), DUR('25h'), DUR('-3d'), DUR('1d1h'), None]
EXT_SETS['datetime_duration'] = {
    'policies': '''@id("p-window") permit (principal, action == Action::"watch", resource) when { context.now >= datetime("2025-01-01") && context.now < datetime("2025-12-31T23:59:59Z") };
@id("f-early") forbid (principal, action == Action::"watch", resource) when { context.now.durationSince(resource.released) < duration("7d") };
@id("p-office") permit (principal, action == Action::"admin", resource) when { context.now.toTime() >= duration("9h") && context.now.toTime() < duration("17h30m") };
@id("f-date") forbid (principal, action == Action::"admin", resource) when { context.now.toDate() == datetime("2025-05-01") };
@id("p-offset") permit (principal, action == Action::"renew", resource) when { context.now.offset(duration("-1d12h")) > resource.released };
@id("p-days") permit (principal, action == Action::"renew", resource) when { context.grace.toDays() >= 2 || context.grace.toMilliseconds() == 90000000 };
''',
    'entities': [ent('User', 'a'), ent('Movie', 'm', released=DT('2025-03-01')), ent('Movie', 'n', released=DT('2025-03-01T12:00:00.000+0100')),
                 ent('Movie', 'o')],
    'requests': [{'principal': 'User::"a"', 'action': a, 'resource': r, 'context': ({} if t is None else {'now': t})}
                 for a in ('Action::"watch"', 'Action::"admin"') for r in ('Movie::"m"', 'Movie::"n"', 'Movie::"o"') for t in _NOW]
    + [{'principal': 'User::"a"', 'action': 'Action::"renew"', 'resource': r,
        'context': {k: v for k, v in (('now', t), ('grace', g)) if v is not None}}
       for r in ('Movie::"m"', 'Movie::"o"') for t in (_NOW[0], _NOW[3], None) for g in _GRACE]
    + [{'principal': 'User::"a"', 'action': 'Action::"watch"', 'resource': 'Movie::"m"', 'context': {'now': t}} for t in (
        DT('2025-02-30'), DT('2025-03-05T10:00:00+2400'), DT('2025-03-05T10:00:00+0060'), DT('0000-01-01'), DT('2025-03-05T10:00:00'),
        DT('2025-03-05T10:00:00.5Z'))]
    + [{'principal': 'User::"a"', 'action': 'Action::"renew"', 'resource': 'Movie::"m"', 'context': {'grace': g}} for g in (
        DUR('1h1d'), DUR('9223372036854775808ms'), DUR(''), DUR('1.5d'))],
}
_AB = [{'a': 5, 'b': 6}, {'a': BIG, 'b': 1}, {'a': SMALL, 'b': 0}, {'a': 60, 'b': -60}, {'a': 'x', 'b': 1}, {'a': 5}, {},
       {'a': 4611686018427387904, 'b': 4611686018427387904}, {'a': 51, 'b': -51}, {'a': SMALL, 'b': SMALL}]
_ST = [{'s': [1, 2, 3], 't': [4]}, {'s': [1, 2, 3], 't': []}, {'s': [1], 't': [1]}, {'s': 'x', 't': [1]}, {'s': [1, 2, 'a'], 't': [True]},
       {'s': [2, 1, 1], 't': [3]}, {'s': [1, 2]}, {}]
EXT_SETS['arith_types'] = {
    'policies': '''@id("p-sum") permit (principal, action == Action::"calc", resource) when { context.a + context.b > 10 };
@id("f-ovf") forbid (principal, action == Action::"calc", resource) when { context.a * 2 > 100 };
@id("p-neg") permit (principal, action == Action::"calc", resource) when { -context.a == context.b };
@id("p-like") permit (principal, action == Action::"name", resource) when { principal.name like "al*" };
@id("f-cmp") forbid (principal, action == Action::"name", resource) when { principal.age < context.a };
@id("p-eqmix") permit (principal, action == Action::"name", resource) when { principal.age == "old" || context.a == context.b };
@id("p-sets") permit (principal, action == Action::"sets", resource) when { context.s.containsAll([1, 2]) && !context.s.containsAny(context.t) };
@id("f-empty") forbid (principal, action == Action::"sets", resource) when { context.t.isEmpty() };
''',
    'entities': [ent('User', 'a', age=30, name='alice'), ent('User', 'b', age='old', name=7), ent('Thing', 't')],
    'requests': [{'principal': p, 'action': a, 'resource': 'Thing::"t"', 'context': c} for p in ('User::"a"', 'User::"b"')
                 for a, cs in (('Action::"calc"', _AB), ('Action::"name"', _AB), ('Action::"sets"', _ST)) for c in cs],
}


EXT_SETS['divergence_impact'] = {
    'policies': '''@id("allow-rest") permit (principal, action in [Action::"dbl", Action::"mapped", Action::"lit", Action::"dur"], resource);
@id("p-sum") permit (principal, action == Action::"sum", resource) when { context.a + context.b > 10 };
@id("f-dbl") forbid (principal, action == Action::"dbl", resource) when { context.a * 2 > 100 };
@id("p-neg") permit (principal, action == Action::"neg", resource) when { -context.a > 0 };
@id("p-exact") permit (principal, action == Action::"exact", resource) when { context.src == ip("192.168.1.0/24") };
@id("f-mapped") forbid (principal, action == Action::"mapped", resource) when { context.src.isLoopback() };
@id("f-lit") forbid (principal, action == Action::"lit", resource) when { context.src.isInRange(ip("10.0.0.0/255.0.0.0")) };
@id("p-dec") permit (principal, action == Action::"dec", resource) when { context.amount.lessThan(decimal("922337203685477.5808")) };
@id("p-off") permit (principal, action == Action::"off", resource) when { context.now < datetime("2025-03-05T10:00:00+2400") };
@id("f-dur") forbid (principal, action == Action::"dur", resource) when { context.grace < duration("9223372036854775808ms") };
''',
    'entities': [ent('User', 'a'), ent('Host', 'h'), ent('Action', 'dbl'), ent('Action', 'mapped'), ent('Action', 'lit'),
                 ent('Action', 'dur')],
    'requests': [{'principal': 'User::"a"', 'action': f'Action::"{a}"', 'resource': 'Host::"h"', 'context': c} for a, c in (
        ('sum', {'a': BIG, 'b': 1}), ('sum', {'a': 5, 'b': 6}), ('sum', {'a': 1, 'b': 1}),
        ('dbl', {'a': BIG}), ('dbl', {'a': 60}), ('dbl', {'a': 1}),
        ('neg', {'a': SMALL}), ('neg', {'a': -5}), ('neg', {'a': 5}),
        ('exact', {'src': IP('192.168.1.7/24')}), ('exact', {'src': IP('192.168.1.0/24')}), ('exact', {'src': IP('10.0.0.1')}),
        ('mapped', {'src': IP('::ffff:7f00:1')}), ('mapped', {'src': IP('127.0.0.1')}), ('mapped', {'src': IP('10.0.0.1')}),
        ('lit', {'src': IP('10.1.2.3')}), ('lit', {'src': IP('11.0.0.1')}),
        ('dec', {'amount': DEC('10.5')}), ('dec', {}),
        ('off', {'now': DT('2025-03-01')}), ('off', {'now': DT('2025-03-09')}),
        ('dur', {'grace': DUR('1d')}), ('dur', {}))],
}


def oracle_expr(text, req, store):
    """('T' | 'F' | 'V' | 'X', detail) of the U2 evaluator; 'crash' marks a non-Cedar exception."""
    try:
        e = CO.parse_expr(text)
    except CO.CedarError as x:
        return 'X', 'parse: ' + str(x)[:80]
    except Exception as x:                                        # noqa: BLE001
        return 'X', 'crash at parse: %s: %s' % (type(x).__name__, str(x)[:60])
    try:
        v = CO.evaluate(e, req, store)
    except CO.CedarError as x:
        return 'X', 'error: ' + str(x)[:80]
    except Exception as x:                                        # noqa: BLE001
        return 'X', 'crash: %s: %s' % (type(x).__name__, str(x)[:60])
    return ('T', 'true') if v is True else ('F', 'false') if v is False else ('V', 'value')


def engine_expr(code, text):
    if code == 0:
        v = text.strip()
        return ('T', 'true') if v == 'true' else ('F', 'false') if v == 'false' else ('V', v[:60])
    causes = [ln.split('Caused by:', 1)[1].strip() for ln in text.splitlines() if 'Caused by:' in ln]
    stage = 'parse: ' if 'failed to parse' in text else 'error: '
    return 'X', stage + (causes[-1] if causes else text.strip().splitlines()[0])[:150]


def part_probes(root):
    d = root / 'probes'
    d.mkdir(parents=True)
    L._w(d / 'entities.json', PROBE_ENT)
    L._w(d / 'request.json', PROBE_REQ)
    store = CO.Store(PROBE_ENT, '')
    req = CO.Request.from_json(PROBE_REQ, {})
    items = [(topic, t) for topic, ts in PROBES.items() for t in ts]
    eng = L.pmap(lambda it: engine_expr(*L.cedar(['evaluate', '--request-json', 'request.json', '--entities', 'entities.json',
                                                  '--', it[1]], d)), items)
    rows, by_topic = [], {}
    for (topic, t), g in zip(items, eng):
        o = oracle_expr(t, req, store)
        st = by_topic.setdefault(topic, Counter())
        st['probes'] += 1
        st['engine_' + g[0]] += 1
        div = g[0] != o[0]
        st['divergences'] += div
        st['u2_crashes'] += 'crash' in o[1]
        if div or 'crash' in o[1]:
            rows.append({'topic': topic, 'expression': t, 'engine': list(g), 'u2': list(o),
                         'kind': 'divergence' if div else 'u2 raises a non-Cedar exception (same class of outcome)'})
    return {'probes': len(items), 'divergences': sum(r['kind'] == 'divergence' for r in rows),
            'u2_non_cedar_exceptions': sum('crash' in r['u2'][1] for r in rows),
            'by_topic': {k: dict(v) for k, v in by_topic.items()}, 'request': PROBE_REQ, 'entities': PROBE_ENT, 'list': rows}


class EngReq:
    """Request for the U1 engine whose Cedar leaves were evaluated by the real engine."""

    def __init__(self, ctx, leaf):
        self.ctx, self.leaf, self._c = ctx, leaf, {}

    def _bag(self, spec):
        return (self.leaf[spec[1]],) if spec[0] == 'cl' else tuple(K.derive(spec, self.ctx))

    def bag(self, k):
        v = self._c.get(k)
        if v is None:
            v = self._c[k] = self._bag(K.spec_of(k))
        return v

    def get(self, kid, default=()):                     # the checker's view, from the key identifier alone
        return self._bag(K.spec_of_kid(kid))


def ext_set(root, name, spec):
    t0 = time.time()
    d = root / name
    (d / 'req').mkdir(parents=True)
    (d / 'policies.cedar').write_text(spec['policies'], encoding='utf-8', newline='\n')
    L._w(d / 'entities.json', spec['entities'])
    if 'grid' in spec:
        ps, acts, rs, cs = spec['grid']
        raw = [{'principal': p, 'action': a, 'resource': r, 'context': c} for p in ps for a in acts for r in rs for c in cs]
    else:
        raw = spec['requests']
    for i, j in enumerate(raw):
        L._w(d / 'req' / f'{i}.json', j)
    n = len(raw)
    base = ['authorize', '--policies', 'policies.cedar', '--entities', 'entities.json', '-v', '--request-json']
    cli = L.pmap(lambda i: L.parse_authorize(*L.cedar(base + [f'req/{i}.json'], d)), range(n))
    policies = CO.parse_policies(spec['policies'])
    eff = {p.pid: p.effect for p in policies}
    store = CO.Store(spec['entities'], '')
    tree = X.policy_tree('ext_' + name, policies)
    leaves = sorted(K.spec_of(k)[1] for k in tree.keys if K.spec_of(k)[0] == 'cl')
    engines = {k: X.engine(tree, k) for k in (2, 16)}
    orc, reqs = [], []
    for j in raw:
        try:
            r = CO.Request.from_json(j, {})
        except CO.CedarError as x:
            reqs.append(None)
            orc.append(('refused', [], [], [], 'request: ' + str(x)[:80]))
            continue
        except Exception as x:                                    # noqa: BLE001
            reqs.append(None)
            orc.append(('crash', [], [], [], 'request: %s: %s' % (type(x).__name__, str(x)[:60])))
            continue
        reqs.append(r)
        try:
            orc.append(CO.authorize(policies, r, store) + ('',))
        except Exception as x:                                    # noqa: BLE001
            orc.append(('crash', [], [], [], '%s: %s' % (type(x).__name__, str(x)[:60])))
    # leaves by the engine, for every request it parses
    pairs = [(i, t) for i in range(n) if cli[i]['decision'] is not None for t in leaves]
    ev = L.pmap(lambda p: L.parse_evaluate(*L.cedar(['evaluate', '--request-json', f'req/{p[0]}.json', '--entities',
                                                     'entities.json', '--', p[1]], d)), pairs)
    eleaf = {}
    for (i, t), g in zip(pairs, ev):
        eleaf.setdefault(i, {})[t] = g[0]
    st = Counter(requests=n)
    cert = {k: [] for k in (2, 16)}
    cert_eng = {k: [] for k in (2, 16)}
    leaf_st, div_rows, sig_seen = Counter(), [], Counter()
    for i in range(n):
        c, o, r = cli[i], orc[i], reqs[i]
        cs = c['decision'] or 'refused'
        st['engine_' + cs] += 1
        st['u2_' + o[0]] += 1
        both = c['decision'] is not None and o[0] in ('Allow', 'Deny')
        st['compared'] += both
        d_mm = both and c['decision'] != o[0]
        r_mm = (c['decision'] is None) != (o[0] in ('refused', 'crash'))
        e_mm = both and c['errors'] != sorted(o[3])
        st['decision_mismatch'] += d_mm
        st['u2_allow_engine_deny'] += both and o[0] == 'Allow' and c['decision'] == 'Deny'
        st['u2_deny_engine_allow'] += both and o[0] == 'Deny' and c['decision'] == 'Allow'
        st['one_side_refuses_the_request'] += r_mm
        st['u2_crash'] += o[0] == 'crash'
        st['same_decision_other_skip_set'] += both and not d_mm and e_mm
        ef = [p for p in c['errors'] if eff.get(p) == 'forbid']
        st['engine_requests_with_a_policy_error'] += bool(c['errors'])
        st['engine_requests_with_a_forbid_skipped_by_error'] += bool(ef)
        st['engine_allow_while_a_forbid_was_skipped'] += bool(ef) and c['decision'] == 'Allow'
        bad_leaves = []
        cdec = {}
        if r is not None and o[0] != 'crash':
            ctx = X.CedarCtx(store, r)
            for k, e in engines.items():
                try:
                    dd, ok, _ = cert_run(e, K.DReq(ctx), K.View(ctx))
                except Exception as x:                            # noqa: BLE001
                    dd, ok = 'crash', False
                    st[f'cert_k{k}_crash'] += 1
                cert[k].append(dd)
                cdec[k] = dd
                st[f'cert_k{k}_rejected'] += (not ok) and dd != 'crash'
                st[f'cert_k{k}_mismatch_vs_u2'] += dd != o[0]
                if c['decision'] is not None:
                    st[f'cert_k{k}_compared_with_engine'] += 1
                    st[f'cert_k{k}_mismatch_vs_engine'] += dd != c['decision']
                    st[f'cert_k{k}_allow_engine_deny'] += dd == 'Allow' and c['decision'] == 'Deny'
                    st[f'cert_k{k}_deny_engine_allow'] += dd == 'Deny' and c['decision'] == 'Allow'
            if i in eleaf:
                for t in leaves:
                    try:
                        u = K.derive(['cl', t], ctx)[0]
                    except Exception:                             # noqa: BLE001
                        u = 'crash'
                    leaf_st['pairs'] += 1
                    if u != eleaf[i][t]:
                        leaf_st['mismatches'] += 1
                        bad_leaves.append({'leaf': t, 'u2': u, 'engine': eleaf[i][t]})
                for k, e in engines.items():                      # Cert-Hier on the engine's own leaves
                    q = EngReq(ctx, eleaf[i])
                    dd, ok, _ = cert_run(e, q, q)
                    cert_eng[k].append(dd)
                    st[f'cert_engine_leaves_k{k}_compared'] += 1
                    st[f'cert_engine_leaves_k{k}_rejected'] += not ok
                    st[f'cert_engine_leaves_k{k}_mismatch_vs_engine'] += dd != c['decision']
        else:
            for k in (2, 16):
                cert[k].append(None)
        if d_mm or r_mm or e_mm or bad_leaves or o[0] == 'crash':
            sig = (('decision' if d_mm else 'refusal' if r_mm else 'crash' if o[0] == 'crash' else 'skip-set' if e_mm else 'leaf'),
                   tuple(sorted(b['leaf'] for b in bad_leaves)), c['refusal'][1] if c['refusal'] else '', o[4][:30])
            sig_seen[sig] += 1
            if sig_seen[sig] == 1:                                # one minimal example per cause
                div_rows.append({'kind': sig[0], 'request': raw[i],
                                 'engine': {'decision': c['decision'], 'errors': c['error_text'], 'due': c['due'],
                                            'refusal': c['refusal'][1] if c['refusal'] else None},
                                 'u2': {'decision': o[0], 'errors': sorted(o[3]), 'note': o[4]},
                                 'cert_k16': cdec.get(16), 'leaves_that_differ': bad_leaves, '_sig': sig})
    for row in div_rows:
        row['requests_with_this_cause'] = sig_seen[row.pop('_sig')]
    out = {'policies': len(policies), 'forbid': sum(p.effect == 'forbid' for p in policies), 'entities': len(spec['entities']),
           'leaf_keys': len(leaves), 'index_pages': {f'k{k}': len(e.pages) for k, e in engines.items()}} | dict(st)
    out['leaf'] = dict(leaf_st)
    out['divergent_requests'] = sum(sig_seen.values())
    out['divergences'] = div_rows
    out['vectors'] = {'engine': vec(c['decision'] for c in cli), 'u2': vec(o[0] for o in orc), 'cert_k16': vec(cert[16])}
    out['seconds'] = round(time.time() - t0, 1)
    print('ext', name, n, {k: v for k, v in st.items() if 'mismatch' in k or 'refus' in k or 'crash' in k}, 'leaf', dict(leaf_st),
          out['seconds'], 's', flush=True)
    return out


def cli_observations():
    """How the binary reports errors, measured on one fail-open request of tax_preparer (mode plain)."""
    d = L.WORK / 'tax_preparer'
    base = ['authorize', '--policies', 'policies.cedar', '-k', 'linked.json', '--entities', 'entities_plain.json', '--request-json']
    i = next(i for i in range(200) if (d / 'reqp' / f'{i}.json').exists()
             and json.loads((d / 'reqp' / f'{i}.json').read_text(encoding='utf-8'))['context'] == {}
             and L.cedar(base + [f'reqp/{i}.json'], d)[0] == 0)
    cv, ov, ev = L.cedar_streams(base + [f'reqp/{i}.json', '-v'], d)
    cq, oq, eq = L.cedar_streams(base + [f'reqp/{i}.json'], d)
    cr, o_r, er = L.cedar_streams(['authorize', '--policies', 'policies.cedar', '-k', 'linked.json', '--schema', 'schema.cedarschema',
                                   '--entities', 'entities.json', '--request-json', f'req/{i}.json', '-v'], d)
    return {'request': json.loads((d / 'req' / f'{i}.json').read_text(encoding='utf-8')),
            'plain_verbose': {'exit': cv, 'stdout': ov.strip().splitlines(), 'stderr': ev.strip().splitlines()},
            'plain_quiet': {'exit': cq, 'stdout': oq.strip().splitlines(), 'stderr': eq.strip().splitlines()},
            'schema_verbose': {'exit': cr, 'stdout': o_r.strip().splitlines(), 'stderr': er.strip().splitlines()[:4]},
            'evaluation_errors_change_the_exit_code': cv not in (0, 2),
            'evaluation_errors_shown_without_verbose': 'error while evaluating' in (oq + eq),
            'decision_stream': 'stdout' if 'ALLOW' in ov else 'stderr',
            'failure_stream': 'stderr' if 'failed' in er else 'stdout'}


FEATURES = {'ip': r'\bip\(|isInRange|isLoopback|isMulticast|isIpv[46]', 'decimal': r'\bdecimal\(|lessThan|greaterThan',
            'datetime': r'\bdatetime\(|toDate\(|toTime\(|durationSince|\.offset\(', 'duration': r'\bduration\(|to(Milliseconds|Seconds|Minutes|Hours|Days)\(',
            'long arithmetic': r' [-+*] |\(-', 'like': r' like ', 'has': r' has ', 'is': r' is ', 'in': r' in ',
            'set methods': r'\.contains(All|Any)?\(|isEmpty', 'tags': r'hasTag|getTag', 'if-then-else': r'\bif '}


# ====================================================================== main
def main():
    t0 = time.time()
    L.WORK.mkdir(parents=True, exist_ok=True)
    res = {'meta': {'cedar': L.version(), 'binary': str(L.CEDAR), 'quick': QUICK, 'grid_per_set': N_GRID, 'threads': L.THREADS,
                    'modes': L.MODES, 'exit_codes': {'0': 'ALLOW', '2': 'DENY', '1': 'failure: nothing was decided'},
                    'inputs': 'copies under work/cedar/<set>/ with LF line endings (the bytes of the git blobs); '
                              'the request list is that of 02_u2_data/run_c2_iam_cedar.py part_cedar',
                    'u2_reference': 'u2_cedar_oracle.authorize; Cert-Hier S1 with u2_cedar.engine, checked by u1_algebra.verify'},
           'sets': {}}
    # line endings of the checkout the engine would read on this machine
    crlf = Counter()
    for sub in ('cedar-example-use-cases', 'cedar-policy-language-in-action'):
        for p in sorted((X.ROOT / sub).rglob('*')):
            if p.is_file() and p.suffix in ('.cedar', '.json', '.cedarschema', ''):
                crlf['files'] += 1
                crlf['with_crlf'] += b'\r\n' in p.read_bytes()
    res['meta']['checkout_line_endings'] = dict(crlf)
    all_leaves = {}
    for name in X.CASES:
        res['sets'][name], all_leaves[name] = official(name)
    sets = res['sets']
    res['meta']['cli_observations'] = cli_observations()
    tot = Counter()
    for row in sets.values():
        for key in ('requests', 'shipped_requests', 'grid_requests', 'policies', 'refused_only_by_request_validation',
                    'shipped_matching_expected_upstream_invocation'):
            tot[key] += row[key]
        tot['schema_request_check_accepted'] += row['schema_request_check']['accepted']
        tot['schema_request_check_refused'] += row['schema_request_check']['refused']
        for key, v in row['schema_request_check']['refusals'].items():
            tot['schema_request_check_refused:' + key] += v
        for m in L.MODES:
            for key in ('decided', 'Allow', 'Deny', 'refused', 'decision_mismatch_vs_oracle', 'error_set_mismatch_vs_oracle',
                        'determining_policies_mismatch_vs_oracle', 'shipped_matching_expected'):
                tot[f'cli_{m}_{key}'] += row['cli'][m][key]
            for key, v in row['cli'][m]['errors'].items():
                if key != 'decided':
                    tot[f'cli_{m}_{key}'] += v
            for key, v in row['cli'][m]['refusals'].items():
                tot[f'cli_{m}_refused:{key}'] += v
        for k in (2, 16):
            for key in ('certificates_rejected', 'mismatch_vs_oracle', 'mismatch_vs_cli_plain', 'compared_with_cli_plain',
                        'mismatch_vs_cli_schema', 'compared_with_cli_schema'):
                tot[f'cert_k{k}_{key}'] += row[f'cert_k{k}'][key]
        for key in ('requests_with_a_policy_error', 'requests_with_a_forbid_skipped_by_error', 'allow_while_a_forbid_was_skipped'):
            tot['oracle_' + key] += row['oracle'][key]
            for m in ('schema', 'schema_noval', 'schema_request_check'):
                for outcome, v in row['error_requests_under_schema'][key][m].items():
                    tot[f'{key}__{m}__{outcome}'] += v
    res['total'] = dict(tot)
    res['total']['sets_whose_checked_out_policy_file_the_engine_refuses'] = [n for n, r in sets.items()
                                                                           if not r['checkout']['engine_parses_checked_out_bytes']]
    res['total']['sets_whose_shipped_entities_the_engine_refuses_under_the_shipped_schema'] = [
        n for n, r in sets.items() if r['cli']['schema']['refusals'].get('entities_do_not_conform_to_schema') == r['requests']]
    lp = Counter()
    for row in sets.values():
        lp['pairs'] += row['leaf']['pairs']
        lp['mismatches'] += row['leaf']['mismatches']
        lp['leaf_keys'] += row['leaf']['leaf_keys']
        for k, v in row['leaf']['u2_bags'].items():
            lp['u2_' + k] += v
        for k, v in row['leaf']['engine'].items():
            lp['engine_' + k] += v
    res['leaf_parity'] = dict(lp) | {'method': '`cedar evaluate` in mode plain on every (leaf, request) pair'
                                     + (' (seeded sample)' if QUICK else ''),
                                     'official_features': {f: {n: sum(bool(re.search(rx, t)) for t in ls) for n, ls in all_leaves.items()
                                                               if any(re.search(rx, t) for t in ls)} for f, rx in FEATURES.items()}}
    # ---- extended cases
    root = L.WORK / 'ext'
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    ext = {'probes': part_probes(root), 'sets': {}}
    print('probes', ext['probes']['probes'], 'divergences', ext['probes']['divergences'], 'crashes',
          ext['probes']['u2_non_cedar_exceptions'], flush=True)
    for name, spec in EXT_SETS.items():
        ext['sets'][name] = ext_set(root, name, spec)
    et = Counter()
    for row in ext['sets'].values():
        for k, v in row.items():
            if isinstance(v, int) and not isinstance(v, bool):
                et[k] += v
        et['leaf_pairs'] += row['leaf'].get('pairs', 0)
        et['leaf_mismatches'] += row['leaf'].get('mismatches', 0)
    ext['total'] = dict(et)
    ext['cases'] = ext['probes']['probes'] + et['requests']
    ext['mismatches'] = ext['probes']['divergences'] + et['decision_mismatch'] + et['one_side_refuses_the_request']
    res['extended'] = ext
    res['meta']['seconds'] = round(time.time() - t0, 1)
    res['findings'] = findings(res)
    U.dump(OUT, res)
    print('written', OUT.name, res['meta']['seconds'], 's')
    for f in res['findings']:
        print(' -', f)


def findings(res):
    t, lp, ex = Counter(res['total']), res['leaf_parity'], res['extended']
    et, pr = Counter(ex['total']), ex['probes']
    n = t['requests']
    f = []
    f.append(f"Engine parity: on {t['cli_plain_decided']}/{n} requests of the 11 official sets the real engine "
             f"({res['meta']['cedar']['cli']}, mode plain) and the U2 interpreter agree on the decision except in "
             f"{t['cli_plain_decision_mismatch_vs_oracle']} cases, on the set of erroring policies except in "
             f"{t['cli_plain_error_set_mismatch_vs_oracle']} and on the determining policies except in "
             f"{t['cli_plain_determining_policies_mismatch_vs_oracle']}; Cert-Hier differs from the engine on "
             f"{t['cert_k2_mismatch_vs_cli_plain']} (k=2) and {t['cert_k16_mismatch_vs_cli_plain']} (k=16) requests, "
             f"{t['cert_k2_certificates_rejected'] + t['cert_k16_certificates_rejected']} certificates rejected.")
    f.append(f"Shipped expected decisions: {t['shipped_matching_expected_upstream_invocation']}/{t['shipped_requests']} with the upstream "
             f"invocation, {t['cli_plain_shipped_matching_expected']}/{t['shipped_requests']} in mode plain, "
             f"{t['cli_schema_shipped_matching_expected']}/{t['shipped_requests']} when --schema is passed for every set, "
             f"{t['cli_noschema_asis_shipped_matching_expected']}/{t['shipped_requests']} with no schema at all.")
    f.append(f"The U2 error figures recounted from the engine's own -v output (mode plain): "
             f"{t['cli_plain_requests_with_a_policy_error']} requests with a policy error (U2: {t['oracle_requests_with_a_policy_error']}), "
             f"{t['cli_plain_requests_with_a_forbid_skipped_by_error']} with a forbid skipped by an error "
             f"(U2: {t['oracle_requests_with_a_forbid_skipped_by_error']}), {t['cli_plain_allow_while_a_forbid_was_skipped']} of them "
             f"still Allow (U2: {t['oracle_allow_while_a_forbid_was_skipped']}).")
    key = 'allow_while_a_forbid_was_skipped'
    ref = sum(v for k, v in t.items() if k.startswith(key + '__schema__refused'))
    k2 = 'requests_with_a_forbid_skipped_by_error'
    f.append(f"Under the shipped schema: of the {t['oracle_' + key]} Allow-with-a-skipped-forbid requests the engine refuses {ref} "
             f"(exit 1) and decides {t[key + '__schema__Allow']} Allow / {t[key + '__schema__Deny']} Deny; the request itself "
             f"(schema, empty entities file) is refused for {t['oracle_' + key] - t[key + '__schema_request_check__request accepted']} "
             f"and accepted for {t[key + '__schema_request_check__request accepted']}.  Of the {t['oracle_' + k2]} requests with a "
             f"skipped forbid the request is refused for {t['oracle_' + k2] - t[k2 + '__schema_request_check__request accepted']} "
             f"and accepted for {t[k2 + '__schema_request_check__request accepted']}.")
    f.append(f"Schema mode refuses {t['cli_schema_refused']}/{n} requests (exit 1, neither ALLOW nor DENY): "
             + ', '.join(f"{k.split(':', 1)[1]} {v}" for k, v in sorted(t.items()) if k.startswith('cli_schema_refused:'))
             + f"; --request-validation false turns only {t['refused_only_by_request_validation']} of them into decisions "
             f"(context and action checks are part of schema-based parsing, not of request validation).")
    ob = res['meta']['cli_observations']
    f.append(f"Error reporting of the binary: a policy that errors does not change the exit code (0 = ALLOW, 2 = DENY; here exit "
             f"{ob['plain_verbose']['exit']} with a skipped forbid); the skipped policy is named on {ob['decision_stream']} "
             f"{'also without -v' if ob['evaluation_errors_shown_without_verbose'] else 'only with -v'}; exit 1 with a diagnostic on "
             f"{ob['failure_stream']} means nothing was decided.")
    f.append(f"Shipped data that the engine rejects under the shipped schema: the entities of "
             f"{', '.join(t['sets_whose_shipped_entities_the_engine_refuses_under_the_shipped_schema']) or 'no set'} do not conform "
             f"(upstream run.sh omits --schema for exactly these sets).")
    f.append(f"Line endings: {res['meta']['checkout_line_endings']['with_crlf']}/{res['meta']['checkout_line_endings']['files']} example "
             f"files of this Windows checkout have CRLF; the engine refuses the checked-out policy file of "
             f"{', '.join(t['sets_whose_checked_out_policy_file_the_engine_refuses']) or 'no set'} (a raw CR inside a string literal "
             f"is 'not a valid escape'), and accepts the LF bytes of the git blob.  Policy text must be normalised before it is hashed or run.")
    f.append(f"Dropping the schema without making types explicit changes {t['cli_noschema_asis_decision_mismatch_vs_oracle']} of "
             f"{t['cli_noschema_asis_decided']} decisions (entity references, extension values and action groups live in the schema).")
    f.append(f"Leaf parity: {lp['mismatches']} mismatches on {lp['pairs']} (leaf, request) pairs of the official sets "
             f"({lp['leaf_keys']} leaf keys) between the U2 leaf evaluator and `cedar evaluate`.")
    f.append(f"Extended probes: {pr['divergences']} of {pr['probes']} expressions evaluate differently in the U2 evaluator and in the "
             f"engine ({', '.join(k + ' ' + str(v.get('divergences', 0)) for k, v in pr['by_topic'].items())}); "
             f"{pr['u2_non_cedar_exceptions']} raise a non-Cedar exception in U2.")
    f.append(f"Extended policy sets: {et['requests']} requests; decision differs on {et['decision_mismatch']} of {et['compared']} "
             f"compared ({et['u2_allow_engine_deny']} U2 Allow / engine Deny, {et['u2_deny_engine_allow']} U2 Deny / engine Allow), "
             f"same decision with another set of skipped policies on {et['same_decision_other_skip_set']}, "
             f"one side refuses the request on {et['one_side_refuses_the_request']}, U2 crashes on {et.get('u2_crash', 0)}; "
             f"Cert-Hier (U2 leaves) differs from the engine on {et['cert_k16_mismatch_vs_engine']} of "
             f"{et['cert_k16_compared_with_engine']} (k=16) and never from the U2 interpreter "
             f"({et['cert_k2_mismatch_vs_u2'] + et['cert_k16_mismatch_vs_u2']} mismatches); leaf pairs differing "
             f"{et['leaf_mismatches']}/{et['leaf_pairs']}.")
    f.append(f"With the leaves evaluated by the real engine, Cert-Hier matches the engine on "
             f"{et['cert_engine_leaves_k16_compared'] - et['cert_engine_leaves_k16_mismatch_vs_engine']}/{et['cert_engine_leaves_k16_compared']} "
             f"(k=16) and {et['cert_engine_leaves_k2_compared'] - et['cert_engine_leaves_k2_mismatch_vs_engine']}/"
             f"{et['cert_engine_leaves_k2_compared']} (k=2) extended requests, "
             f"{et['cert_engine_leaves_k2_rejected'] + et['cert_engine_leaves_k16_rejected']} certificates rejected: every divergence "
             f"comes from the leaf evaluator, none from the compilation DUP[DO[...]] or from the T/F split.")
    used = {k: sorted(v) for k, v in lp['official_features'].items() if k in ('ip', 'decimal', 'datetime', 'duration', 'long arithmetic')}
    f.append("Official sets and the divergent features: " + '; '.join(f"{k}: {', '.join(v) if v else 'no set'}" for k, v in used.items())
             + f" -- and {lp['mismatches']} leaf mismatches there, so the U2 figures are unaffected.")
    return f


if __name__ == '__main__':
    main()
