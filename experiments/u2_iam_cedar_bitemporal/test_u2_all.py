import sys; sys.dont_write_bytecode = True
r"""U2 test suite.   python -I -B -X utf8 test_u2_all.py [quick] [T03,T07]

T01  closure bags: prefix order as membership; coarsening only weakens a constraint
T02  header constraints on real IAM and Cedar trees: violated => the target is false
T03  two independent matchers (reference: two-pointer; derived side: regular expressions)
T04  AWS IAM semantics on fixed cases: reference interpreter, tree and certificate agree
     with the outcome the IAM documentation gives (absent keys, set operators, variables)
T05  the corpus (sealed snapshot): reference = tree = Cert-Hier, every certificate accepted
     by the unchanged U1 checker; the naive header is wrong
T06  the statistics of U0 (probe p2) are reproduced on the IAM corpus and the UCI history
T07  permissions-boundary layers: header (ii) exact, the naive header grants wrong Permits
T08  Cedar: the 72 shipped expected decisions; grids; skip-on-error; parser round trip
T09  live engine: incremental publication = full rebuild; canonical (history-independent) trie
T10  bitemporal as-of semantics on UCI and on a version history; old certificates stay valid
T11  workloads W2 and W3
T12  result files: the claims of the report hold in the JSON
T13  the U3 package verifies from its own files alone; a tampered page is rejected
T14  hygiene: first line of every script, no new __pycache__, clones and data untouched, seal
"""
import gzip
import hashlib
import json
import os
import random
import subprocess
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u2_common as K  # noqa: E402
import u2_iam as I  # noqa: E402
import u2_iam_oracle as O  # noqa: E402
import u2_cedar as X  # noqa: E402
import u2_cedar_oracle as CO  # noqa: E402
import u2_bitemporal as B  # noqa: E402
import u2_workloads as W  # noqa: E402
from u2_common import P, D, NA  # noqa: E402

C, S, A, CE = K.C, K.S, K.A, K.CE
ARGS = sys.argv[1:]
QUICK = 'quick' in ARGS
ONLY = [a for a in ARGS if a != 'quick']
ONLY = set(ONLY[0].split(',')) if ONLY else None
CHECKS = Counter()
CUR = [None]


def ok(cond, msg=''):
    CHECKS[CUR[0]] += 1
    if not cond:
        raise AssertionError(f'{CUR[0]}: {msg}')


def iam_all(docs, req, expect, layers=None):
    """Reference, both layouts and the certificate agree with `expect`."""
    got = O.decide_layers(layers, req) if layers else O.decide(docs, req)
    ok(got == expect, f'reference {got} != {expect} for {req}')
    want = P if expect == 'Allow' else D
    ctx = I.ctx_of(req)
    for layout in ('doc', 'trie'):
        tree = I.layered_tree('t', layers, layout) if layers else I.identity_tree('t', docs, layout)
        e = I.engine(tree)
        ok(C.decide(tree, CE.Semantics(tree), K.DReq(ctx)) == want, f'tree {layout} for {req}')
        for strat in ('S0', 'S1', 'S1D', 'S2'):
            d, run, acc, _ = K.prove_and_check(e, K.DReq(ctx), ctx, strat)
            ok(d == want and acc, f'certificate {layout}/{strat} for {req}')


# ------------------------------------------------------------------ T01
def t01():
    rng = random.Random(1)
    for _ in range(4000 if QUICK else 30000):
        x = ''.join(rng.choice('ab:') for _ in range(rng.randrange(0, 7)))
        p = ''.join(rng.choice('ab:') for _ in range(rng.randrange(0, 5)))
        bag = set(K._closure(x))
        ok(('^' + p in bag) == x.startswith(p) and ('=' + p in bag) == (x == p), 'closure')
    for _ in range(3000 if QUICK else 20000):
        toks = {rng.choice('=^') + ''.join(rng.choice('ab:') for _ in range(rng.randrange(0, 6))) for _ in range(rng.randrange(1, 9))}
        cap = rng.choice([None, 1, 2, 3, 5])
        c = K.coarsen(toks, cap)
        ok(c is None or cap is None or len(c) <= cap, 'cap')
        for _ in range(4):
            bag = set(K._closure(''.join(rng.choice('ab:') for _ in range(rng.randrange(0, 7)))))
            if bag & toks:
                ok(c is None or bool(bag & c), f'coarsening lost a match: {toks} -> {c}')
    ok(K.hx('a') != K.hx('b') and K.hx('a').endswith('~a'), 'hx')


# ------------------------------------------------------------------ T02
def t02():
    docs, _ = I.load_corpus('snapshot')
    names = sorted(docs)
    rng = random.Random(2)
    w4 = I.W4(I.load_registry(), 2)
    trees = []
    for nm in rng.sample(names, 40 if QUICK else 150):
        for layout in ('doc', 'trie'):
            tree = I.identity_tree(nm, [docs[nm]], layout)
            trees.append((tree, I.engine(tree), [I.ctx_of(r) for r in w4.requests([docs[nm]], 4)]))
    for name in X.CASES:
        case = X.Case(name)
        tree = X.policy_tree(name, case.policies)
        trees.append((tree, X.engine(tree), [X.CedarCtx(case.store, r) for r in case.grid(40)]))
    for tree, e, ctxs in trees:
        sem = CE.Semantics(tree)
        for ctx in ctxs:
            req = K.DReq(ctx)
            for nid, n in tree.nodes.items():
                cons = e.own(nid)
                if not cons:
                    continue
                viol = any(req.bag(k) and vals.isdisjoint(req.bag(k)) for k, vals in cons)
                if viol:
                    ok(CE.feval(n.target, lambda aid: sem.atom(aid, req)) == K.F, f'violated header, true target at {nid}')
                else:
                    CHECKS[CUR[0]] += 1


# ------------------------------------------------------------------ T03
def t03():
    rng = random.Random(3)
    ctxs = [{}, {'aws:username': ['bob']}, {'aws:username': ['a*b']}, {'aws:username': ['x', 'y']}]
    for _ in range(5000 if QUICK else 40000):
        pat = ''.join(rng.choice(['a', 'b', '*', '?', ':', '${aws:username}', '${*}', '${?}', "${aws:x, 'd'}"]) for _ in range(rng.randrange(0, 6)))
        s = ''.join(rng.choice(['a', 'b', ':', 'bob', '*', '?', 'd', 'A']) for _ in range(rng.randrange(0, 6)))
        cx = rng.choice(ctxs)
        fold = rng.random() < 0.3
        rx = K.glob_regex(pat, K.Ctx(cx), fold)
        ok(O.glob(O.tokens(pat, cx), s, fold) == bool(rx is not None and rx.fullmatch(s)), f'glob {pat!r} {s!r} {cx}')
        lit = K.literal_prefix(pat)
        if rx is not None and rx.fullmatch(s):
            ok((s.lower() if fold else s).startswith(lit.lower() if fold else lit), f'literal prefix {pat!r} {s!r}')
    vals = {'StringEquals': ['a', 'A', 'a*', '${aws:username}'], 'StringEqualsIgnoreCase': ['a', 'A', 'Bob'], 'StringLike': ['a*', '?b', '*'],
            'ArnLike': ['arn:aws:s3:::b*', 'arn:*:s3:*:*:x/${aws:username}', 'arn:aws:iam::1:role/*'], 'ArnEquals': ['arn:aws:s3:::bk'],
            'Bool': ['true', 'false', 'True'], 'NumericEquals': ['1', '1.0', 'x'], 'NumericLessThan': ['5'], 'NumericGreaterThanEquals': ['5'],
            'DateLessThan': ['2020-01-01T00:00:00Z', '1577836800'], 'DateGreaterThanEquals': ['2020-01-01'], 'IpAddress': ['10.0.0.0/8', '::1', 'zz'],
            'BinaryEquals': ['QQ=='], 'NumericLessThanEquals': ['5'], 'NumericGreaterThan': ['5'], 'DateEquals': ['2020-01-01T00:00:00Z'],
            'DateLessThanEquals': ['2020-01-01'], 'DateGreaterThan': ['2019-12-31T23:59:59+00:00']}
    xs = ['a', 'A', 'ab', 'bob', 'a*', 'true', 'TRUE', 'false', '1', '1.0', '4', '5', '6', 'x', '2020-01-01T00:00:00Z', '2019-06-01', '1577836800',
          '10.1.2.3', '11.0.0.1', '::1', 'arn:aws:s3:::bk', 'arn:aws:s3:::bucket', 'arn:aws:s3:us:1:x/bob', 'arn:aws:iam::1:role/r', 'QQ==', '']
    for op, vs in vals.items():
        for v in vs:
            for x in xs:
                for cx in ctxs[:2]:
                    ok(O.value_matches(op, x, v, cx) == K.elem_match(op, x, v, K.Ctx(cx)), f'{op} {x!r} {v!r}')
    ok(set(vals) == O.POSITIVE, 'every positive operator is covered')


# ------------------------------------------------------------------ T04
def t04():
    al = lambda **kw: dict({'Effect': 'Allow', 'Action': 's3:GetObject', 'Resource': '*'}, **kw)  # noqa: E731
    doc = lambda *st: [{'Version': '2012-10-17', 'Statement': list(st)}]  # noqa: E731
    rq = lambda action='s3:GetObject', resource='arn:aws:s3:::b/k', **ctx: {'action': action, 'resource': resource, 'context': ctx}  # noqa: E731
    cases = [
        (doc(al(Action='s3:Get*')), rq('S3:getobject'), 'Allow'),                      # actions ignore case
        (doc(al(Action='s3:Get*')), rq('s3:PutObject'), 'ImplicitDeny'),
        (doc(al(Action='*'), {'Effect': 'Deny', 'Action': 's3:*', 'Resource': '*'}), rq(), 'ExplicitDeny'),
        (doc(al(Action='s3:*Object*')), rq('s3:GetObjectAcl'), 'Allow'),
        (doc(al(Action='s3:Get?bject')), rq('s3:GetObject'), 'Allow'),
        (doc(al(Action='s3:Get?bject')), rq('s3:GetObbject'), 'ImplicitDeny'),
        (doc(al(Resource='arn:aws:s3:::b/*')), rq(), 'Allow'),
        (doc(al(Resource='arn:aws:s3:::B/*')), rq(), 'ImplicitDeny'),                   # resources are case-sensitive
        (doc(al(NotAction='iam:*', Action=None)), rq('s3:GetObject'), 'Allow'),
        (doc(al(NotAction='iam:*', Action=None)), rq('iam:CreateUser'), 'ImplicitDeny'),
        (doc(al(NotResource='arn:aws:s3:::secret/*', Resource=None)), rq(), 'Allow'),
        (doc(al(NotResource='arn:aws:s3:::b/*', Resource=None)), rq(), 'ImplicitDeny'),
    ]
    fa = {'ForAllValues:StringEquals': {'aws:TagKeys': ['a', 'b']}}
    cases += [(doc(al(Condition=fa)), rq(), 'Allow'),                                   # vacuous truth on an absent key
              (doc(al(Condition=fa)), rq(**{'aws:TagKeys': ['a']}), 'Allow'),
              (doc(al(Condition=fa)), rq(**{'aws:TagKeys': ['a', 'c']}), 'ImplicitDeny')]
    fy = {'ForAnyValue:StringEquals': {'aws:TagKeys': ['a', 'b']}}
    cases += [(doc(al(Condition=fy)), rq(), 'ImplicitDeny'),
              (doc(al(Condition=fy)), rq(**{'aws:TagKeys': ['c', 'a']}), 'Allow')]
    guarded = dict(fa, Null={'aws:TagKeys': 'false'})
    cases += [(doc(al(Condition=guarded)), rq(), 'ImplicitDeny'),                       # the Null guard closes the vacuous case
              (doc(al(Condition=guarded)), rq(**{'aws:TagKeys': ['b']}), 'Allow')]
    ie = {'StringEqualsIfExists': {'aws:RequestedRegion': 'eu-west-1'}}
    cases += [(doc(al(Condition=ie)), rq(), 'Allow'),
              (doc(al(Condition=ie)), rq(**{'aws:RequestedRegion': 'us-east-1'}), 'ImplicitDeny'),
              (doc(al(Condition=ie)), rq(**{'aws:RequestedRegion': 'eu-west-1'}), 'Allow')]
    ne = {'StringNotEquals': {'aws:RequestedRegion': ['eu-west-1', 'eu-west-2']}}
    cases += [(doc(al(Condition=ne)), rq(), 'Allow'),                                   # a negated operator holds on an absent key
              (doc(al(Condition=ne)), rq(**{'aws:RequestedRegion': 'eu-west-2'}), 'ImplicitDeny'),
              (doc(al(Action='*'), {'Effect': 'Deny', 'Action': '*', 'Resource': '*', 'Condition': ne}), rq(), 'ExplicitDeny'),
              (doc(al(Action='*'), {'Effect': 'Deny', 'Action': '*', 'Resource': '*', 'Condition': ne}),
               rq(**{'aws:RequestedRegion': 'eu-west-1'}), 'Allow')]
    cases += [(doc(al(Condition={'Null': {'aws:TokenIssueTime': 'true'}})), rq(), 'Allow'),
              (doc(al(Condition={'Null': {'aws:TokenIssueTime': 'true'}})), rq(**{'aws:TokenIssueTime': 'x'}), 'ImplicitDeny'),
              (doc(al(Condition={'Null': {'aws:TokenIssueTime': 'false'}})), rq(), 'ImplicitDeny'),
              (doc(al(Condition={'Bool': {'aws:SecureTransport': 'true'}})), rq(**{'aws:SecureTransport': 'TRUE'}), 'Allow'),
              (doc(al(Condition={'Bool': {'aws:SecureTransport': 'true'}})), rq(), 'ImplicitDeny'),
              (doc(al(Condition={'BoolIfExists': {'aws:MultiFactorAuthPresent': 'true'}})), rq(), 'Allow'),
              (doc(al(Condition={'NumericLessThan': {'s3:max-keys': '10'}})), rq(**{'s3:max-keys': '5'}), 'Allow'),
              (doc(al(Condition={'NumericLessThan': {'s3:max-keys': '10'}})), rq(**{'s3:max-keys': '50'}), 'ImplicitDeny'),
              (doc(al(Condition={'NumericLessThan': {'s3:max-keys': '10'}})), rq(**{'s3:max-keys': 'many'}), 'ImplicitDeny'),
              (doc(al(Condition={'DateGreaterThan': {'aws:CurrentTime': '2020-01-01T00:00:00Z'}})), rq(**{'aws:CurrentTime': '2021-06-01T00:00:00Z'}), 'Allow'),
              (doc(al(Condition={'IpAddress': {'aws:SourceIp': ['10.0.0.0/8', '192.168.0.0/16']}})), rq(**{'aws:SourceIp': '192.168.3.4'}), 'Allow'),
              (doc(al(Condition={'NotIpAddress': {'aws:SourceIp': '10.0.0.0/8'}})), rq(**{'aws:SourceIp': '10.9.9.9'}), 'ImplicitDeny'),
              (doc(al(Condition={'NotIpAddress': {'aws:SourceIp': '10.0.0.0/8'}})), rq(), 'Allow'),
              (doc(al(Condition={'ArnLike': {'aws:SourceArn': 'arn:aws:s3:::bucket-*'}})), rq(**{'aws:SourceArn': 'arn:aws:s3:::bucket-1'}), 'Allow'),
              (doc(al(Condition={'ArnLike': {'aws:SourceArn': 'arn:aws:*:::bucket'}})), rq(**{'aws:SourceArn': 'arn:aws:s3:x:y:bucket'}), 'ImplicitDeny'),
              (doc(al(Condition={'StringEqualsIgnoreCase': {'aws:PrincipalTag/Team': 'Blue'}})), rq(**{'aws:PrincipalTag/Team': 'bLUE'}), 'Allow'),
              (doc(al(Condition={'StringLike': {'s3:prefix': ['home/${aws:username}/*']}})), rq(**{'s3:prefix': 'home/bob/x', 'aws:username': 'bob'}), 'Allow'),
              (doc(al(Condition={'StringLike': {'s3:prefix': ['home/${aws:username}/*']}})), rq(**{'s3:prefix': 'home/bob/x'}), 'ImplicitDeny'),
              (doc(al(Condition={'ForAllValues:StringNotEquals': {'aws:TagKeys': ['secret']}})), rq(), 'Allow'),
              (doc(al(Condition={'ForAllValues:StringNotEquals': {'aws:TagKeys': ['secret']}})), rq(**{'aws:TagKeys': ['a', 'secret']}), 'ImplicitDeny'),
              (doc(al(Condition={'ForAnyValue:StringNotEquals': {'aws:TagKeys': ['a']}})), rq(**{'aws:TagKeys': ['a', 'c']}), 'Allow'),
              (doc(al(Condition={'ForAnyValue:StringNotEquals': {'aws:TagKeys': ['a']}})), rq(**{'aws:TagKeys': ['a']}), 'ImplicitDeny'),
              (doc(al(Condition={'ForAnyValue:StringNotEquals': {'aws:TagKeys': ['a']}})), rq(), 'ImplicitDeny'),
              (doc(al(Condition={'ForAnyValue:StringLikeIfExists': {'aws:TagKeys': ['t-*']}})), rq(), 'Allow'),
              (doc(al(Resource='arn:aws:iam::1:user/${aws:username}')), rq(resource='arn:aws:iam::1:user/bob', **{'aws:username': 'bob'}), 'Allow'),
              (doc(al(Resource='arn:aws:iam::1:user/${aws:username}')), rq(resource='arn:aws:iam::1:user/bob', **{'aws:username': 'al'}), 'ImplicitDeny'),
              (doc(al(Resource='arn:aws:iam::1:user/${aws:username}')), rq(resource='arn:aws:iam::1:user/bob'), 'ImplicitDeny'),
              (doc(al(Resource='arn:aws:s3:::b/${*}')), rq(resource='arn:aws:s3:::b/*'), 'Allow'),
              (doc(al(Resource='arn:aws:s3:::b/${*}')), rq(resource='arn:aws:s3:::b/k'), 'ImplicitDeny')]
    for docs, req, expect in cases:
        for d in docs:
            for st in d['Statement']:
                for k in [k for k, v in st.items() if v is None]:
                    del st[k]
        iam_all(docs, req, expect)
    ident, bound = doc(al(Action='*')), doc(al(Action='s3:Get*'))
    iam_all(None, rq('s3:GetObject'), 'Allow', layers=[ident, bound])
    iam_all(None, rq('s3:PutObject'), 'ImplicitDeny', layers=[ident, bound])
    iam_all(None, rq('s3:GetObject'), 'ExplicitDeny', layers=[ident, doc(al(Action='*'), {'Effect': 'Deny', 'Action': 's3:G*', 'Resource': '*'})])
    O.VACUOUS_FORALL = False
    ok(O.decide(doc(al(Condition=fa)), rq()) == 'ImplicitDeny', 'counterfactual switch')
    O.VACUOUS_FORALL = True


# ------------------------------------------------------------------ T05
def corpus_pass(docs, names, n_req, seed):
    w4 = I.W4(I.load_registry(), seed)
    acc = Counter()
    for nm in names:
        doc = docs[nm]
        reqs = w4.requests([doc], n_req)
        for layout in ('doc', 'trie'):
            tree = I.identity_tree(nm, [doc], layout)
            e, en, sem = I.engine(tree), I.engine(tree, mode='naive'), CE.Semantics(tree)
            for r in reqs:
                cls = O.decide([doc], r)
                want = P if cls == 'Allow' else D
                ctx = I.ctx_of(r)
                ok(C.decide(tree, sem, K.DReq(ctx)) == want, f'tree {nm}')
                d, run, accd, _ = K.prove_and_check(e, K.DReq(ctx), ctx)
                ok(d == want and accd, f'certificate {nm} {r}')
                acc['naive_wrong'] += S.prove(en, K.DReq(ctx), 'S1')[0] != want
                acc[cls] += 1
    return acc


def t05():
    docs, bad = I.load_corpus('snapshot')
    ok(len(docs) == 1729 and len(bad) == 2, 'corpus size')
    names = sorted(docs)
    acc = corpus_pass(docs, names[::7] if QUICK else names, 2 if QUICK else 3, 5)
    ok(acc['naive_wrong'] > 0 and acc['Allow'] > 0 and acc['ImplicitDeny'] > 0 and acc['ExplicitDeny'] > 0, f'classes {dict(acc)}')
    print('   T05', dict(acc))


# ------------------------------------------------------------------ T06
def t06():
    docs, _ = I.load_corpus('snapshot')
    st = I.corpus_stats(docs)
    u0 = K.load(K.U0 / 'evidence' / 'p2_dataset_iam.json')
    for key in ('policies', 'statements_Allow', 'statements_Deny', 'with_NotAction', 'with_NotResource', 'actions', 'resources',
                'resource_star', 'statements_with_condition', 'ops_IfExists'):
        ok(st['counts'][key] == u0['counts'][key], f'{key}: {st["counts"][key]} != {u0["counts"][key]}')
    ok(st['counts']['statements'] == 10145, 'statements')
    ok(st['action_patterns'] == u0['action_patterns'], 'action patterns')
    ok(st['condition_operator_bases'] == u0['condition_operator_bases'], 'operator bases')
    ok(st['set_operator_prefixes'] == u0['set_operator_prefixes'], 'set operators')
    events, clean = B.load_uci()
    h = K.load(K.U0 / 'evidence' / 'p2_dataset_history.json')
    ok(len(events) == h['rows'] == 715651 and clean['dropped'] == h['unparsed'], 'UCI rows')
    ok(hashlib.sha256(B.UCI_CSV.read_bytes()).hexdigest() == '83db6197bd4a205b0fd7b0ce931123f16d98f379a26bdcfa2193be363b54bf17', 'UCI file hash of MANIFEST.tsv')
    ok(sum(e[2] for e in events) == h['actions']['add_access'] and sum(1 - e[2] for e in events) == h['actions']['remove_access'], 'add/remove')
    ok(len({e[4] for e in events}) == h['distinct_users'] and len({e[3] for e in events}) == h['distinct_targets'], 'users, targets')
    ok(len({(e[3], e[4]) for e in events}) == h['distinct_user_target_pairs'], 'pairs')
    lags = [e[0] - e[1] for e in events]
    for lbl, sec in (('1min', 60), ('1h', 3600), ('1d', 86400), ('7d', 604800)):
        ok(round(sum(x > sec for x in lags) / len(lags), 5) == h['retroactive_share_by_epoch'][lbl], f'retroactive share {lbl}')
    days = Counter(e[0] // 86400 for e in events)
    ok(max(days.values()) == h['events_per_authorization_day']['max'] == 13797 and len(days) == h['events_per_authorization_day']['days'], 'events per day')
    ok(sorted(days.values())[len(days) // 2] == h['events_per_authorization_day']['p50'], 'median day')
    log = B.PairLog(events)
    multi = [evs for evs in log.by_pair.values() if len(evs) >= 2]
    ok(len(multi) == h['pairs_with_2plus_events'], 'pairs with 2+ events')
    differs = sum([e[3] for e in evs][-1] != [e[3] for e in sorted(evs, key=lambda e: (e[1], e[2]))][-1] for evs in multi)
    ok(differs == h['pairs_final_state_differs'], f'final state differs: {differs}')


# ------------------------------------------------------------------ T07
def t07():
    docs, _ = I.load_corpus('snapshot')
    names = sorted(docs)
    rng = random.Random(7)
    w4 = I.W4(I.load_registry(), 7)
    fp = n = 0
    for g in range(12 if QUICK else 60):
        ident = [docs[x] for x in rng.sample(names, 2)]
        bound = [docs[rng.choice(names)]]
        tree = I.layered_tree(f'b{g}', [ident, bound], 'trie')
        e, en = I.engine(tree), I.engine(tree, mode='naive')
        for r in w4.requests(ident, 6) + w4.requests(bound, 6):
            cls = O.decide_layers([ident, bound], r)
            ctx = I.ctx_of(r)
            d, run, acc, _ = K.prove_and_check(e, K.DReq(ctx), ctx)
            ok(d == (P if cls == 'Allow' else D) and acc, 'boundary certificate')
            fp += S.prove(en, K.DReq(ctx), 'S1')[0] == P and cls != 'Allow'
            n += 1
    ok(fp > 0, 'the naive header grants at least one wrong Permit')
    print(f'   T07 naive false permits {fp} of {n}')


# ------------------------------------------------------------------ T08
def t08():
    shipped = total = 0
    for name in X.CASES:
        case = X.Case(name)
        tree = X.policy_tree(name, case.policies)
        e, sem = X.engine(tree), CE.Semantics(tree)
        for fn, exp, req in case.samples:
            ok(CO.authorize(case.policies, req, case.store)[0] == exp, f'{name}/{fn}')
            shipped += 1
        for key in tree.keys:
            sp = K.spec_of(key)
            if sp[0] == 'cl':
                ok(CO.unparse(CO.parse_expr(sp[1])) == sp[1], f'round trip {sp[1]}')
        for req in [r for _, _, r in case.samples] + case.grid(120 if QUICK else 400):
            dec = CO.authorize(case.policies, req, case.store)[0]
            want = P if dec == 'Allow' else D
            ctx = X.CedarCtx(case.store, req)
            ok(C.decide(tree, sem, K.DReq(ctx)) == want, f'{name} tree')
            d, run, acc, _ = K.prove_and_check(e, K.DReq(ctx), ctx)
            ok(d == want and acc, f'{name} certificate')
            total += 1
    ok(shipped == 72, f'shipped requests: {shipped}')
    # fixed semantics
    ents = [{'uid': {'type': 'User', 'id': 'al'}, 'attrs': {'level': 5, 'tags': ['a', 'b']}, 'parents': [{'type': 'Group', 'id': 'g1'}]},
            {'uid': {'type': 'Group', 'id': 'g1'}, 'attrs': {}, 'parents': [{'type': 'Group', 'id': 'g0'}]},
            {'uid': {'type': 'Group', 'id': 'g0'}, 'attrs': {}, 'parents': []},
            {'uid': {'type': 'Doc', 'id': 'd'}, 'attrs': {'owner': {'__entity': {'type': 'User', 'id': 'al'}}, 'name': 'report.pdf'}, 'parents': []}]
    store = CO.Store(ents)
    rq = lambda **ctx: CO.Request(CO.Ent('User', 'al'), CO.Ent('Action', 'view'), CO.Ent('Doc', 'd'), CO.to_value(ctx))  # noqa: E731
    cases = [('permit(principal in Group::"g0", action, resource);', {}, 'Allow'),                    # in is transitive
             ('permit(principal == Group::"g1", action, resource);', {}, 'Deny'),
             ('permit(principal is User in Group::"g1", action == Action::"view", resource is Doc);', {}, 'Allow'),
             ('permit(principal, action, resource) when { resource.owner == principal };', {}, 'Allow'),
             ('permit(principal, action, resource) when { principal.level > 4 && resource.name like "*.pdf" };', {}, 'Allow'),
             ('permit(principal, action, resource) when { principal.tags.containsAll(["a"]) } unless { context has blocked };', {}, 'Allow'),
             ('permit(principal, action, resource) unless { context has blocked };', {'blocked': True}, 'Deny'),
             ('permit(principal, action, resource); forbid(principal, action, resource) when { context.mfa == false };', {'mfa': False}, 'Deny'),
             # an erroring forbid is skipped: `context.mfa` is missing, the permit decides
             ('permit(principal, action, resource); forbid(principal, action, resource) when { context.mfa == false };', {}, 'Allow'),
             ('permit(principal, action, resource); forbid(principal, action, resource) unless { context.mfa };', {}, 'Allow'),
             ('permit(principal, action, resource) when { principal.missing == 1 };', {}, 'Deny'),
             ('permit(principal, action, resource) when { false && principal.missing == 1 };', {}, 'Deny'),
             ('permit(principal, action, resource) when { true || principal.missing == 1 };', {}, 'Allow'),
             ('permit(principal, action, resource) when { if principal has level then principal.level == 5 else false };', {}, 'Allow'),
             ('permit(principal, action, resource) when { 1 + 2 * 3 == 7 && !(principal.level < 5) };', {}, 'Allow'),
             ('permit(principal, action, resource) when { principal.level == "5" };', {}, 'Deny'),         # == across types is false
             ('permit(principal, action, resource) when { principal.level < "5" };', {}, 'Deny'),          # < across types errors
             ('permit(principal, action, resource) when { datetime("2025-01-02") > datetime("2025-01-01T23:00:00Z") };', {}, 'Allow'),
             ('permit(principal, action, resource) when { duration("1h30m").toMinutes() == 90 };', {}, 'Allow'),
             ('permit(principal, action, resource) when { ip("10.1.2.3").isInRange(ip("10.0.0.0/8")) };', {}, 'Allow')]
    for src, ctx, exp in cases:
        pols = CO.parse_policies(src)
        req = rq(**ctx)
        ok(CO.authorize(pols, req, store)[0] == exp, f'cedar reference: {src}')
        tree = X.policy_tree('c', pols)
        cctx = X.CedarCtx(store, req)
        d, run, acc, _ = K.prove_and_check(X.engine(tree), K.DReq(cctx), cctx)
        ok(d == (P if exp == 'Allow' else D) and acc, f'cedar certificate: {src}')
    print(f'   T08 shipped {shipped}, grid requests {total}')


# ------------------------------------------------------------------ T09
def t09():
    rng = random.Random(9)
    events, _ = B.load_uci()
    sub = events[:3000 if QUICK else 12000]
    roots = []
    for delta in (3600, 86400, 10 ** 9):
        store = B.IntervalStore('t', 'resource', 'subject')
        stop = [0]

        def check(end, row, store=store, stop=stop):
            stop[0] += 1
            if stop[0] % (40 if delta == 3600 else 7) == 0:
                full = K.Engine2(store.tree, store.eng.xi, 16, 'ii', epoch=b'u2-live', hcap=64, free=store.eng.free_bases)
                ok(full.root_hdr == store.eng.root_hdr and len(full.pages) == len(store.eng.pages), 'incremental != full rebuild')

        B.replay_uci(sub, delta, store, on_epoch=check)
        roots.append(store.root_hash())
    ok(len(set(roots)) == 1, 'the store depends on the publication schedule')
    # deletions and re-insertions in random order end in the same pages
    keys = [(f't{rng.randrange(40)}', f'u{rng.randrange(300)}') for _ in range(900)]
    final = {k: (None, ((rng.randrange(100), None),)) for k in set(keys) if rng.random() < 0.7}
    hashes = []
    for trial in range(3):
        store = B.IntervalStore('t', 'resource', 'subject')
        order = list(set(keys))
        rng.shuffle(order)
        for i in range(0, len(order), 37):
            store.apply({k: (None, ((rng.randrange(100), rng.randrange(200, 300)),)) for k in order[i:i + 37]})
        rng.shuffle(order)
        for i in range(0, len(order), 53):
            store.apply({k: final.get(k) for k in order[i:i + 53]})
        hashes.append(store.root_hash())
        ok(len(store.items) == len(final), 'facts')
    ok(len(set(hashes)) == 1, 'history dependence')
    ok(B.trie_shape('r', sorted((K.hx(i), str(i)) for i in range(17)), 16)['r'][0] == '', 'shape root')


# ------------------------------------------------------------------ T10
def t10():
    events, _ = B.load_uci()
    sub = events[:5000 if QUICK else 25000]
    log = B.PairLog(sub)
    rng = random.Random(10)
    store = B.IntervalStore('t', 'resource', 'subject')
    pairs = sorted(log.by_pair)
    issued = []

    def before(end):
        if rng.random() < 0.5 and store.items:
            man = store.eng.manifest()
            man = {'root': man['root'], 'keys': list(man['keys']), 'xi': list(man['xi'])}
            for _ in range(6):
                pair = rng.choice(pairs)
                v = rng.choice(log.by_pair[pair])[0] + rng.randrange(-3600, 3 * 86400)
                ctx = store.ctx(pair[0], v, pair[1])
                d, run, acc, cert = store.prove(ctx, 'S1', man)
                ok((d == P) == log.state(pair, v, end - 86400 - 1) and acc, 'as-of certificate')
                issued.append((pair, v, d, cert, man, ctx))

    B.replay_uci(sub, 86400, store, before_epoch=before)
    final = store.eng.manifest()
    changed = 0
    for pair, v, d, cert, man, ctx in issued:
        ok(A.verify(cert, man, K.View(ctx))[0], 'an old certificate no longer verifies against its manifest')
        if man['root']['h'] != final['root']['h']:
            ok(not A.verify(cert, final, K.View(ctx))[0], 'an old certificate verifies against a later manifest')
        d2, _, acc, _ = store.prove(ctx)
        ok((d2 == P) == log.state(pair, v, 1 << 62) and acc, 'final store')
        changed += d2 != d
    # a synthetic version history with a retroactive version and a deprecation
    mk = lambda v, acts: json.dumps({'PolicyVersion': {'Document': {'Statement': [  # noqa: E731
        {'Effect': 'Allow', 'Action': a, 'Resource': '*'} for a in acts]}, 'VersionId': 'v1', 'CreateDate': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(v))}}).encode()
    blobs = {'b1': mk(100, ['s3:GetObject']), 'b2': mk(300, ['s3:GetObject', 's3:PutObject']), 'b3': mk(200, ['ec2:RunInstances'])}
    parsed = {b: B.parse_version(raw) for b, raw in blobs.items()}
    vlog = B.VersionLog()
    recs = [(1000, 'Pol', 100, 'b1'), (2000, 'Pol', 300, 'b2'), (3000, 'Pol', 200, 'b3'), (4000, 'Pol', 400, None)]
    sof = lambda b: [B.stmt_key(st) for st in I.stmts(parsed[b][0])]  # noqa: E731
    istore = B.IamStore('t')
    cur = {}
    for t, name, v, blob in recs:
        vlog.add(name, t, v, blob)
        new = vlog.statement_intervals(name, t, sof)
        istore.apply({('role/Pol', h): new.get(h) for h in set(cur) | set(new)})
        cur = new
        for v_q in (50, 150, 250, 350, 450):
            for act in ('s3:GetObject', 's3:PutObject', 'ec2:RunInstances'):
                b = vlog.version_at(name, v_q, t)
                ref = 'ImplicitDeny' if b is None else O.decide([parsed[b][0]], {'action': act, 'resource': 'x'})
                d = dict(I.ctx_of({'action': act, 'resource': 'x', 'principal': 'role/Pol'}).d)
                d['vtime'] = (v_q,)
                ctx = K.Ctx(d)
                dd, run, acc, _ = istore.prove(ctx)
                ok((dd == P) == (ref == 'Allow') and acc, f'version history t={t} v={v_q} {act}')
    ok(vlog.version_at('Pol', 250, 2500) == 'b1' and vlog.version_at('Pol', 250, 3500) == 'b3', 'the retroactive version rewrites (v=250)')
    ok(vlog.version_at('Pol', 450, 4500) is None and vlog.version_at('Pol', 350, 4500) == 'b2', 'deprecation ends the valid time')
    print(f'   T10 as-of certificates {len(issued)}, decisions changed by later records {changed}')


# ------------------------------------------------------------------ T11
def t11():
    for name in ('kmarket-hier', 'gpms', 'itrust3'):
        tree, path, xi = C.load_set(name)
        sem = CE.Semantics(tree)
        e = C.Engine(tree, xi, 16, 'ii')
        w2 = W.W2(tree, xi)
        a, b = w2.requests(60), W.W2(tree, xi).requests(60)
        ok([r.signature() for r in a] == [r.signature() for r in b], 'W2 is deterministic')
        ok(all(len(r.bag(k)) == 1 for r in a for k in xi), 'request attributes single-valued')
        ok(all(len(set(m.values())) <= len(w2.dom[k]) for k, m in w2.map.items()), 'W2 maps into the domain')
        w3 = W.W3(tree, xi).requests(60)
        for reqs in (a, w3):
            rows, summ = W.measure(tree, sem, e, reqs, offline=False)
            ok(summ['wrong_decisions'] == 0, f'{name} decisions')
        if name == 'gpms':
            dec = Counter(A.PHI[C.decide(tree, sem, r)] for r in W.W3(tree, xi).requests(200))
            ok(dec['P'] + dec['D'] > 150, f'W3 on GPMS: {dict(dec)}')
    rows = W.amazon_rows()
    ok(len(rows) == 32769, 'Amazon rows')
    fd = {}
    ok(all(fd.setdefault(r['ROLE_TITLE'], r['ROLE_CODE']) == r['ROLE_CODE'] for r in rows), 'ROLE_TITLE -> ROLE_CODE')


# ------------------------------------------------------------------ T12
def t12():
    r = K.load(K.RESULTS / 'u2_iam_and_cedar.json')
    iam, ced = r['iam'], r['cedar']
    ok(iam['total']['mismatches'] == 0 and iam['total']['certificates_rejected'] == 0, 'IAM mismatches')
    ok(iam['corpus']['snapshot']['counts']['policies'] == 1729 and iam['corpus']['snapshot']['counts']['statements'] == 10145, 'corpus')
    ok(iam['per_policy']['policies'] == 1729 and iam['per_policy']['statements'] == 10145, 'per-policy coverage')
    ok(iam['total']['naive_wrong'] > 0 and iam['boundary']['naive_false_permits'] > 0, 'naive header')
    ok(iam['corpus_store']['trie_k16']['store']['rules'] >= 10145 and iam['corpus_store']['doc_k16']['store']['rules'] == 10145, 'corpus store')
    for sec in ('identities', 'bundles'):
        for key, v in iam[sec].items():
            if key.startswith('ablation_') and isinstance(v, dict):
                ok(v['mismatches'] == 0, f'{sec} {key}')
    for lay in ('doc', 'trie'):
        ok(all(v['mismatches'] == 0 for v in iam['corpus_store'][f'{lay}_k16_cap_sweep'].values()), 'cap sweep')
    ab = K.load(K.RESULTS / 'u2_ablation_store_lift.json')
    ok(all(ab[k]['mismatches'] == 0 and ab[k]['certificates_rejected'] == 0 for k in ('lift_stop', 'lifted_through_the_split_pages')), 'lift ablation')
    ok(ced['total']['shipped_matching_expected'] == ced['total']['shipped_requests'] == 72, 'Cedar shipped')
    ok(ced['total']['mismatches'] == 0 and ced['total']['mismatches_k2'] == 0 and ced['total']['certificates_rejected'] == 0, 'Cedar mismatches')
    w = K.load(K.RESULTS / 'u2_workloads_w2_w3_and_scale2560.json')
    ok(w['wrong_decisions_total'] == 0 and len(w['w1_vs_w2']) == 13, 'workloads')
    ok(w['scale']['itrust3-20']['rules'] == 1280 and w['scale']['itrust3-40']['rules'] == 2560, 'scale rules')
    ok(w['scale']['itrust3-40']['2']['pages_with_support'] == 5122 and w['scale']['itrust3-20']['2']['pages_with_support'] == 2562, 'scale pages')
    for name in ('itrust3-20', 'itrust3-40'):
        for kind, v in w['scale'][name]['engines'].items():
            if 'refused' not in v:
                ok(v['engine_equals_profile'] == v['requests'] == v['engine_class_equals_certificate'], f'{name} {kind}')
    for k in ('2', '16'):
        for lab in ('W1', 'W3'):
            g = w['w3_gpms'][lab][k]
            ok(g['wrong_decisions'] == 0 and g['wrong_obligation_sets'] == 0 and g['certificates_rejected'] == 0, 'GPMS obligations')
    e7 = K.load(K.RESULTS / 'u2_e7_epoch_churn.json')
    ok(e7['uci']['statistics']['events'] == 715651 and e7['uci']['history_independence']['all_equal'], 'E7 UCI')
    ok(e7['uci']['incremental_equals_full_rebuild'] is True, 'E7 UCI full rebuild')
    ok(e7['iamtrail']['full_recomputation']['pages_with_a_new_hash'] == 0 and e7['iamtrail']['history']['commits'] == 8602, 'E7 IAMTrail')
    for lbl in ('1h', '1d', '7d'):
        ok(e7['uci']['epochs'][lbl]['events'] == 715651, f'E7 events {lbl}')
    e8 = K.load(K.RESULTS / 'u2_e8_bitemporal_asof.json')
    for part in (e8['uci']['certificates'], e8['iamtrail']):
        au = part['audit_at_the_end']
        n = part.get('issued_online', part.get('queries'))
        ok(part['decision_differs_from_reference_asof'] == 0 and part['rejected_at_issue'] == 0, 'E8 online')
        ok(au['reverified_against_own_manifest'] == n and au['final_store_differs_from_truth'] == 0 and au['final_certificate_rejected'] == 0, 'E8 audit')


# ------------------------------------------------------------------ T13
def t13():
    idx = K.load(K.RESULTS / 'u2_benchmark_stores_for_u3.json')
    rd = lambda rel: [json.loads(x) for x in gzip.decompress((K.RESULTS / rel).read_bytes()).decode('utf-8').splitlines()]  # noqa: E731
    seen = 0
    for name, st in idx['stores'].items():
        pages = {p['pid']: p['page'].encode('utf-8') for p in rd(st['pages_file'])}
        ok(len(pages) == st['statistics']['index_pages'], f'{name} pages')
        for pid, raw in (list(pages.items())[::17] if QUICK else pages.items()):
            ok(A.page_hash(raw) == pid, f'{name} page hash')
        reqs = rd(st['requests_file'])
        ok(len(reqs) == st['statistics']['requests'], f'{name} requests')
        for r in (reqs[::5] if QUICK else reqs):
            view = {k: tuple(A.dec(v) for v in vs) for k, vs in r['view'].items()}
            cert = {'decision': r['decision'], 'pages': [pages[p] for p in r['certificate']['pages']],
                    'support': {k: A.support_page(k, view[k]) for k in r['certificate']['support']}, 'ob_mode': None, 'obligations': []}
            ok(A.verify(cert, st['manifest'], view)[0], f'{name} request {r["id"]}')
            seen += 1
            if cert['pages'] and r['id'] % 9 == 0:
                bad = dict(cert, pages=[cert['pages'][0].replace(b'"kind"', b'"kind" ', 1)] + cert['pages'][1:])
                ok(not A.verify(bad, st['manifest'], view)[0], 'a tampered page is accepted')
                flip = dict(cert, decision=P if r['decision'] != P else D)
                ok(not A.verify(flip, st['manifest'], view)[0], 'a wrong decision is accepted')
    print(f'   T13 certificates verified from the package: {seen}')


# ------------------------------------------------------------------ T14
def t14():
    for path in sorted(HERE.rglob('*.py')):
        ok(path.read_text(encoding='utf-8').startswith('import sys; sys.dont_write_bytecode = True'), f'first line of {path.name}')
    ok(not [p for p in HERE.rglob('__pycache__')], '__pycache__ under 02_u2_data')
    start = (HERE / 'U2_TASK_BRIEF_FROM_LEAD.md').stat().st_mtime + 180
    late = []
    for root in (K.U0, K.U1, K.EXT):
        for dp, dn, fn in os.walk(root):
            for f in fn:
                p = os.path.join(dp, f)
                if os.path.getmtime(p) > start:
                    late.append(p)
    # Data and code must be untouched.  Git's own bookkeeping inside a clone (the stat cache
    # .git/index, the modification time of a pack) may be refreshed by a read command; such a
    # file is accepted only after its integrity is checked, and it is listed in the report.
    env = dict(os.environ, GIT_OPTIONAL_LOCKS='0', GIT_NO_LAZY_FETCH='1')
    disclosed = []
    for p in late:
        rel = os.path.relpath(p, K.EXT).replace(os.sep, '/')
        ok(p.startswith(str(K.EXT)) and '/.git/' in '/' + rel, f'a file outside 02_u2_data changed after U2 began: {p}')
        if rel.endswith('/.git/index'):
            disclosed.append(rel + ' (stat cache rewritten; working tree identical to HEAD)')
        elif rel.endswith('.pack'):
            raw = Path(p).read_bytes()
            ok(hashlib.sha1(raw[:-20]).digest() == raw[-20:], f'pack checksum {rel}')
            v = subprocess.run([B.GIT, '-C', str(K.EXT / rel.split('/')[0]), 'verify-pack', p[:-5] + '.idx'], capture_output=True, env=env)
            ok(v.returncode == 0, f'verify-pack {rel}')
            disclosed.append(rel + ' (modification time only; SHA-1 trailer and verify-pack pass)')
        else:
            ok(False, f'unexpected git file changed: {rel}')
    for repo in ('IAMTrail', 'aws_managed_policies', 'cedar-examples'):
        out = subprocess.run([B.GIT, '-C', str(K.EXT / repo), 'status', '--porcelain'], capture_output=True, text=True, env=env)
        ok(out.returncode == 0 and out.stdout.strip() == '', f'{repo} working tree: {out.stdout[:200]}')
        out = subprocess.run([B.GIT, '-C', str(K.EXT / repo), 'diff-index', '--quiet', 'HEAD', '--'], capture_output=True, env=env)
        ok(out.returncode == 0, f'{repo} differs from HEAD')
    man = {ln.split('\t')[0]: ln.split('\t')[2] for ln in (K.EXT / 'MANIFEST.tsv').read_text(encoding='utf-8').splitlines()[1:]}
    for repo in ('IAMTrail', 'aws_managed_policies', 'cedar-examples'):
        ok(B.head_of(K.EXT / repo) == man[repo].split(':')[1], f'{repo} HEAD of MANIFEST.tsv')
    counts = subprocess.run([B.GIT, '-C', str(K.EXT / 'IAMTrail'), 'count-objects', '-v'], capture_output=True, text=True, env=env).stdout
    ok('in-pack: 28866' in counts and 'packs: 2' in counts, 'IAMTrail object store grew: ' + counts)
    (K.WORK / 'external_git_bookkeeping.txt').write_text('\n'.join(disclosed) + ('\n' if disclosed else ''), encoding='utf-8')
    print('   disclosed git bookkeeping files:', disclosed or 'none')
    probe = K.U0 / 'probes' / 'p0_seal_snapshot.py'
    out = subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', str(probe), 'compare', str(K.U0 / 'evidence' / 'seal_baseline_manifest.tsv')],
                         capture_output=True, text=True, encoding='utf-8', errors='replace', cwd=str(HERE))
    tail = [ln.strip() for ln in out.stdout.splitlines()
            if ln.startswith('sealed tree:') or '__pycache__ folders in project' in ln or 'SEAL_CHECK' in ln]
    print('   ' + '\n   '.join(tail))
    ok('SEAL_CHECK PASS' in out.stdout, 'seal: ' + out.stdout[-400:])
    ok('added=0 removed=0 changed=0' in out.stdout and 'since baseline=0' in out.stdout, 'seal details')
    (K.WORK / 'seal_check_output.txt').write_text('\n'.join(tail) + '\n', encoding='utf-8')


TESTS = [('T01', 'closure bags and coarsening', t01), ('T02', 'header constraints are sound', t02),
         ('T03', 'two independent matchers', t03), ('T04', 'AWS IAM fixed cases', t04),
         ('T05', 'IAM corpus: reference = tree = certificate', t05), ('T06', 'U0 statistics reproduced', t06),
         ('T07', 'permissions-boundary layers', t07), ('T08', 'Cedar', t08), ('T09', 'live engine and canonical trie', t09),
         ('T10', 'bitemporal as-of semantics', t10), ('T11', 'workloads W2 and W3', t11), ('T12', 'result files', t12),
         ('T13', 'U3 package', t13), ('T14', 'hygiene and seal', t14)]


def main():
    t_all = time.time()
    report, failed = [], 0
    for tid, title, fn in TESTS:
        if ONLY and tid not in ONLY:
            continue
        CUR[0] = tid
        t0 = time.time()
        try:
            fn()
            status = 'PASS'
        except AssertionError as ex:
            status, failed = 'FAIL', failed + 1
            print('   ', str(ex)[:600])
        except Exception as ex:                          # noqa: BLE001  (a crash is a failed test, not an aborted run)
            status, failed = 'FAIL', failed + 1
            print('   ', f'{type(ex).__name__}: {ex}'[:600])
        secs = round(time.time() - t0, 1)
        report.append({'id': tid, 'title': title, 'status': status, 'checks': CHECKS[tid], 'seconds': secs})
        print(f'{tid} {status:4s} {CHECKS[tid]:>9d} checks {secs:>7.1f} s  {title}', flush=True)
    total = sum(r['checks'] for r in report)
    print(f'{len(report) - failed}/{len(report)} tests passed, {total} checks, {time.time() - t_all:.1f} s')
    if not ONLY:
        K.dump(K.RESULTS / ('u2_test_report_quick.json' if QUICK else 'u2_test_report.json'),
               {'quick': QUICK, 'passed': len(report) - failed, 'tests': len(report), 'checks': total,
                'seconds': round(time.time() - t_all, 1), 'rows': report})
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
