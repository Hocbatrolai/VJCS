import sys; sys.dont_write_bytecode = True
r"""U2 / Checkpoint 2a -- AWS IAM and Cedar as executable instances of Corollary 6.1.

IAM (corpus: the sealed MAMIP / IAMTrail snapshot, 1,729 managed policies, 10,145 statements)
  per_policy     every policy as a single-policy identity, W4 requests: reference interpreter
                 vs tree semantics vs Cert-Hier (S1, k = 16, header (ii)), every certificate
                 through the unchanged u1_algebra.verify on a view recomputed from the request;
                 the same on the checkout of the clone (one day newer) as a robustness run
  identities     identities with 1..10 attached policies; B0, S0, S1, S1D, S1H, S2, CERT*;
                 layouts doc / trie; fan-out 2 / 16; header cap; pages by decision class
  bundles        enterprise bundles of 50..500 statements
  corpus_store   the whole corpus as one account (1,729 identities in one store)
  typed          no collapse at the root: Allow / explicit Deny / implicit Deny certified
  lemma5         header 'naive' against header (ii); permissions-boundary layers
  traps          ForAllValues on an absent key, IfExists, negated operators: census and counterfactual
Cedar (cedar-policy/cedar-examples, 11 use cases with shipped expected decisions)
  shipped requests against their expected decision; request grids: interpreter vs Cert-Hier;
  header 'naive'; forbid policies skipped by an error.

Output: results/u2_iam_and_cedar.json        Run: python -I -B -X utf8 run_c2_iam_cedar.py [quick]
"""
import random
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u2_common as K  # noqa: E402
import u2_iam as I  # noqa: E402
import u2_iam_oracle as O  # noqa: E402
import u2_cedar as X  # noqa: E402
import u2_cedar_oracle as CO  # noqa: E402
from u2_common import P, D, NA  # noqa: E402

C, S, A = K.C, K.S, K.A
QUICK = 'quick' in sys.argv[1:]
OUT = K.RESULTS / ('u2_iam_and_cedar_quick.json' if QUICK else 'u2_iam_and_cedar.json')
WANT2 = {'Allow': P, 'ExplicitDeny': D, 'ImplicitDeny': D, 'Deny': D}
WANT3 = {'Allow': P, 'ExplicitDeny': D, 'ImplicitDeny': NA}
STRATS = ('B0', 'S0', 'S1', 'S1D', 'S2')


def run_tree(e, tree, items, strategies=('S1',), naive_engine=None, shrink=False, verify=True):
    """items: [(raw context, expected value, class label)].  One row per request."""
    sem = K.CE.Semantics(tree)
    man = e.manifest()
    rows = []
    for ctx, want, cls in items:
        dr = K.DReq(ctx)
        row = {'cls': cls, 'bad': int(C.decide(tree, sem, dr) != want)}
        for s in strategies:
            if s == 'B0':
                run = S.run_b0(e, dr)
            else:
                d, _, run, _ = S.prove(e, dr, s)
                row['bad'] += d != want
            ip, sp = K.run_cost(e, run)
            row[s] = ip + sp
            if s == 'S1':
                row.update(index=ip, support=sp, bytes=e.cert_bytes(run.cut, dr, run.read)[1],
                           kind=I.deny_kind(e, run) if d == D else None)
                if verify:
                    ok, _ = A.verify(e.certificate(run.cut, dr, d, run.read), man, K.View(ctx))
                    row['rejected'] = int(not ok)
                if shrink:
                    best = None
                    for s2 in ('S1', 'S1D'):
                        r2 = run if s2 == 'S1' else S.prove(e, dr, 'S1D')[2]
                        o, q = S.shrink(e, dr, r2.cut.opened, r2.read, d)
                        c = e.cost(o, q)
                        best = c if best is None else min(best, c)
                    row['CERT*'] = best
        if naive_engine is not None:
            row['naive'] = S.prove(naive_engine, dr, 'S1')[0]
            row['naive_bad'] = int(row['naive'] != want)
        rows.append(row)
    return rows


def mean(rows, col):
    xs = [r[col] for r in rows if r.get(col) is not None]
    return round(sum(xs) / len(xs), 3) if xs else None


def summary(rows, cols=('S1',)):
    out = {'requests': len(rows), 'mismatches': sum(r['bad'] for r in rows),
           'certificates_rejected': sum(r.get('rejected', 0) for r in rows),
           'by_class': dict(sorted(Counter(r['cls'] for r in rows).items())),
           'mean_pages': {c: mean(rows, c) for c in cols if any(c in r for r in rows)}}
    if any('bytes' in r for r in rows):
        out['mean_bytes_S1'] = mean(rows, 'bytes')
        out['S1_split'] = {'index': mean(rows, 'index'), 'support': mean(rows, 'support')}
    if any('naive' in r for r in rows):
        out['naive_wrong'] = sum(r['naive_bad'] for r in rows)
        out['naive_wrong_kinds'] = dict(Counter(f"{r['cls']}->{r['naive']}" for r in rows if r['naive_bad']))
    return out


def by_class(rows, cols):
    out = {}
    for cls in sorted({r['cls'] for r in rows}):
        part = [r for r in rows if r['cls'] == cls]
        out[cls] = {'requests': len(part), **{c: mean(part, c) for c in cols if any(c in r for r in part)},
                    'index': mean(part, 'index'), 'support': mean(part, 'support'), 'bytes': mean(part, 'bytes'),
                    'zero_page_certificates': sum(r.get('S1') == 0 for r in part)}
    return out


def deny_kinds(rows):
    """The two kinds of Deny certificate under the collapse, per reference class."""
    out = {}
    for cls in ('ExplicitDeny', 'ImplicitDeny'):
        for kind in ('explicit', 'default'):
            part = [r for r in rows if r['cls'] == cls and r.get('kind') == kind]
            if part:
                out[f'{cls}/{kind}-witness' if kind == 'explicit' else f'{cls}/default-refutation'] = {
                    'certificates': len(part), 'mean_pages_S1': mean(part, 'S1'), 'mean_pages_CERT*': mean(part, 'CERT*'),
                    'mean_bytes': mean(part, 'bytes'), 'zero_page': sum(r['S1'] == 0 for r in part)}
    return out


def iam_items(docs, reqs, want=WANT2, layers=None):
    out = []
    for r in reqs:
        cls = O.decide_layers(layers, r) if layers else O.decide(docs, r)
        out.append((I.ctx_of(r), want[cls], cls))
    return out


# ------------------------------------------------------------------ IAM
def part_per_policy(docs, w4, n_req, label):
    t0 = time.time()
    res, allrows = {}, {'doc': [], 'trie': []}
    cf = Counter()
    sizes = []
    for name, doc in docs.items():
        reqs = w4.requests([doc], n_req)
        items = iam_items([doc], reqs)
        for r, (_, _, cls) in zip(reqs, items):            # counterfactuals on the reference side
            if cls == 'Allow':
                O.VACUOUS_FORALL = False
                cf['allow_needs_vacuous_forall'] += O.decide([doc], r) != 'Allow'
                O.VACUOUS_FORALL = True
                O.IFEXISTS_ABSENT = False
                cf['allow_needs_ifexists_absent'] += O.decide([doc], r) != 'Allow'
                O.IFEXISTS_ABSENT = True
            cf['requests'] += 1
            cf['allow'] += cls == 'Allow'
        for layout in ('doc', 'trie'):
            tree = I.identity_tree(name, [doc], layout)
            e = I.engine(tree)
            en = I.engine(tree, mode='naive')
            allrows[layout] += run_tree(e, tree, items, ('S1',), en)
            if layout == 'doc':
                sizes.append(tree.stats['rules'])
    for layout, rows in allrows.items():
        res[layout] = summary(rows) | {'by_class': by_class(rows, ('S1',))}
    res['policies'] = len(docs)
    res['statements'] = sum(sizes)
    res['requests_per_policy'] = n_req
    res['counterfactual'] = dict(cf)
    res['seconds'] = round(time.time() - t0, 1)
    print(label, {k: (v['requests'], v['mismatches'], v['certificates_rejected'], v['naive_wrong'])
                  for k, v in res.items() if isinstance(v, dict) and 'mismatches' in v}, res['seconds'], 's', flush=True)
    return res


def sample_identities(docs, rng, n, lo=1, hi=10):
    names = sorted(docs)
    return [rng.sample(names, rng.randint(lo, hi)) for _ in range(n)]


def sample_bundles(docs, rng, n, lo=50, hi=500):
    names, out = sorted(docs), []
    size = {nm: len(I.stmts(docs[nm])) for nm in names}
    while len(out) < n:
        target, cur, tot = rng.randint(lo, hi), [], 0
        for nm in rng.sample(names, len(names)):
            if tot >= target:
                break
            if tot + size[nm] <= hi and size[nm]:
                cur.append(nm)
                tot += size[nm]
        if lo <= tot <= hi:
            out.append(cur)
    return out


def part_groups(docs, w4, groups, n_req, label, ablation=0):
    """Identities / bundles: every strategy at (k = 16, cap 64) for both layouts, the naive
    header, CERT*; S1H calibrated on the first half of the groups; ablations on a prefix."""
    t0 = time.time()
    rows = {('doc', 16): [], ('trie', 16): []}
    abl = defaultdict(list)
    capstats = defaultdict(Counter)
    stats = Counter()
    per_group = {'doc': [], 'trie': []}
    for g, names in enumerate(groups):
        gdocs = [docs[nm] for nm in names]
        reqs = w4.requests(gdocs, n_req)
        items = iam_items(gdocs, reqs)
        stats['policies'] += len(names)
        for layout in ('doc', 'trie'):
            tree = I.identity_tree(f'{label}{g}', gdocs, layout)
            e = I.engine(tree)
            en = I.engine(tree, mode='naive')
            r = run_tree(e, tree, items, STRATS, en, shrink=True)
            rows[(layout, 16)] += r
            per_group[layout].append(r)
            if layout == 'doc':
                stats['statements'] += tree.stats['rules']
            stats[f'pages_{layout}'] += len(e.pages)
            stats[f'bytes_{layout}'] += sum(pg.size for pg in e.pages.values())
            stats[f'max_page_{layout}'] = max(stats[f'max_page_{layout}'], e.max_page)
            if layout == 'doc':
                stats['policy_json_bytes'] += sum(len(K.json.dumps(d0, separators=(',', ':'))) for d0 in gdocs) * len(reqs)
            if g < ablation:
                e2 = I.engine(tree, k=2)
                abl[(layout, 'k2')] += run_tree(e2, tree, items, STRATS, None, verify=False)
                abl[(layout, 'k16')] += [x for x in r]
                for cap in (8, 16, 64, None):
                    e3 = e if cap == 64 else I.engine(tree, hcap=cap)
                    tag = 'cap_none' if cap is None else f'cap_{cap}'
                    abl[(layout, tag)] += [x for x in r] if cap == 64 else run_tree(e3, tree, items, ('S1',), None, verify=False)
                    capstats[(layout, tag)]['index_bytes'] += sum(pg.size for pg in e3.pages.values())
                    capstats[(layout, tag)]['max_page_bytes'] = max(capstats[(layout, tag)]['max_page_bytes'], e3.max_page)
    cols = STRATS + ('CERT*',)
    res = {'groups': len(groups), 'requests_per_group': n_req, 'stats': dict(stats)}
    for (layout, k), rr in rows.items():
        half = len(per_group[layout]) // 2
        calib = [x for g in per_group[layout][:half] for x in g]
        evalr = [x for g in per_group[layout][half:] for x in g]
        use_d = sum(x['S1D'] for x in calib) < sum(x['S1'] for x in calib)
        m1, md = mean(evalr, 'S1'), mean(evalr, 'S1D')
        res[f'{layout}_k{k}'] = summary(rr, cols) | {
            'by_class': by_class(rr, cols), 'deny_certificates': deny_kinds(rr),
            'S1H': {'bit_S1D': bool(use_d), 'second_half': {'S1': m1, 'S1D': md, 'S1H': md if use_d else m1,
                                                           'best': min(m1, md)}}}
    res['ablation_groups'] = ablation
    for (layout, tag), rr in abl.items():
        res[f'ablation_{layout}_{tag}'] = summary(rr, cols) | dict(capstats.get((layout, tag), {}))
    n_all = len(groups) * n_req
    res['shipping_baseline'] = {'mean_json_bytes_of_the_attached_policies': round(stats['policy_json_bytes'] / n_all, 1)}
    res['seconds'] = round(time.time() - t0, 1)
    print(label, {k: (v['requests'], v['mismatches'], v['certificates_rejected'], v.get('naive_wrong'), v['mean_pages'])
                  for k, v in res.items() if isinstance(v, dict) and 'mismatches' in v}, res['seconds'], 's', flush=True)
    return res


def part_typed(docs, w4, groups, n_req):
    """Three-valued IAM answer (root DO): what the missing collapse costs."""
    t0 = time.time()
    rows2, rows3 = [], []
    for g, names in enumerate(groups):
        gdocs = [docs[nm] for nm in names]
        reqs = w4.requests(gdocs, n_req)
        t2, t3 = I.identity_tree(f't{g}', gdocs, 'trie'), I.typed_tree(f't{g}', gdocs, 'trie')
        rows2 += run_tree(I.engine(t2), t2, iam_items(gdocs, reqs), ('S1',), None, shrink=True)
        rows3 += run_tree(I.engine(t3), t3, iam_items(gdocs, reqs, WANT3), ('S1',), None, shrink=True)
    res = {'groups': len(groups), 'collapsed_DUP': summary(rows2, ('S1', 'CERT*')) | {'by_class': by_class(rows2, ('S1', 'CERT*'))},
           'typed_DO': summary(rows3, ('S1', 'CERT*')) | {'by_class': by_class(rows3, ('S1', 'CERT*'))},
           'seconds': round(time.time() - t0, 1)}
    print('typed', res['collapsed_DUP']['mean_pages'], res['typed_DO']['mean_pages'], res['typed_DO']['mismatches'], flush=True)
    return res


def part_store(docs, w4, n_req):
    """The corpus as one account: 1,729 single-policy identities in one store."""
    res = {}
    names = sorted(docs)
    rng = random.Random(K.SEED + 5)
    picks = [rng.choice(names) for _ in range(n_req)]
    reqs = [w4.requests([docs[nm]], 1, principal='role/' + nm)[0] for nm in picks]
    for i in range(0, len(reqs), 10):                      # one request in ten from an unknown principal
        reqs[i]['principal'] = 'role/u2-unknown-principal'
    items = []
    for nm, r in zip(picks, reqs):
        cls = O.decide([docs[nm]], r) if r['principal'] == 'role/' + nm else 'ImplicitDeny'
        items.append((I.ctx_of(r), WANT2[cls], cls))
    idents = [('role/' + nm, [docs[nm]]) for nm in names]
    for layout in ('doc', 'trie'):
        t0 = time.time()
        tree = I.store_tree('corpus-' + layout, idents, layout)
        for k in (2, 16):
            t1 = time.time()
            e = I.engine(tree, k=k)
            build = time.time() - t1
            rows = run_tree(e, tree, items, ('B0', 'S0', 'S1', 'S2') if k == 16 else ('S1',), None)
            res[f'{layout}_k{k}'] = summary(rows, STRATS) | {
                'by_class': by_class(rows, ('S1',)),
                'store': {'identities': len(idents), 'rules': tree.stats['rules'], 'index_pages': len(e.pages),
                          'keys': len(e.keys), 'index_bytes': sum(pg.size for pg in e.pages.values()),
                          'max_page_bytes': e.max_page, 'depth': 1 + max(e.depth.values()), 'build_seconds': round(build, 1)}}
            print('store', layout, k, res[f'{layout}_k{k}']['mean_pages'], res[f'{layout}_k{k}']['mismatches'],
                  res[f'{layout}_k{k}']['store'], round(time.time() - t0, 1), 's', flush=True)
        sweep = {}
        for cap in (4, 8, 16, 64):                        # header cap: pages against bytes
            e = I.engine(tree, k=16, hcap=cap)
            rows = run_tree(e, tree, items, ('S1',), None, verify=False)
            sweep[str(cap)] = {'mismatches': sum(r['bad'] for r in rows), 'mean_pages_S1': mean(rows, 'S1'), 'mean_bytes_S1': mean(rows, 'bytes'),
                               'index_bytes': sum(pg.size for pg in e.pages.values()), 'max_page_bytes': e.max_page}
        res[f'{layout}_k16_cap_sweep'] = sweep
        print('store cap sweep', layout, sweep, flush=True)
    return res


def part_boundary(docs, w4, n_pairs, n_req):
    """Identity policies under a permissions boundary: DO[ DUP[DO[identity]], DUP[DO[boundary]] ]."""
    t0 = time.time()
    rng = random.Random(K.SEED + 9)
    names = sorted(docs)
    rows = []
    for g in range(n_pairs):
        ident = [docs[nm] for nm in rng.sample(names, rng.randint(1, 3))]
        bound = [docs[rng.choice(names)]]
        reqs = w4.requests(ident, n_req // 2) + w4.requests(bound, n_req - n_req // 2)
        items = iam_items(None, reqs, WANT2, layers=[ident, bound])
        tree = I.layered_tree(f'b{g}', [ident, bound], 'trie')
        rows += run_tree(I.engine(tree), tree, items, ('S1',), I.engine(tree, mode='naive'))
    res = summary(rows) | {'pairs': n_pairs, 'by_class': by_class(rows, ('S1',)),
                           'naive_false_permits': sum(r['naive'] == P and r['cls'] != 'Allow' for r in rows),
                           'naive_not_applicable': sum(r['naive'] == NA for r in rows),
                           'seconds': round(time.time() - t0, 1)}
    print('boundary', res['requests'], res['mismatches'], res['naive_wrong'], res['naive_wrong_kinds'], flush=True)
    return res


def part_traps(docs):
    """Static census of the absent-key constructs in the corpus."""
    c = Counter()
    ex = defaultdict(list)
    for name, doc in docs.items():
        hit = set()
        for st in I.stmts(doc):
            cond = st.get('Condition') or {}
            eff = st.get('Effect')
            guards = set()                       # keys whose absence makes the statement fail anyway
            for op, kv in cond.items():
                quant, base, ifx = I.split_op(op)
                for key, vals in kv.items():
                    k = key.lower()
                    if base == 'Null' and all(v.lower() == 'false' for v in I._list(vals)):
                        guards.add(k)
                    elif base != 'Null' and base not in I.NEG and quant != 'ForAllValues' and not ifx:
                        guards.add(k)
            for op, kv in cond.items():
                quant, base, ifx = I.split_op(op)
                for key in kv:
                    k = key.lower()
                    tag = None
                    if quant == 'ForAllValues' and base not in I.NEG:
                        tag = 'forallvalues_positive'
                    elif ifx:
                        tag = 'ifexists'
                    elif base in I.NEG:
                        tag = 'negated_operator'
                    if tag:
                        c[f'{eff}_{tag}_clauses'] += 1
                        if k not in guards:
                            c[f'{eff}_{tag}_unguarded'] += 1
                            hit.add(f'{eff}_{tag}_unguarded')
                            if len(ex[f'{eff}_{tag}_unguarded']) < 3:
                                ex[f'{eff}_{tag}_unguarded'].append({'policy': name, 'sid': st.get('Sid'), 'operator': op, 'key': key})
            if 'NotAction' in st:
                c[f'{eff}_NotAction'] += 1
            if 'NotResource' in st:
                c[f'{eff}_NotResource'] += 1
        for h in hit:
            c['policies_with_' + h] += 1
    return {'counts': dict(sorted(c.items())), 'examples': dict(ex)}


# ------------------------------------------------------------------ Cedar
def part_cedar(n_grid):
    res, total = {}, Counter()
    for name in X.CASES:
        t0 = time.time()
        case = X.Case(name)
        shipped = [(fn, exp, CO.authorize(case.policies, req, case.store)[0]) for fn, exp, req in case.samples]
        reqs = [r for _, _, r in case.samples] + case.grid(n_grid)
        items, errs = [], Counter()
        for r in reqs:
            dec, permits, forbids, errors = CO.authorize(case.policies, r, case.store)
            items.append((X.CedarCtx(case.store, r), WANT2[dec], dec))
            err_forbid = [p for p in case.policies if p.pid in errors and p.effect == 'forbid']
            errs['requests_with_a_policy_error'] += bool(errors)
            errs['requests_with_a_forbid_skipped_by_error'] += bool(err_forbid)
            errs['allow_while_a_forbid_was_skipped'] += bool(err_forbid) and dec == 'Allow'
        tree = X.policy_tree(name, case.policies)
        row = {'policies': len(case.policies), 'permit': sum(p.effect == 'permit' for p in case.policies),
               'forbid': sum(p.effect == 'forbid' for p in case.policies), 'template_links': len(case.links),
               'entities': len(case.store.attrs), 'leaf_keys': sum(K.spec_of(k)[0] == 'cl' for k in tree.keys),
               'shipped_requests': len(shipped), 'shipped_matching_expected': sum(e == d for _, e, d in shipped),
               'errors': dict(errs)}
        for k in (2, 16):
            e = X.engine(tree, k)
            rows = run_tree(e, tree, items, STRATS, X.engine(tree, k, 'naive'), shrink=True)
            row[f'k{k}'] = summary(rows, STRATS + ('CERT*',)) | {'by_class': by_class(rows, ('S1', 'CERT*')),
                                                                'index_pages': len(e.pages), 'keys': len(e.keys)}
        row['seconds'] = round(time.time() - t0, 1)
        res[name] = row
        for key in ('shipped_requests', 'shipped_matching_expected', 'policies'):
            total[key] += row[key]
        for key in ('requests', 'mismatches', 'certificates_rejected', 'naive_wrong'):
            total[key] += row['k16'][key]
            total[key + '_k2'] += row['k2'][key]
        total.update(errs)
        print('cedar', name, row['shipped_matching_expected'], '/', row['shipped_requests'], row['k16']['requests'],
              row['k16']['mismatches'], row['k16']['naive_wrong'], row['k16']['mean_pages'], flush=True)
    return {'cases': res, 'total': dict(total)}


def main():
    t0 = time.time()
    docs, bad = I.load_corpus('snapshot')
    head, bad_head = I.load_corpus('head')
    reg = I.load_registry()
    res = {'meta': {'quick': QUICK, 'seed': K.SEED, 'fanout': 16, 'header_mode': 'ii', 'header_cap': 64,
                    'oracle': 'u2_iam_oracle / u2_cedar_oracle (documented semantics; no AWS or Cedar binary was called)'},
           'iam': {'corpus': {'snapshot': I.corpus_stats(docs) | {'unparsable': bad},
                              'head_checkout': I.corpus_stats(head) | {'unparsable': bad_head},
                              'registry_actions': sum(len(v) for v in reg.values()), 'registry_services': len(reg)}}}
    iam = res['iam']
    iam['traps'] = part_traps(docs)
    w4 = I.W4(reg)
    iam['per_policy'] = part_per_policy(docs, w4, 2 if QUICK else 8, 'per_policy')
    iam['per_policy_head'] = part_per_policy(head, I.W4(reg, K.SEED + 1), 1 if QUICK else 4, 'per_policy_head')
    rng = random.Random(K.SEED + 2)
    idents = sample_identities(docs, rng, 30 if QUICK else 400)
    iam['identities'] = part_groups(docs, w4, idents, 10 if QUICK else 30, 'identities', 5 if QUICK else 100)
    bundles = sample_bundles(docs, rng, 5 if QUICK else 60)
    iam['bundles'] = part_groups(docs, w4, bundles, 10 if QUICK else 40, 'bundles', 2 if QUICK else 20)
    iam['typed'] = part_typed(docs, w4, idents[:10 if QUICK else 200], 10 if QUICK else 30)
    iam['boundary'] = part_boundary(docs, w4, 20 if QUICK else 300, 10 if QUICK else 30)
    iam['corpus_store'] = part_store(docs, w4, 200 if QUICK else 3000)
    res['cedar'] = part_cedar(150 if QUICK else 1500)
    parts = [iam['per_policy']['doc'], iam['per_policy']['trie'], iam['per_policy_head']['doc'], iam['per_policy_head']['trie']]
    parts += [v for sec in ('identities', 'bundles', 'corpus_store') for k, v in iam[sec].items()
              if isinstance(v, dict) and 'mismatches' in v and not k.startswith('ablation_') or k in ('ablation_doc_k2', 'ablation_trie_k2')]
    parts += [iam['typed']['collapsed_DUP'], iam['typed']['typed_DO'], iam['boundary']]
    iam['total'] = {'request_evaluations': sum(p['requests'] for p in parts), 'mismatches': sum(p['mismatches'] for p in parts),
                    'certificates_rejected': sum(p['certificates_rejected'] for p in parts),
                    'naive_wrong': sum(p.get('naive_wrong', 0) for p in parts),
                    'naive_checked': sum(p['requests'] for p in parts if 'naive_wrong' in p)}
    res['meta']['seconds'] = round(time.time() - t0, 1)
    K.dump(OUT, res)
    print('IAM total', iam['total'], '| Cedar total', res['cedar']['total'], '|', res['meta']['seconds'], 's')


if __name__ == '__main__':
    main()
