import sys; sys.dont_write_bytecode = True
r"""U2 / Checkpoint 3 -- E7 (epoch maintenance on real churn) and E8 (as-of certificates under
real retroactive updates) on two real bitemporal histories.

  uci        Amazon access samples, history file: 715,651 add / remove events, REQUEST_DATE =
             valid time v, AUTHORIZATION_DATE = recorded time t.  The store is replayed with
             epochs of 7 days, 1 day and 1 hour (every page really rebuilt and hashed).
             E7: dirty pages per epoch against the pages of the store and the facts changed.
             E8: workload W5 -- queries (login, target, v) placed on the real time line --
             answered online on the manifest in force, and again once everything is known;
             compared with a store that has the recorded-time axis only.
  iamtrail   git history of the AWS managed policies (IAMTrail; the first 105 commits are
             those of SummitRoute/aws_managed_policies): version CreateDate = v, commit time
             = t.  Statement-level bitemporal store, one epoch per day with commits.
  merge      writes results/u2_e7_epoch_churn.json and results/u2_e8_bitemporal_asof.json.

Run:  python -I -B -X utf8 run_c3_bitemporal.py uci|iamtrail|merge [quick]
"""
import calendar
import json
import math
import random
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'src'))
import u2_common as K  # noqa: E402
import u2_bitemporal as B  # noqa: E402
import u2_iam as I  # noqa: E402
import u2_iam_oracle as O  # noqa: E402
from u2_common import P, D  # noqa: E402

A, S = K.A, K.S
ARGS = sys.argv[1:]
QUICK = 'quick' in ARGS
HOUR, DAY, WEEK = 3600, 86400, 604800
INF = 1 << 62
TAG = '_quick' if QUICK else ''


def zipf_slope(counter, top=100):
    fr = sorted(counter.values(), reverse=True)[:top]
    xs, ys = [math.log(i + 1) for i in range(len(fr))], [math.log(f) for f in fr]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return round(-sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs), 3)


def e7_summary(rows, skip_first=0):
    """Epoch rows -> the E7 table.  skip_first: bootstrap epochs left out of the churn statistics."""
    body = [r for r in rows[skip_first:] if r['changed']]
    share = [r['dirty'] / r['pages'] for r in body]
    per = [r['dirty'] / r['changed'] for r in body]
    x = [r['changed'] * math.log(max(r['pages'], 2), 16) for r in body]
    y = [r['dirty'] for r in body]
    beta = sum(a * b for a, b in zip(x, y)) / sum(a * a for a in x)
    ss_res = sum((b - beta * a) ** 2 for a, b in zip(x, y))
    my = sum(y) / len(y)
    ss_tot = sum((b - my) ** 2 for b in y) or 1.0
    buckets = defaultdict(list)
    for r in body:
        buckets[int(math.log10(max(r['pages'], 1)))].append(r)
    by_size = {f'1e{b}..1e{b + 1} pages': {'epochs': len(v), 'mean_dirty_per_changed_fact': round(sum(r['dirty'] for r in v) / sum(r['changed'] for r in v), 3),
                                          'mean_log16_pages': round(sum(math.log(r['pages'], 16) for r in v) / len(v), 2),
                                          'mean_dirty_share_percent': round(100 * sum(r['dirty'] / r['pages'] for r in v) / len(v), 3)}
               for b, v in sorted(buckets.items())}
    med = sorted(body, key=lambda r: r['events'])[len(body) // 2]
    peak = max(body, key=lambda r: r['events'])
    pick = lambda r: {k: (round(r[k], 4) if k == 'seconds' else r[k]) for k in ('epoch_end', 'events', 'changed', 'dirty', 'pages', 'seconds')} | {  # noqa: E731
        'dirty_share_percent': round(100 * r['dirty'] / r['pages'], 3)}
    tot_d, tot_s = sum(r['dirty'] for r in rows), sum(r['seconds'] for r in rows)
    return {'epochs': len(rows), 'epochs_with_changes': len(body), 'events': sum(r['events'] for r in rows),
            'facts_changed': sum(r['changed'] for r in rows), 'pages_rebuilt_with_a_new_hash': tot_d,
            'final_pages': rows[-1]['pages'],
            'full_republication_pages': sum(r['pages'] for r in body),
            'saving_factor_vs_full_republication': round(sum(r['pages'] for r in body) / max(1, sum(r['dirty'] for r in body)), 1),
            'dirty_share_of_store_percent': {k: round(100 * v, 4) if k != 'n' else v for k, v in K.quantiles(share).items()},
            'dirty_pages_per_changed_fact': K.quantiles(per),
            'fit_dirty_equals_beta_changed_log16_pages': {'beta': round(beta, 4), 'r2': round(1 - ss_res / ss_tot, 4)},
            'by_store_size': by_size, 'median_epoch': pick(med), 'peak_epoch': pick(peak),
            'publish_seconds': {'total': round(tot_s, 1), 'per_epoch': {k: round(v, 5) if k != 'n' else v for k, v in K.quantiles([r['seconds'] for r in body]).items()},
                                'pages_per_second': round(tot_d / tot_s) if tot_s else None}}


# ------------------------------------------------------------------ UCI
def uci_stats(events):
    lags = [t - v for t, v, *_ in events]
    n = len(events)
    days = Counter(t // DAY for t, *_ in events)
    pairs = {(e[3], e[4]) for e in events}
    return {'events': n, 'add': sum(e[2] for e in events), 'remove': sum(1 - e[2] for e in events),
            'users': len({e[4] for e in events}), 'targets': len({e[3] for e in events}), 'pairs': len(pairs),
            'recorded_time_range': [events[0][0], events[-1][0]],
            'lag_seconds': K.quantiles(lags), 'lag_negative': sum(x < 0 for x in lags),
            'retroactive_share_by_epoch': {lbl: round(sum(x > sec for x in lags) / n, 5)
                                           for lbl, sec in (('1min', 60), ('1h', HOUR), ('1d', DAY), ('7d', WEEK))},
            'events_per_recorded_day': K.quantiles(list(days.values())) | {'days': len(days)},
            'events_per_target_zipf_slope_top100': zipf_slope(Counter(e[3] for e in events))}


def w5_queries(events, rng, n):
    """Workload W5: queries on the real time line.  Families:
       A  use after grant: an event's pair, asked up to one day after the event was recorded
       B  unrelated pair: a random login and a random target of the log, same instants
       C  valid-time anchored: an event's pair, asked within the hour after its REQUEST_DATE"""
    users, targets = sorted({e[4] for e in events}), sorted({e[3] for e in events})
    out = []
    for i in range(n):
        e = events[rng.randrange(len(events))]
        fam = 'ABC'[i % 3]
        if fam == 'A':
            out.append(('A', (e[3], e[4]), e[0] + rng.randrange(DAY)))
        elif fam == 'B':
            out.append(('B', (rng.choice(targets), rng.choice(users)), e[0] + rng.randrange(DAY)))
        else:
            out.append(('C', (e[3], e[4]), e[1] + rng.randrange(HOUR)))
    return out


def e8_reference(queries, log, deltas):
    """Reference semantics only (no index): what each kind of store answers.
       asof_online          bitemporal store, manifest in force at the query instant, v = now
       fresh_bitemporal     the same with a manifest published at the query instant (epoch -> 0)
       truth                bitemporal store once every event is recorded, same v
       one_axis_cache       a store with the recorded-time axis only (events applied in arrival
                            order), read at the manifest in force / at the query instant; asked
                            later about v it can only show that snapshot, so its error against
                            the truth never heals."""
    res = {}
    for lbl, delta in deltas:
        fam = defaultdict(Counter)
        for f, pair, tau in queries:
            cut = (tau // delta) * delta - 1                 # last instant covered by a published epoch
            truth = log.state(pair, tau, INF)
            online = log.state(pair, tau, cut)
            fresh = log.state(pair, tau, tau)
            txc = log.tx_state(pair, cut)
            txf = log.tx_state(pair, tau)
            c = fam[f]
            c['queries'] += 1
            c['truth_permit'] += truth
            c['asof_online_differs_from_final_truth'] += online != truth
            c['  of_which_false_permit'] += online and not truth
            c['  of_which_stale_deny'] += truth and not online
            c['fresh_bitemporal_differs_from_truth'] += fresh != truth
            c['publication_lag_only'] += online != fresh
            c['one_axis_cache_differs_from_truth'] += txc != truth
            c['  one_axis_false_permit'] += txc and not truth
            c['  one_axis_stale_deny'] += truth and not txc
            c['one_axis_fresh_cache_differs_from_truth'] += txf != truth
            c['one_axis_cache_differs_from_asof_online'] += txc != online
        tot = Counter()
        for c in fam.values():
            tot.update(c)
        res[lbl] = {f: dict(c) for f, c in sorted(fam.items())} | {'all': dict(tot)}
        for row in res[lbl].values():
            for key in ('asof_online_differs_from_final_truth', 'fresh_bitemporal_differs_from_truth',
                        'one_axis_cache_differs_from_truth', 'one_axis_fresh_cache_differs_from_truth'):
                row[key + '_percent'] = round(100 * row[key] / row['queries'], 3)
    return res


def convergence(log):
    """Pairs whose final state depends on the axis the events are ordered by."""
    c = Counter()
    examples = []
    for pair, evs in log.by_pair.items():
        if len(evs) < 2:
            continue
        c['pairs_with_2plus_events'] += 1
        by_v = [e[3] for e in evs]
        by_t = [e[3] for e in sorted(evs, key=lambda e: (e[1], e[2]))]
        c['order_differs'] += by_v != by_t
        if by_v[-1] != by_t[-1]:
            c['final_state_differs'] += 1
            c['recorded_order_ends_granted_valid_order_ends_revoked' if by_t[-1] else
              'recorded_order_ends_revoked_valid_order_ends_granted'] += 1
            if len(examples) < 3:
                examples.append({'target': pair[0], 'login': pair[1], 'events_v_t_kind': [(e[0], e[1], 'add' if e[3] else 'remove') for e in evs[-4:]]})
    return dict(c) | {'examples': examples}


def part_uci():
    t0 = time.time()
    events, clean = B.load_uci()
    if QUICK:
        events = events[:60000]
    log = B.PairLog(events)
    res = {'cleaning': clean, 'statistics': uci_stats(events), 'convergence': convergence(log)}
    rng = random.Random(K.SEED + 21)
    queries = w5_queries(events, rng, 3000 if QUICK else 30000)
    res['e8_reference'] = {'queries': len(queries),
                           'by_epoch': e8_reference(queries, log, (('1h', HOUR), ('1d', DAY), ('7d', WEEK)))}
    print('uci reference', {k: v['all'] for k, v in res['e8_reference']['by_epoch'].items()}, round(time.time() - t0, 1), 's', flush=True)
    # ---- replays
    cert_q = sorted(queries[:900 if QUICK else 9000], key=lambda q: q[2])
    res['e7'], roots = {}, {}
    for lbl, delta in (('7d', WEEK), ('1d', DAY), ('1h', HOUR)):
        store = B.IntervalStore('uci-' + lbl, 'resource', 'subject')
        state = {'i': 0, 'issued': [], 'acc': Counter()}

        def answer_until(limit, delta=delta, store=store, state=state):
            """Answer every pending query whose manifest in force is the current one."""
            man = None
            while state['i'] < len(cert_q) and (cert_q[state['i']][2] // delta) * delta < limit:
                f, pair, tau = cert_q[state['i']]
                state['i'] += 1
                if man is None:
                    m = store.eng.manifest()
                    man = {'root': m['root'], 'keys': list(m['keys']), 'xi': list(m['xi'])}
                ctx = store.ctx(pair[0], tau, pair[1])
                d, run, ok, cert = store.prove(ctx, 'S1', man)
                ref = log.state(pair, tau, (tau // delta) * delta - 1)
                a = state['acc']
                a['certificates'] += 1
                a['decision_differs_from_reference_asof'] += (d == P) != ref
                a['rejected_at_issue'] += not ok
                a['pages'] += len(run.cut.opened)
                a['bytes'] += store.eng.cert_bytes(run.cut, K.DReq(ctx), run.read)[1]
                state['issued'].append((f, pair, tau, d, cert, man))

        rows = B.replay_uci(events, delta, store, before_epoch=answer_until if lbl == '1d' else None)
        if lbl == '1d':
            answer_until(INF)
        res['e7'][lbl] = e7_summary(rows) | {'rules': len(store.items), 'containers': len(store.shape_items),
                                             'manifest_root_header_bytes': len(json.dumps(store.eng.root_hdr)),
                                             'index_bytes': sum(pg.size for pg in store.eng.pages.values())}
        roots[lbl] = store.root_hash()
        print('uci e7', lbl, {k: res['e7'][lbl][k] for k in ('epochs', 'pages_rebuilt_with_a_new_hash', 'final_pages', 'saving_factor_vs_full_republication',
                                                              'fit_dirty_equals_beta_changed_log16_pages', 'publish_seconds')}, round(time.time() - t0, 1), 's', flush=True)
        if lbl == '1d':
            a = state['acc']
            final_man = store.eng.manifest()
            late = Counter()
            for f, pair, tau, d, cert, man in state['issued']:
                ctx = store.ctx(pair[0], tau, pair[1])
                late['reverified_against_own_manifest'] += A.verify(cert, man, K.View(ctx))[0]
                late['accepted_against_final_manifest'] += A.verify(cert, final_man, K.View(ctx))[0]
                d2, run2, ok2, _ = store.prove(ctx)
                late['final_store_differs_from_truth'] += (d2 == P) != log.state(pair, tau, INF)
                late['final_certificate_rejected'] += not ok2
                late['decision_changed_since_issue'] += d2 != d
                late[f'decision_changed_family_{f}'] += d2 != d
                late['  changed_permit_to_deny'] += d == P and d2 == D
                late['  changed_deny_to_permit'] += d == D and d2 == P
            n = a['certificates']
            res['e8_certificates'] = {'epoch': '1d', 'issued_online': n,
                                      'decision_differs_from_reference_asof': a['decision_differs_from_reference_asof'],
                                      'rejected_at_issue': a['rejected_at_issue'],
                                      'mean_pages': round(a['pages'] / n, 3), 'mean_bytes': round(a['bytes'] / n, 1),
                                      'audit_at_the_end': dict(late),
                                      'decision_changed_since_issue_percent': round(100 * late['decision_changed_since_issue'] / n, 3)}
            print('uci e8 certificates', res['e8_certificates'], flush=True)
            if not QUICK:                               # incremental publication = a fresh build of the final tree
                full = K.Engine2(store.tree, store.eng.xi, 16, 'ii', epoch=b'u2-live', hcap=64, free=store.eng.free_bases)
                res['incremental_equals_full_rebuild'] = full.root_hdr == store.eng.root_hdr
                print('uci full rebuild equal', res['incremental_equals_full_rebuild'], len(full.pages), flush=True)
            K.dump(K.WORK / f'c3_uci_final_store{TAG}.json', {'root': store.eng.root_hdr, 'pages': len(store.eng.pages)})
    res['history_independence'] = {'root_hashes': roots, 'all_equal': len(set(roots.values())) == 1}
    res['seconds'] = round(time.time() - t0, 1)
    K.dump(K.WORK / f'c3_uci{TAG}.json', res)
    print('uci done', res['history_independence'], res['seconds'], 's')


# ------------------------------------------------------------------ IAMTrail
def load_iam_history():
    src = K.EXT / 'IAMTrail'
    repo = B.borrow_repo(src, 'iamtrail')
    head = B.head_of(src)
    hist = B.git_history(repo, head)
    dep_hist = B.git_history(repo, head, 'DEPRECATED.json')
    blobs = {b for c in hist for _, _, b in c[2]} | {b for c in dep_hist for _, _, b in c[2]}
    fetched = B.fetch_blobs(repo, blobs)
    data = B.read_blobs(repo, blobs)
    total = int(B._git(repo, 'rev-list', '--count', head).decode())
    src2 = K.EXT / 'aws_managed_policies'
    mine = set(B._git(repo, 'rev-list', head).decode().split())
    theirs = B._git(src2, 'rev-list', B.head_of(src2)).decode().split()
    meta = {'head': head, 'commits': total, 'commits_touching_policies': len(hist),
            'file_events': dict(Counter(s for c in hist for s, _, _ in c[2])), 'distinct_blobs': len(blobs),
            'blobs_fetched_by_this_run': fetched['fetched'], 'blob_bytes': sum(len(v) for v in data.values()),
            'objects_held_by_the_borrowing_repository': int(next(
                ln.split(':')[1] for ln in B._git(repo, 'count-objects', '-v').decode().splitlines() if ln.startswith('in-pack'))),
            'aws_managed_policies_commits': len(theirs), 'aws_managed_policies_commits_shared': sum(x in mine for x in theirs)}
    return hist, dep_hist, data, meta


def part_iamtrail():
    t0 = time.time()
    hist, dep_hist, data, meta = load_iam_history()
    parsed = {b: B.parse_version(raw) for b, raw in data.items()}
    stmts_cache = {}

    def stmts_of(blob):
        r = stmts_cache.get(blob)
        if r is None:
            r = stmts_cache[blob] = [B.stmt_key(st) for st in I.stmts(parsed[blob][0])]
        return r

    # ---- the recorded events, in commit order
    events, st = [], Counter()                          # (t, name, v, blob | None)
    last = {}
    lags, lag_year, per_policy, diff_share = [], defaultdict(list), Counter(), []
    boot_t = hist[0][1]
    canon = {}

    def canonical(blob):
        r = canon.get(blob)
        if r is None:
            r = canon[blob] = json.dumps(parsed[blob][0]['PolicyVersion'].get('Document'), sort_keys=True)
        return r

    for sha, t, files in hist:
        st['commits_with_100plus_policy_files'] += len(files) >= 100
        for status, path, blob in files:
            name = path.split('/', 1)[1]
            pv = parsed.get(blob)
            if pv is None or pv[2] is None:
                st['unparsable_or_undated'] += 1
                continue
            doc, vid, v = pv
            prev = last.get(name)
            if prev is not None:
                pvid, pv_v, pblob = prev
                if vid == pvid and v == pv_v:
                    if canonical(blob) == canonical(pblob):
                        st['file_rewritten_same_version_same_document'] += 1     # formatting of the tracker only
                        continue
                    st['same_version_document_differs'] += 1
                elif vid and pvid and vid[1:].isdigit() and pvid[1:].isdigit():
                    step = int(vid[1:]) - int(pvid[1:])
                    st['version_step_1'] += step == 1
                    st['version_skipped'] += step > 1
                    st['versions_never_recorded'] += max(0, step - 1)
                    st['version_number_went_back'] += step < 0
                    st['same_version_number_new_CreateDate'] += step == 0
                st['create_date_before_previous'] += v < pv_v
                a, b = {h for h, _ in stmts_of(pblob)}, {h for h, _ in stmts_of(blob)}
                diff_share.append(len(a ^ b) / max(1, len(a | b)))
                st['statements_added'] += len(b - a)
                st['statements_removed'] += len(a - b)
                st['statements_kept'] += len(a & b)
                st['updates_without_statement_change'] += a == b
            else:
                st['first_records'] += 1
            events.append((t, name, v, blob))
            per_policy[name] += 1
            if t != boot_t:
                lags.append(t - v)
                lag_year[time.gmtime(t).tm_year].append(t - v)
            last[name] = (vid, v, blob)
    dep_seen = {}
    for sha, t, files in dep_hist:
        try:
            cur = json.loads(data[files[0][2]].decode('utf-8'))
        except (KeyError, ValueError):
            continue
        if isinstance(cur, dict):
            pairs = list(cur.items())
        else:                                            # older layout: a list of names (no date)
            pairs = [(x if isinstance(x, str) else str(x.get('PolicyName', x)), None) for x in cur]
        for name, day in pairs:
            if name not in dep_seen:
                try:
                    v = calendar.timegm(time.strptime(str(day)[:10], '%Y-%m-%d'))
                except (ValueError, TypeError):
                    v = t                                # no date given: valid until it was recorded
                dep_seen[name] = (t, v)
    for name, (t, v) in dep_seen.items():
        events.append((t, name, v, None))
    events.sort(key=lambda e: e[0])
    if QUICK:
        events = [e for e in events if e[0] < boot_t + 500 * DAY]
    n_l = len(lags)
    meta.update({'recorded_versions': sum(1 for e in events if e[3]), 'policies': len(per_policy), 'deprecations_recorded': len(dep_seen),
                 'records_per_policy': K.quantiles(list(per_policy.values())), 'version_sequence': dict(st),
                 'statement_change_share_per_update': K.quantiles(diff_share),
                 'lag_seconds_commit_minus_CreateDate': K.quantiles(lags), 'lag_negative': sum(x < 0 for x in lags),
                 'median_lag_hours_by_commit_year': {str(y): round(sorted(v)[len(v) // 2] / 3600, 2) for y, v in sorted(lag_year.items())},
                 'records_by_commit_year': {str(y): len(v) for y, v in sorted(lag_year.items())},
                 'retroactive_share_by_epoch': {lbl: round(sum(x > sec for x in lags) / n_l, 5)
                                                for lbl, sec in (('1h', HOUR), ('1d', DAY), ('7d', WEEK))},
                 'bootstrap_commit_files': len(hist[0][2])})
    print('iamtrail history', {k: meta[k] for k in ('commits', 'commits_touching_policies', 'recorded_versions', 'policies',
                                                    'deprecations_recorded', 'retroactive_share_by_epoch', 'version_sequence')},
          round(time.time() - t0, 1), 's', flush=True)
    log = B.VersionLog()
    for t, name, v, blob in events:
        log.add(name, t, v, blob)

    # ---- queries (E8): requests around real version changes
    rng = random.Random(K.SEED + 31)
    w4 = I.W4(I.load_registry(), K.SEED + 32)
    updates = [(t, name, v, blob) for t, name, v, blob in events if blob and t != boot_t]
    prev_blob, queries = {}, []
    for t, name, v, blob in events:
        if blob is None:
            continue
        old = prev_blob.get(name)
        prev_blob[name] = blob
        if old is None or t == boot_t or rng.random() > (0.6 if QUICK else 0.25):
            continue
        req = w4.requests([parsed[old][0], parsed[blob][0]], 1, principal='role/' + name)[0]
        fam = rng.choice('ABC')
        if fam == 'A':                                   # in flight: AWS has switched, the tracker has not recorded it
            tau = rng.randrange(min(v, t), max(v, t) + 1)
        elif fam == 'B':                                 # after the record
            tau = t + rng.randrange(DAY)
        else:                                            # an older valid time
            tau = v - rng.randrange(1, 30 * DAY)
        queries.append((fam, name, req, tau))
    queries.sort(key=lambda q: q[3])

    def reference(name, req, tau, t):
        blob = log.version_at(name, tau, t)
        return 'ImplicitDeny' if blob is None else O.decide([parsed[blob][0]], req)

    # ---- replay, one epoch per recorded day
    store = B.IamStore('iamtrail')
    cur_items = defaultdict(dict)
    rows, state = [], {'i': 0, 'issued': [], 'acc': Counter()}

    def ctx_of(name, req, tau):
        d = dict(I.ctx_of(req).d)
        d['vtime'] = (int(tau),)
        return K.Ctx(d)

    def answer_until(limit):
        man = None
        while state['i'] < len(queries) and (queries[state['i']][3] // DAY) * DAY < limit:
            fam, name, req, tau = queries[state['i']]
            state['i'] += 1
            if man is None:
                m = store.eng.manifest()
                man = {'root': m['root'], 'keys': list(m['keys']), 'xi': list(m['xi'])}
            ctx = ctx_of(name, req, tau)
            d, run, ok, cert = store.prove(ctx, 'S1', man)
            ref = reference(name, req, tau, (tau // DAY) * DAY - 1)
            a = state['acc']
            a['certificates'] += 1
            a['decision_differs_from_reference_asof'] += (d == P) != (ref == 'Allow')
            a['rejected_at_issue'] += not ok
            ip, sp = K.run_cost(store.eng, run)
            a['pages'] += ip + sp
            state['issued'].append((fam, name, req, tau, d, cert, man))

    i, n = 0, len(events)
    while i < n:
        ep = events[i][0] // DAY
        j, names = i, set()
        while j < n and events[j][0] // DAY == ep:
            names.add(events[j][1])
            j += 1
        end = (ep + 1) * DAY
        answer_until(end)
        changes = {}
        for name in names:
            new = log.statement_intervals(name, end - 1, stmts_of)
            who = 'role/' + name
            for h in set(cur_items[name]) | set(new):
                changes[(who, h)] = new.get(h)
            cur_items[name] = new
        stt = store.apply(changes)
        rows.append({'epoch_end': end, 'events': j - i, 'pairs': len(names), 'changed': stt['changed_facts'], 'dirty': stt['dirty'],
                     'rebuilt': stt['rebuilt'], 'removed': stt['removed'], 'pages': stt['pages'], 'seconds': stt['seconds']})
        i = j
    answer_until(INF)
    res = {'history': meta,
           'e7': {'1d': e7_summary(rows, skip_first=1) | {'bootstrap_epoch': rows[0], 'statement_rules': len(store.items),
                                                          'policies': len(store.shape_items), 'keys': len(store.eng.keys),
                                                          'index_bytes': sum(pg.size for pg in store.eng.pages.values())}}}
    print('iamtrail e7', {k: res['e7']['1d'][k] for k in ('epochs', 'pages_rebuilt_with_a_new_hash', 'final_pages', 'saving_factor_vs_full_republication',
                                                         'fit_dirty_equals_beta_changed_log16_pages', 'publish_seconds')}, round(time.time() - t0, 1), 's', flush=True)
    a = state['acc']
    final_man = store.eng.manifest()
    late = Counter()
    for fam, name, req, tau, d, cert, man in state['issued']:
        ctx = ctx_of(name, req, tau)
        late['reverified_against_own_manifest'] += A.verify(cert, man, K.View(ctx))[0]
        late['accepted_against_final_manifest'] += A.verify(cert, final_man, K.View(ctx))[0]
        d2, run2, ok2, _ = store.prove(ctx)
        truth = reference(name, req, tau, INF)
        late['final_store_differs_from_truth'] += (d2 == P) != (truth == 'Allow')
        late['final_certificate_rejected'] += not ok2
        late['decision_changed_since_issue'] += d2 != d
        late[f'queries_family_{fam}'] += 1
        late[f'decision_changed_family_{fam}'] += d2 != d
        late['  changed_permit_to_deny'] += d == P and d2 == D
        late['  changed_deny_to_permit'] += d == D and d2 == P
    nq = max(1, a['certificates'])
    res['e8'] = {'epoch': '1d', 'queries': a['certificates'],
                 'families': {'A': 'valid time between CreateDate and the commit that recorded the version',
                              'B': 'within a day after the record', 'C': 'up to 30 days before CreateDate'},
                 'decision_differs_from_reference_asof': a['decision_differs_from_reference_asof'],
                 'rejected_at_issue': a['rejected_at_issue'], 'mean_pages': round(a['pages'] / nq, 3),
                 'audit_at_the_end': dict(late),
                 'decision_changed_since_issue_percent': round(100 * late['decision_changed_since_issue'] / nq, 3)}
    # The key table of this store is append-only (a page names a key by its number), so a fresh
    # engine would number the keys differently.  The check here recomputes EVERY page of the
    # final tree inside the live engine: no hash may change.
    root_before = store.root_hash()
    again = store.eng.refresh(list(store.tb.nodes))
    res['full_recomputation'] = {'pages_recomputed': again['rebuilt'], 'pages_with_a_new_hash': again['dirty'],
                                 'root_unchanged': store.root_hash() == root_before, 'seconds': round(again['seconds'], 1)}
    res['seconds'] = round(time.time() - t0, 1)
    K.dump(K.WORK / f'c3_iamtrail{TAG}.json', res)
    print('iamtrail e8', res['e8'], res['full_recomputation'], res['seconds'], 's')


def part_merge():
    uci, iam = K.load(K.WORK / f'c3_uci{TAG}.json'), K.load(K.WORK / f'c3_iamtrail{TAG}.json')
    e7 = {'meta': {'quick': QUICK, 'k': 16, 'index': 'canonical 16-ary radix trie, header (ii), one-token prefix targets',
                   'dirty': 'pages whose SHA-256 is new after the epoch (every page really rebuilt and hashed)'},
          'uci': {'cleaning': uci['cleaning'], 'statistics': uci['statistics'], 'epochs': uci['e7'],
                  'history_independence': uci['history_independence'],
                  'incremental_equals_full_rebuild': uci.get('incremental_equals_full_rebuild')},
          'iamtrail': {'history': iam['history'], 'epochs': iam['e7'],
                       'full_recomputation': iam.get('full_recomputation')}}
    e8 = {'meta': {'quick': QUICK, 'asof': 'manifest of the last epoch that ended by the query instant; request attribute vtime = v'},
          'uci': {'reference': uci['e8_reference'], 'certificates': uci['e8_certificates'], 'convergence': uci['convergence'],
                  'retroactive_share_by_epoch': uci['statistics']['retroactive_share_by_epoch']},
          'iamtrail': iam['e8'] | {'retroactive_share_by_epoch': iam['history']['retroactive_share_by_epoch']}}
    K.dump(K.RESULTS / f'u2_e7_epoch_churn{TAG}.json', e7)
    K.dump(K.RESULTS / f'u2_e8_bitemporal_asof{TAG}.json', e8)
    print('merged')


if __name__ == '__main__':
    part = next((a for a in ARGS if a != 'quick'), 'merge')
    {'uci': part_uci, 'iamtrail': part_iamtrail, 'merge': part_merge}[part]()
