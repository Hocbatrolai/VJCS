import sys; sys.dont_write_bytecode = True
r"""Bitemporal policy stores over the U1 page format, and the two real histories behind them.

Model.  A fact (container c, item i) carries the valid-time intervals during which it holds,
as known at a recorded (transaction) time t.  The store of epoch e holds everything recorded
up to the end of e:

    root DUP                                   default deny
      C  (radix trie over h(c), 16-ary)        vertex target  "^prefix" in hpx(container attr)
        c:<c>                                  container; target  "=h(c)~c" in hpx(...)
          (radix trie over the items of c)     vertex target on the item attribute, if any
            c:<c>|i:<i>   rule                 base target and condition of the item, and
                                               OR over its intervals  (a <= v  and  v < b)

The trie is canonical (a function of the key set: a vertex is split by the next hash digit
as soon as it holds more than k keys; a digit with one key keeps the key as a direct child),
so the pages of a store do not depend on the order in which facts arrived, and an insertion
touches one root-to-leaf path.

A query "as of (v, t)" is answered on the manifest of the last epoch that ended by t, with
the request attribute vtime = v.  A retroactive fact (valid time in the past of its recording)
changes the intervals of old valid times in a NEW epoch only; certificates issued against an
older manifest stay verifiable against that manifest for ever.

Histories
  UCI    Amazon access samples, history file: add / remove access events with REQUEST_DATE
         (valid time v) and AUTHORIZATION_DATE (recorded time t).  Container = target
         (permission), item = login, rule Permit.
  IAMTrail  git history of the AWS managed policies: a version of a policy is recorded at the
         commit time t and valid from its CreateDate v.  Container = policy (as the identity
         that holds exactly this policy), item = one statement (by content hash), valid while
         a version that contains it is the default version.
"""
import bisect
import hashlib
import json
import os
import subprocess
from collections import defaultdict
from datetime import datetime, timezone

import u2_common as K
import u2_iam as I
from u2_common import P, TRUE

KV = K.dkey('raw', 'vtime', dtype='integer')
UCI_CSV = K.EXT / 'uci_amazon' / 'amzn-anon-access-samples-history-2.0.csv'
GIT = r'D:\Git\cmd\git.exe'
OPEN = None                                       # an interval that has not ended


def trie_shape(root_id, items, k):
    """Canonical radix trie.  items: sorted [(hash string, child id)].
    Returns {vertex id: (prefix, [child ids])}; the root has the id root_id and prefix ''."""
    out = {}

    def build(nid, prefix, part):
        if len(part) <= k:
            out[nid] = (prefix, [c for _, c in part])
            return
        groups = defaultdict(list)
        for h, c in part:
            groups[h[len(prefix)]].append((h, c))
        kids = []
        for d in sorted(groups):
            g = groups[d]
            if len(g) == 1:
                kids.append(g[0][1])
            else:
                sub = f'{root_id}/{prefix + d}'
                build(sub, prefix + d, g)
                kids.append(sub)
        out[nid] = (prefix, kids)

    build(root_id, '', items)
    return out


def intervals(events):
    """Valid-time intervals [(a, b or OPEN)] of a fact from its events (v, t, seq, kind),
    already sorted by valid time; kind 1 = add, 0 = remove."""
    out, start = [], None
    for v, _, _, kind in events:
        if kind:
            if start is None:
                start = v
        elif start is not None:
            if v > start:
                out.append((start, v))
            start = None
    if start is not None:
        out.append((start, OPEN))
    return tuple(out)


def holds(ivs, v):
    return any(a <= v and (b is None or v < b) for a, b in ivs)


class IntervalStore:
    """A live two-level bitemporal store (see the module text)."""

    def __init__(self, name, container_attr, item_attr=None, inner_alg='PO', k=16, hcap=64, extra_xi=()):
        self.k, self.item_attr = k, item_attr
        self.KC = K.dkey('hpx', container_attr)
        self.KI = K.dkey('hpx', item_attr) if item_attr else None
        tb = self.tb = K.TB(name)
        tb.ge(KV, 0)                                   # register the keys of the manifest
        tb.member(self.KC, ['^'])
        if self.KI:
            tb.member(self.KI, ['^'])
        for key in extra_xi:
            tb.member(key, ['^'])
        self.inner = inner_alg
        tb.policy('C', inner_alg, [])
        tb.nodes['C'].no_lift = True
        tb.policy('root', 'DUP', ['C'])
        tb.nodes['root'].no_lift = True
        self.tree = tb.tree('root')
        xi = [KV, self.KC] + ([self.KI] if self.KI else []) + list(extra_xi)
        free = (container_attr, 'vtime') + ((item_attr,) if item_attr else ()) + I.FREE
        self.eng = K.LiveEngine(self.tree, xi, k, 'ii', hcap=hcap, free=free)
        self.items, self.members = {}, defaultdict(set)
        self.shape_top, self.shape_items = {'C': ('', [])}, {}

    # ---- vertices
    def _iv(self, ivs):
        tb = self.tb
        return K.OR([K.AND([tb.ge(KV, a)] + ([] if b is None else [tb.lt(KV, b)])) for a, b in ivs])

    def rule_id(self, c, i):
        return f'c:{c}|i:{i}'

    def item_hash(self, i):
        return K.hx(i) if self.item_attr else str(i)

    def make_rule(self, nid, c, i, val):
        """val = (payload, intervals).  The default payload None is a Permit rule for item i."""
        tb = self.tb
        tb.rule(nid, P, tb.member(self.KI, ['=' + K.hx(i)]), self._iv(val[1]))

    lift_inside = False                              # lifted constraints inside a container

    def _reshape(self, root_id, old, items, key, own_target, touched, removed, top=False):
        """Bring the trie under root_id to its canonical shape; record what changed."""
        tb = self.tb
        new = trie_shape(root_id, items, self.k)
        for nid, (prefix, kids) in new.items():
            if old.get(nid) != (prefix, kids):
                if nid == root_id and own_target is not None:
                    target = own_target
                else:
                    target = tb.member(key, ['^' + prefix]) if (key is not None and prefix) else TRUE
                tb.policy(nid, self.inner, kids, target)
                tb.nodes[nid].no_lift = top or not self.lift_inside
                touched.add(nid)
        for nid in old:
            if nid not in new:
                del tb.nodes[nid]
                removed.append(nid)
        return new

    def apply(self, changes):
        """changes: {(c, i): (payload, intervals) | None}.  Returns the refresh statistics."""
        touched, removed, reshape, new_c = set(), [], set(), False
        n_changed = 0
        for (c, i), val in changes.items():
            if val is not None and not val[1]:
                val = None                              # no valid interval: the fact is absent
            old = self.items.get((c, i))
            if val == old:
                continue
            n_changed += 1
            nid = self.rule_id(c, i)
            if val is None:
                del self.items[(c, i)]
                self.members[c].discard(i)
                del self.tb.nodes[nid]
                removed.append(nid)
                reshape.add(c)
                continue
            if old is None:
                if c not in self.shape_items:
                    new_c = True
                self.members[c].add(i)
                reshape.add(c)
            self.items[(c, i)] = val
            self.make_rule(nid, c, i, val)
            touched.add(nid)
        tb = self.tb
        for c in reshape:
            items = sorted((self.item_hash(i), self.rule_id(c, i)) for i in self.members[c])
            self.shape_items[c] = self._reshape(f'c:{c}', self.shape_items.get(c, {}), items, self.KI,
                                                tb.member(self.KC, ['=' + K.hx(c)]), touched, removed)
        if new_c:
            items = sorted((K.hx(c), f'c:{c}') for c in self.shape_items)
            self.shape_top = self._reshape('C', self.shape_top, items, self.KC, None, touched, removed, top=True)
        st = self.eng.refresh(touched, removed)
        st['changed_facts'] = n_changed
        return st

    # ---- queries
    def ctx(self, c, v, i=None, extra=None):
        d = dict(extra or {})
        d[K.spec_of(self.KC)[1]] = [c]
        d['vtime'] = [int(v)]
        if self.item_attr and i is not None:
            d[self.item_attr] = [i]
        return K.Ctx(d)

    def prove(self, ctx, strategy='S1', manifest=None):
        return K.prove_and_check(self.eng, K.DReq(ctx), ctx, strategy, manifest)

    def root_hash(self):
        return self.eng.root_hdr['h']


class IamStore(IntervalStore):
    """Containers are AWS managed policies (as single-policy identities), items are their
    statements keyed by content hash; the payload of an item is the statement JSON."""
    lift_inside = True

    def __init__(self, name, k=16, hcap=64):
        super().__init__(name, 'principal', None, 'DO', k, hcap, extra_xi=(I.KA, I.KR))

    def make_rule(self, nid, c, i, val):
        st, ivs = val
        I.stmt_rule(self.tb, nid, json.loads(st))
        n = self.tb.nodes[nid]
        n.condition = K.AND([n.condition if n.condition is not None else TRUE, self._iv(ivs)])


def stmt_key(st):
    """(content hash, canonical JSON) of one IAM statement."""
    s = json.dumps(st, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
    return hashlib.sha256(s.encode('utf-8')).hexdigest()[:16], s


# ------------------------------------------------------------------ UCI history
def _ts(s):
    return int(datetime.fromisoformat(s).replace(tzinfo=timezone.utc).timestamp())


def load_uci(path=UCI_CSV):
    """Events (t, v, kind, target, login, line) sorted by recorded time, and the cleaning log.

    Cleaning rules (the same as the U0 probe p2): the header line is skipped; a line is dropped
    when it does not have exactly five comma-separated fields or when one of its two dates is
    not 'YYYY-MM-DD HH:MM:SS'; nothing else is altered (events with AUTHORIZATION_DATE before
    REQUEST_DATE are kept: a grant recorded before it takes effect)."""
    events, bad, kinds = [], 0, {'add_access': 1, 'remove_access': 0}
    with open(path, encoding='utf-8', errors='replace') as fh:
        lines = fh.read().splitlines()
    for n, line in enumerate(lines[1:], 2):
        p = line.split(',')
        if len(p) != 5 or p[0] not in kinds:
            bad += 1
            continue
        try:
            v, t = _ts(p[3]), _ts(p[4])
        except ValueError:
            bad += 1
            continue
        events.append((t, v, kinds[p[0]], p[1], p[2], n))
    events.sort(key=lambda e: (e[0], e[5]))
    return events, {'lines': len(lines), 'header': 1, 'dropped': bad, 'events': len(events)}


class PairLog:
    """Reference bitemporal semantics of the UCI history (plain lists, no index)."""

    def __init__(self, events):
        self.by_pair = defaultdict(list)                 # (target, login) -> [(v, t, line, kind)]
        for t, v, kind, target, login, line in events:
            self.by_pair[(target, login)].append((v, t, line, kind))
        for evs in self.by_pair.values():
            evs.sort()

    def state(self, pair, v, t):
        """Is the access granted at valid time v, as known at recorded time t?"""
        last = None
        for ev, et, _, kind in self.by_pair.get(pair, ()):
            if ev > v:
                break
            if et <= t:
                last = kind
        return bool(last)

    def tx_state(self, pair, t):
        """A store with the recorded-time axis only: events applied in the order they arrived."""
        last, best = None, None
        for _, et, line, kind in self.by_pair.get(pair, ()):
            if et <= t and (best is None or (et, line) > best):
                best, last = (et, line), kind
        return bool(last)


def replay_uci(events, delta, store, on_epoch=None, stop_after=None, before_epoch=None):
    """Feed the events to the store one epoch of `delta` seconds at a time (epochs by recorded
    time).  on_epoch(epoch end, row) is called after every publication.  Returns the rows."""
    rows, pending = [], defaultdict(list)
    i, n = 0, len(events)
    while i < n:
        ep = events[i][0] // delta
        j, touched = i, set()
        while j < n and events[j][0] // delta == ep:
            t, v, kind, target, login, line = events[j]
            bisect.insort(pending[(target, login)], (v, t, line, kind))
            touched.add((target, login))
            j += 1
        if before_epoch:
            before_epoch((ep + 1) * delta)              # the store still shows the previous epoch
        st = store.apply({pair: (None, intervals(pending[pair])) for pair in touched})
        row = {'epoch_end': (ep + 1) * delta, 'events': j - i, 'pairs': len(touched), 'changed': st['changed_facts'],
               'dirty': st['dirty'], 'rebuilt': st['rebuilt'], 'removed': st['removed'], 'pages': st['pages'],
               'seconds': st['seconds']}
        rows.append(row)
        if on_epoch:
            on_epoch((ep + 1) * delta, row)
        i = j
        if stop_after and len(rows) >= stop_after:
            break
    return rows


# ------------------------------------------------------------------ IAMTrail history (git)
def _git(repo, *args, stdin=None, lazy=False):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS='0')
    if not lazy:
        env['GIT_NO_LAZY_FETCH'] = '1'
    r = subprocess.run([GIT, '-C', str(repo)] + list(args), input=stdin, capture_output=True, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:3])}: {r.stderr.decode('utf-8', 'replace')[-400:]}")
    return r.stdout


def head_of(source):
    """HEAD commit of a clone in 01_external_data (a read-only git command)."""
    return _git(source, 'rev-parse', 'HEAD').decode().strip()


def git_history(repo, rev, path='policies'):
    """Commits of `rev` that touch `path`, oldest first: [(sha, commit time, [(status, file, blob)])].
    Reads commit and tree objects only (they are all in the blobless clone)."""
    raw = _git(repo, 'log', '--raw', '--no-abbrev', '--no-renames', '--reverse', '--format=C %H %ct', rev, '--', path)
    out, cur = [], None
    for line in raw.decode('utf-8', 'replace').splitlines():
        if line.startswith('C '):
            _, sha, ct = line.split()
            cur = (sha, int(ct), [])
            out.append(cur)
        elif line.startswith(':') and cur is not None:
            meta, name = line.split('\t', 1)
            f = meta.split()
            cur[2].append((f[4], name, f[3]))
    return [c for c in out if c[2]]


def borrow_repo(source, name):
    """A bare repository under 02_u2_data/work/git that borrows the objects of the read-only
    clone through objects/info/alternates; blobs fetched later land here, not in the clone."""
    repo = K.WORK / 'git' / (name + '.git')
    if not (repo / 'HEAD').exists():
        repo.parent.mkdir(parents=True, exist_ok=True)
        _git(repo.parent, 'init', '-q', '--bare', repo.name)
        url = _git(source, 'config', '--get', 'remote.origin.url').decode().strip()
        _git(repo, 'remote', 'add', 'origin', url)
        for key, val in (('core.repositoryformatversion', '1'), ('extensions.partialclone', 'origin'),
                         ('remote.origin.promisor', 'true'), ('remote.origin.partialclonefilter', 'blob:none')):
            _git(repo, 'config', key, val)
    (repo / 'objects' / 'info' / 'alternates').write_bytes(((source / '.git' / 'objects').as_posix() + '\n').encode('utf-8'))
    return repo


def fetch_blobs(repo, oids, batch=4000):
    """Make the blobs available in `repo`: one fetch per batch of missing objects."""
    oids = sorted(set(oids) - {'0' * 40})
    chk = _git(repo, 'cat-file', '--batch-check', stdin=('\n'.join(oids) + '\n').encode())
    missing = [ln.split()[0] for ln in chk.decode().splitlines() if ln.endswith('missing')]
    for i in range(0, len(missing), batch):
        _git(repo, '-c', 'fetch.negotiationAlgorithm=noop', 'fetch', 'origin', '--no-tags', '--no-write-fetch-head',
             '--recurse-submodules=no', '--filter=blob:none', '--stdin',
             stdin=('\n'.join(missing[i:i + batch]) + '\n').encode(), lazy=True)
    return {'wanted': len(oids), 'fetched': len(missing)}


def read_blobs(repo, oids):
    """{oid: bytes} through one `git cat-file --batch`."""
    oids = sorted(set(oids) - {'0' * 40})
    raw = _git(repo, 'cat-file', '--batch', stdin=('\n'.join(oids) + '\n').encode())
    out, pos = {}, 0
    for _ in oids:
        nl = raw.index(b'\n', pos)
        head = raw[pos:nl].split()
        if len(head) < 3:
            pos = nl + 1
            continue
        size = int(head[2])
        out[head[0].decode()] = raw[nl + 1:nl + 1 + size]
        pos = nl + 1 + size + 1
    return out


def parse_version(data):
    """(document, version id, CreateDate as epoch seconds) of one policy blob, or None."""
    try:
        doc = json.loads(data.decode('utf-8'))
        pv = doc['PolicyVersion']
        if isinstance(pv.get('Document'), str):
            pv['Document'] = json.loads(pv['Document'])
        created = pv.get('CreateDate')
        v = int(datetime.fromisoformat(created.replace('Z', '+00:00')).timestamp()) if created else None
        return doc, pv.get('VersionId'), v
    except (ValueError, KeyError, AttributeError, TypeError):
        return None


class VersionLog:
    """Reference bitemporal semantics of the policy history: per policy the recorded versions
    [(t recorded, v valid from, blob)]; a record with blob None says the policy is deprecated
    from valid time v on."""

    def __init__(self):
        self.by_policy = defaultdict(list)

    def add(self, name, t, v, blob):
        self.by_policy[name].append((t, v, blob))

    def version_at(self, name, v, t):
        """Blob of the version valid at v among those recorded by t (None: no policy)."""
        best, dead = None, None
        for et, ev, blob in self.by_policy.get(name, ()):
            if et > t:
                break
            if blob is None:
                dead = ev
                continue
            dead = None
            if ev <= v and (best is None or ev >= best[0]):
                best = (ev, blob)
        if dead is not None and v >= dead:
            return None
        return best[1] if best else None

    def statement_intervals(self, name, t, statements_of):
        """{statement hash: (canonical JSON, intervals)} of a policy as known at t."""
        vers, dead = {}, None
        for et, ev, blob in self.by_policy.get(name, ()):
            if et > t:
                break
            if blob is None:
                dead = ev
            else:
                dead = None
                vers[ev] = blob                         # a later record of the same valid time wins
        out = {}
        order = sorted(vers)
        for n, ev in enumerate(order):
            end = order[n + 1] if n + 1 < len(order) else dead
            if end is not None and end <= ev:
                continue
            for h, s in statements_of(vers[ev]):
                cur = out.setdefault(h, [s, []])[1]
                if cur and cur[-1][1] == ev:
                    cur[-1] = (cur[-1][0], end)         # adjacent versions: one interval
                else:
                    cur.append((ev, end))
        return {h: (s, tuple(iv)) for h, (s, iv) in out.items()}
