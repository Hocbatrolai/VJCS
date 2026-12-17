import sys; sys.dont_write_bytecode = True
r"""U3.0 helpers: driving the real Cedar engine (cedar-policy-cli) from Python.

Everything the binary reads is a copy under 03_u3_systems/work/cedar/<set>/; the binary runs
with that folder as its working directory and relative ASCII file names.  Nothing is run
inside 01_external_data (files there are only read).

Invocation modes of `cedar authorize` (all with -v, error format `plain`)
  schema         --schema S (request validation on, the default): what upstream test_utils.sh does
  schema_noval   --schema S --request-validation false
  noschema_asis  no schema, entities and request exactly as shipped
  plain          no schema; types made explicit in JSON ({"__entity"}, {"__extn"}) and the action
                 hierarchy of the schema added as entities -- the engine on the same data model
                 as the U2 interpreter, with no schema-based parsing or validation in the way

A fifth invocation, `schema_request_check` (--schema S with an EMPTY entities file), is used only to
ask whether the engine accepts the request itself under the schema; its decisions are not used.

Exit codes of the binary: 0 = ALLOW, 2 = DENY, 1 = failure (nothing was decided).
"""
import json
import re
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import u3_common as U

K = U.K
import u2_cedar as X  # noqa: E402  (U2, read-only)
import u2_cedar_oracle as CO  # noqa: E402

CEDAR = Path(r'C:\Users\BA SANG\.cargo\bin\cedar.exe')
WORK = U.WORK / 'cedar'
THREADS = 12
MODES = {
    'schema': 'authorize -v --schema S (request validation on by default; the upstream test_utils.sh invocation)',
    'schema_noval': 'authorize -v --schema S --request-validation false',
    'noschema_asis': 'authorize -v, no schema, entities and requests as shipped',
    'plain': 'authorize -v, no schema, explicit __entity/__extn JSON, schema action hierarchy added as entities',
}
# sets that upstream run.sh authorizes WITHOUT passing the schema
UPSTREAM_NO_SCHEMA = ('document_cloud', 'github_example')
DEC = {0: 'Allow', 2: 'Deny'}


def cedar(args, cwd):
    """(exit code, stdout + stderr as text) of one run of the binary."""
    p = subprocess.run([str(CEDAR), '-f', 'plain'] + list(args), cwd=str(cwd), capture_output=True, timeout=300)
    return p.returncode, p.stdout.decode('utf-8', 'replace') + p.stderr.decode('utf-8', 'replace')


def cedar_streams(args, cwd):
    """(exit code, stdout, stderr) kept apart."""
    p = subprocess.run([str(CEDAR), '-f', 'plain'] + list(args), cwd=str(cwd), capture_output=True, timeout=300)
    return p.returncode, p.stdout.decode('utf-8', 'replace'), p.stderr.decode('utf-8', 'replace')


def version():
    return {'cli': cedar(['--version'], WORK)[1].strip(), 'language': cedar(['language-version'], WORK)[1].strip()}


def pmap(fn, items, threads=THREADS):
    with ThreadPoolExecutor(threads) as ex:
        return list(ex.map(fn, items))


# ------------------------------------------------------------------ output of `authorize -v`
_ERR = re.compile(r'error while evaluating policy `([^`]*)`: ([^\n]*)')
_TICK = re.compile(r'`[^`]*`')


def refusal_class(text):
    """Why the binary decided nothing (exit 1): a coarse class and the normalised cause."""
    blocks = []                                  # the binary may print several diagnostics: (head, [causes])
    for ln in text.splitlines():
        if ln.startswith(('failed to ', 'Error: ')) or (ln.strip() and not blocks and not ln[0].isspace()):
            blocks.append([ln.strip(), []])
        elif 'Caused by:' in ln and blocks:
            blocks[-1][1].append(ln.split('Caused by:', 1)[1].strip())
    if not blocks:
        blocks = [['?', []]]
    blk = next((b for b in blocks if 'failed to parse entities' in b[0]), blocks[0])
    head, last = blk[0], (blk[1][-1] if blk[1] else blk[0])
    norm = head + ' / ' + _TICK.sub('`_`', last)
    if 'failed to parse entities' in head:
        cls = 'entities_do_not_conform_to_schema' if 'schema' in text else 'entities_unparseable'
    elif 'failed to parse polic' in head:
        cls = 'policy_set_unparseable'
    elif 'schema' in head:
        cls = 'schema_unparseable'
    elif 'is not defined in the supplied schema' in last or 'not declared in the schema' in last:
        cls = 'action_not_in_schema'
    elif 'expected the record to have an attribute' in last:
        cls = 'context_lacks_required_attribute'
    elif 'principal type' in last and 'is not valid for' in last:
        cls = 'principal_type_not_valid_for_action'
    elif 'resource type' in last and 'is not valid for' in last:
        cls = 'resource_type_not_valid_for_action'
    elif 'should not exist according to the schema' in last or 'unexpected' in last:
        cls = 'context_has_undeclared_attribute'
    elif 'type mismatch' in last or 'expected type' in last:
        cls = 'context_type_mismatch'
    elif 'extension function' in last or 'error parsing' in last:
        cls = 'bad_extension_literal_in_request'
    else:
        cls = 'other'
    return cls, norm


def parse_authorize(code, text):
    """{'exit', 'decision': Allow | Deny | None, 'errors': [policy ids], 'due': [policy ids], 'refusal'}."""
    r = {'exit': code, 'decision': DEC.get(code), 'errors': sorted({m.group(1) for m in _ERR.finditer(text)}),
         'error_text': {m.group(1): m.group(2) for m in _ERR.finditer(text)}, 'due': [], 'refusal': None}
    if code in DEC:
        word = 'ALLOW' if code == 0 else 'DENY'
        assert word in text.split(), (code, text)
        key = 'this decision was due to the following policies:'
        if key in text:
            for ln in text.split(key, 1)[1].splitlines()[1:]:
                if not ln.strip():
                    break
                r['due'].append(ln.strip())
            r['due'].sort()
    else:
        r['refusal'] = refusal_class(text)
    return r


def parse_evaluate(code, text):
    """Leaf class of `cedar evaluate`: 'T' | 'F' | 'E' and why ('true', 'false', 'nonbool', 'error')."""
    if code == 0:
        v = text.strip()
        return ('T', 'true') if v == 'true' else ('F', 'false') if v == 'false' else ('E', 'nonbool')
    return 'E', 'error'


# ------------------------------------------------------------------ JSON with explicit types
def plain_json(j, ext_attrs, name=None):
    """The JSON side of u2_cedar_oracle.to_value: what U2 reads as an entity reference or an
    extension value because of the schema is written with an explicit escape."""
    if isinstance(j, str):
        return {'__extn': {'fn': ext_attrs[name], 'arg': j}} if name in ext_attrs else j
    if isinstance(j, list):
        return [plain_json(x, ext_attrs, name) for x in j]
    if isinstance(j, dict):
        if '__entity' in j or '__extn' in j:
            return j
        if set(j) == {'fn', 'arg'}:
            return {'__extn': j}
        if set(j) == {'type', 'id'} and isinstance(j['id'], str):
            return {'__entity': j}
        return {k: plain_json(v, ext_attrs, k) for k, v in j.items()}
    return j


def uid_json(u):
    return {'type': u.type, 'id': u.id}


def plain_entities(raw, schema_text, ext_attrs):
    """Entities file for mode `plain`: explicit types, plus the action entities of the schema."""
    out, seen = [], {}
    for j in raw:
        u = CO.entity_ref(j['uid'])
        e = {'uid': uid_json(u), 'attrs': {k: plain_json(v, ext_attrs, k) for k, v in j.get('attrs', {}).items()},
             'parents': [uid_json(CO.entity_ref(p)) for p in j.get('parents', [])]}
        if j.get('tags'):
            e['tags'] = {k: plain_json(v, ext_attrs, k) for k, v in j['tags'].items()}
        seen[u] = e
        out.append(e)
    acts = CO.schema_actions(schema_text) if schema_text else {}
    for child, pars in sorted(acts.items()):
        for u in [child] + sorted(pars):
            if u not in seen:
                seen[u] = {'uid': uid_json(u), 'attrs': {}, 'parents': []}
                out.append(seen[u])
        have = {(p['type'], p['id']) for p in seen[child]['parents']}
        seen[child]['parents'] += [uid_json(p) for p in sorted(pars) if (p.type, p.id) not in have]
    return out


# ------------------------------------------------------------------ one official set on disk
class Bench:
    """An official cedar-examples set copied to work/cedar/<name>/ with its 1,5xx requests."""

    def __init__(self, name, n_grid):
        folder, pol, ent, schema, links = X.CASES[name]
        self.name, self.case = name, X.Case(name)
        case = self.case
        self.dir = WORK / name
        if self.dir.exists():
            shutil.rmtree(self.dir)
        (self.dir / 'req').mkdir(parents=True)
        (self.dir / 'reqp').mkdir()
        src = X.ROOT / folder
        # copies with LF line endings: the bytes of the git blobs (this checkout has CRLF)
        (self.dir / 'policies.cedar').write_bytes(_lf(src / pol))
        (self.dir / 'schema.cedarschema').write_bytes(_lf(src / schema))
        self.links = bool(links)
        if links:
            (self.dir / 'linked.json').write_bytes(_lf(src / links))
        raw_entities = K.load(src / ent)
        (self.dir / 'entities.json').write_bytes(_lf(src / ent))
        ext = case.store.ext_attrs
        _w(self.dir / 'entities_plain.json', plain_entities(raw_entities, case.schema_text, ext))
        _w(self.dir / 'entities_empty.json', [])
        # raw JSON contexts, keyed as u2_cedar.Case.grid keys them
        ctx_raw = {CO.ckey({}): {}}
        self.shipped = []                       # (file, expected, raw request JSON)
        for exp in ('ALLOW', 'DENY'):
            for f in sorted((case.dir / exp).glob('*.json')):
                j = K.load(f)
                self.shipped.append((f.name, 'Allow' if exp == 'ALLOW' else 'Deny', j))
                ctx_raw.setdefault(CO.ckey(CO.to_value(j.get('context', {}), ext)), j.get('context', {}))
        assert [f for f, _, _ in self.shipped] == [f for f, _, _ in case.samples]
        self.reqs = [r for _, _, r in case.samples] + case.grid(n_grid)       # the list of U2 part_cedar
        self.raw = []
        for i, r in enumerate(self.reqs):
            j = {'principal': CO.ent_str(r.principal), 'action': CO.ent_str(r.action), 'resource': CO.ent_str(r.resource),
                 'context': ctx_raw[CO.ckey(r.context)]}
            self.raw.append(j)
            _w(self.dir / 'req' / f'{i}.json', j)
            _w(self.dir / 'reqp' / f'{i}.json', dict(j, context=plain_json(j['context'], ext)))

    def args(self, mode, i):
        a = ['authorize', '--policies', 'policies.cedar'] + (['-k', 'linked.json'] if self.links else [])
        if mode in ('schema', 'schema_noval', 'schema_request_check'):
            a += ['--schema', 'schema.cedarschema', '--schema-format', 'cedar', '--entities',
                  'entities_empty.json' if mode == 'schema_request_check' else 'entities.json', '--request-json', f'req/{i}.json']
            if mode == 'schema_noval':
                a += ['--request-validation', 'false']
        elif mode == 'noschema_asis':
            a += ['--entities', 'entities.json', '--request-json', f'req/{i}.json']
        else:
            a += ['--entities', 'entities_plain.json', '--request-json', f'reqp/{i}.json']
        return a + ['-v']

    def authorize(self, mode, i):
        return parse_authorize(*cedar(self.args(mode, i), self.dir))

    def evaluate(self, i, text):
        return parse_evaluate(*cedar(['evaluate', '--request-json', f'reqp/{i}.json', '--entities', 'entities_plain.json',
                                      '--', text], self.dir))


def _lf(path):
    return path.read_bytes().replace(b'\r\n', b'\n')


def _w(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=1), encoding='utf-8', newline='\n')
