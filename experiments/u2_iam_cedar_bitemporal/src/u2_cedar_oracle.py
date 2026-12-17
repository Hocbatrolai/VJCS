import sys; sys.dont_write_bytecode = True
r"""Reference interpreter of the Cedar policy language (stand-alone: stdlib only).

Covers what the policy sets of cedar-policy/cedar-examples use: permit / forbid, scopes with
==, in, is, action lists and template slots (linked textually), when / unless, && || ! with
short circuit, if-then-else, == != < <= > >=, + - *, in, has, like, is, attribute access,
sets, records, contains / containsAll / containsAny / isEmpty, tags, and the datetime,
duration, decimal and ip extensions as far as the examples need them.

Semantics (Cedar language reference, "Authorization"):
    a policy is satisfied when its scope matches, every `when` is true and every `unless`
    is false; a policy whose evaluation raises an error is skipped (permit and forbid alike);
    Deny when some forbid policy is satisfied, Allow when none is and some permit policy is,
    Deny otherwise.

No Cedar binary is installed on this machine, so the interpreter is validated against the
expected decisions that the Cedar team ships with the examples (the ALLOW/ and DENY/ request
folders, checked upstream by `cedar authorize`).
"""
import ipaddress
import json
import re
from collections import namedtuple
from datetime import datetime, timezone

Ent = namedtuple('Ent', 'type id')
Ext = namedtuple('Ext', 'kind value')
Policy = namedtuple('Policy', 'pid effect principal action resource conds text')


class CedarError(Exception):
    pass


def ent_str(e):
    return f'{e.type}::{json.dumps(e.id, ensure_ascii=False)}'


# ------------------------------------------------------------------ tokens
_TOK = re.compile(r'''\s+|//[^\n]*|(?P<str>"(?:\\.|[^"\\])*")|(?P<int>\d+)|(?P<id>\??[A-Za-z_][A-Za-z_0-9]*)'''
                  r'''|(?P<op>==|!=|<=|>=|&&|\|\||::|[-+*<>!.,;(){}\[\]@:=?])''')


def tokenize(text):
    out, pos = [], 0
    while pos < len(text):
        m = _TOK.match(text, pos)
        if not m:
            raise CedarError(f'cannot tokenize at {text[pos:pos + 20]!r}')
        pos = m.end()
        k = m.lastgroup
        if k:
            out.append((k, m.group(k)))
    out.append(('eof', ''))
    return out


def unquote(s):
    return json.loads(re.sub(r'\\([*0])', lambda m: '\\\\' + m.group(1), s), strict=False)


# ------------------------------------------------------------------ parser
class Parser:
    def __init__(self, text):
        self.t, self.i = tokenize(text), 0

    def peek(self, k=0):
        return self.t[self.i + k]

    def take(self, val=None, kind=None):
        tok = self.t[self.i]
        if (val is not None and tok[1] != val) or (kind is not None and tok[0] != kind):
            raise CedarError(f'expected {val or kind}, found {tok[1]!r}')
        self.i += 1
        return tok[1]

    def at(self, val):
        return self.t[self.i][1] == val and self.t[self.i][0] != 'str'

    # ---- policies
    def policies(self):
        out = []
        while self.peek()[0] != 'eof':
            out.append(self.policy(len(out)))
        return out

    def policy(self, n):
        start, pid = self.i, f'policy{n}'
        while self.at('@'):
            self.take('@')
            name = self.take(kind='id')
            if self.at('('):
                self.take('(')
                val = unquote(self.take(kind='str'))
                self.take(')')
                if name == 'id':
                    pid = val
        effect = self.take(kind='id')
        if effect not in ('permit', 'forbid'):
            raise CedarError('expected permit or forbid')
        self.take('(')
        scope = {}
        for var in ('principal', 'action', 'resource'):
            self.take(var)
            scope[var] = self.scope(var)
            if var != 'resource':
                self.take(',')
        if self.at(','):
            self.take(',')
        self.take(')')
        conds = []
        while self.peek()[1] in ('when', 'unless'):
            kind = self.take()
            self.take('{')
            conds.append((kind, self.expr()))
            self.take('}')
        self.take(';')
        text = ' '.join(t[1] for t in self.t[start:self.i])
        return Policy(pid, effect, scope['principal'], scope['action'], scope['resource'], tuple(conds), text)

    def scope(self, var):
        """('any',) | ('eq', Ent) | ('in', (Ent, ...)) | ('is', type, Ent or None)."""
        if self.at('=='):
            self.take()
            return ('eq', self.entity())
        if self.at('in'):
            self.take()
            if self.at('['):
                self.take()
                items = []
                while not self.at(']'):
                    items.append(self.entity())
                    if self.at(','):
                        self.take()
                self.take(']')
                return ('in', tuple(items))
            return ('in', (self.entity(),))
        if self.at('is'):
            self.take()
            typ = self.path()
            if self.at('in'):
                self.take()
                return ('is', typ, self.entity())
            return ('is', typ, None)
        return ('any',)

    def path(self):
        parts = [self.take(kind='id')]
        while self.at('::') and self.peek(1)[0] == 'id':
            self.take()
            parts.append(self.take(kind='id'))
        return '::'.join(parts)

    def entity(self):
        if self.peek()[1].startswith('?'):            # template slot, filled by a link
            return Ent('?slot', self.take())
        typ = self.path()
        self.take('::')
        return Ent(typ, unquote(self.take(kind='str')))

    # ---- expressions
    def expr(self):
        if self.at('if'):
            self.take()
            c = self.expr()
            self.take('then')
            a = self.expr()
            self.take('else')
            return ('if', c, a, self.expr())
        return self.or_()

    def or_(self):
        a = self.and_()
        while self.at('||'):
            self.take()
            a = ('or', a, self.and_())
        return a

    def and_(self):
        a = self.rel()
        while self.at('&&'):
            self.take()
            a = ('and', a, self.rel())
        return a

    def rel(self):
        a = self.add()
        tok = self.peek()
        if tok[0] == 'op' and tok[1] in ('<', '<=', '>', '>=', '==', '!='):
            self.take()
            return ('bin', tok[1], a, self.add())
        if tok == ('id', 'in'):
            self.take()
            return ('bin', 'in', a, self.add())
        if tok == ('id', 'has'):
            self.take()
            path = [unquote(self.take()) if self.peek()[0] == 'str' else self.take(kind='id')]
            while self.at('.'):                       # `has a.b.c`
                self.take()
                path.append(self.take(kind='id'))
            node = ('has', a, path[0])
            cur = a
            for prev, nxt in zip(path, path[1:]):
                cur = ('attr', cur, prev)
                node = ('and', node, ('has', cur, nxt))
            return node
        if tok == ('id', 'like'):
            self.take()
            return ('like', a, self.take(kind='str'))
        if tok == ('id', 'is'):
            self.take()
            typ = self.path()
            if self.at('in'):
                self.take()
                return ('is', a, typ, self.add())
            return ('is', a, typ, None)
        return a

    def add(self):
        a = self.mult()
        while self.peek()[0] == 'op' and self.peek()[1] in ('+', '-'):
            op = self.take()
            a = ('bin', op, a, self.mult())
        return a

    def mult(self):
        a = self.unary()
        while self.at('*'):
            self.take()
            a = ('bin', '*', a, self.unary())
        return a

    def unary(self):
        if self.at('!'):
            self.take()
            return ('not', self.unary())
        if self.at('-'):
            self.take()
            return ('neg', self.unary())
        return self.member()

    def member(self):
        a = self.primary()
        while True:
            if self.at('.'):
                self.take()
                name = self.take(kind='id')
                if self.at('('):
                    a = ('call', a, name, tuple(self.args()))
                else:
                    a = ('attr', a, name)
            elif self.at('['):
                self.take()
                a = ('attr', a, unquote(self.take(kind='str')))
                self.take(']')
            else:
                return a

    def args(self):
        self.take('(')
        out = []
        while not self.at(')'):
            out.append(self.expr())
            if self.at(','):
                self.take()
        self.take(')')
        return out

    def primary(self):
        kind, val = self.peek()
        if kind == 'str':
            self.take()
            return ('lit', unquote(val))
        if kind == 'int':
            self.take()
            return ('lit', int(val))
        if val == '(':
            self.take()
            e = self.expr()
            self.take(')')
            return e
        if val == '[':
            self.take()
            items = []
            while not self.at(']'):
                items.append(self.expr())
                if self.at(','):
                    self.take()
            self.take(']')
            return ('set', tuple(items))
        if val == '{':
            self.take()
            items = []
            while not self.at('}'):
                key = unquote(self.take()) if self.peek()[0] == 'str' else self.take(kind='id')
                self.take(':')
                items.append((key, self.expr()))
                if self.at(','):
                    self.take()
            self.take('}')
            return ('rec', tuple(items))
        if kind == 'id':
            if val in ('true', 'false'):
                self.take()
                return ('lit', val == 'true')
            if val in ('principal', 'action', 'resource', 'context') and self.peek(1)[1] != '::':
                self.take()
                return ('var', val)
            name = self.path()
            if self.at('::'):
                self.take()
                return ('lit', Ent(name, unquote(self.take(kind='str'))))
            if self.at('('):
                return ('ext', name, tuple(self.args()))
            raise CedarError(f'unexpected identifier {name}')
        raise CedarError(f'unexpected token {val!r}')


def parse_policies(text, links=()):
    """Static policies of the text; a template (?principal / ?resource) yields one policy per link."""
    out = []
    for p in Parser(text).policies():
        if '?principal' not in p.text and '?resource' not in p.text:
            out.append(p)
            continue
        for ln in links:
            if ln['template_id'] != p.pid:
                continue
            src = p.text
            for slot, val in ln['args'].items():
                src = src.replace(slot, val)
            q = Parser(src).policy(0)
            out.append(q._replace(pid=ln['link_id']))
    return out


def parse_expr(text):
    p = Parser(text)
    e = p.expr()
    if p.peek()[0] != 'eof':
        raise CedarError('trailing input in expression')
    return e


def parse_entity(text):
    e = parse_expr(text)
    if e[0] != 'lit' or not isinstance(e[1], Ent):
        raise CedarError('not an entity reference: ' + text)
    return e[1]


def unparse(e):
    """Fully parenthesised Cedar text of an expression (parse_expr reads it back)."""
    k = e[0]
    if k == 'lit':
        v = e[1]
        return ent_str(v) if isinstance(v, Ent) else ('true' if v else 'false') if isinstance(v, bool) \
            else json.dumps(v, ensure_ascii=False)
    if k == 'var':
        return e[1]
    if k in ('and', 'or'):
        return f"({unparse(e[1])} {'&&' if k == 'and' else '||'} {unparse(e[2])})"
    if k == 'not':
        return f'(!{unparse(e[1])})'
    if k == 'neg':
        return f'(-{unparse(e[1])})'
    if k == 'if':
        return f'(if {unparse(e[1])} then {unparse(e[2])} else {unparse(e[3])})'
    if k == 'bin':
        return f'({unparse(e[2])} {e[1]} {unparse(e[3])})'
    if k == 'has':
        return f'({unparse(e[1])} has {json.dumps(e[2])})'
    if k == 'like':
        return f'({unparse(e[1])} like {e[2]})'
    if k == 'is':
        return f'({unparse(e[1])} is {e[2]}' + (f' in {unparse(e[3])})' if e[3] is not None else ')')
    if k == 'attr':
        return f'{unparse(e[1])}[{json.dumps(e[2])}]'
    if k == 'call':
        return f"{unparse(e[1])}.{e[2]}({', '.join(unparse(a) for a in e[3])})"
    if k == 'ext':
        return f"{e[1]}({', '.join(unparse(a) for a in e[2])})"
    if k == 'set':
        return '[' + ', '.join(unparse(a) for a in e[1]) + ']'
    if k == 'rec':
        return '{' + ', '.join(f'{json.dumps(n)}: {unparse(a)}' for n, a in e[1]) + '}'
    raise CedarError(k)


# ------------------------------------------------------------------ values
_DT = re.compile(r'(\d{4})-(\d{2})-(\d{2})(?:T(\d{2}):(\d{2}):(\d{2})(?:\.(\d{3}))?(Z|[+-]\d{4}))?$')
_DUR = re.compile(r'(-?)(?:(\d+)d)?(?:(\d+)h)?(?:(\d+)m(?!s))?(?:(\d+)s)?(?:(\d+)ms)?$')


def ext_value(fn, arg):
    if fn == 'datetime':
        m = _DT.match(arg)
        if not m:
            raise CedarError('bad datetime ' + arg)
        y, mo, d, h, mi, s, ms, tz = m.groups()
        base = datetime(int(y), int(mo), int(d), int(h or 0), int(mi or 0), int(s or 0), tzinfo=timezone.utc)
        t = int(base.timestamp()) * 1000 + int(ms or 0)
        if tz and tz != 'Z':
            off = (int(tz[1:3]) * 60 + int(tz[3:5])) * 60000
            t -= off if tz[0] == '+' else -off
        return Ext('datetime', t)
    if fn == 'duration':
        m = _DUR.match(arg)
        if not m or not arg.strip('-'):
            raise CedarError('bad duration ' + arg)
        sign, d, h, mi, s, ms = m.groups()
        t = ((int(d or 0) * 24 + int(h or 0)) * 60 + int(mi or 0)) * 60000 + int(s or 0) * 1000 + int(ms or 0)
        return Ext('duration', -t if sign else t)
    if fn == 'decimal':
        if not re.fullmatch(r'-?\d+\.\d{1,4}', arg):
            raise CedarError('bad decimal ' + arg)
        whole, frac = arg.split('.')
        v = abs(int(whole)) * 10000 + int(frac.ljust(4, '0'))
        return Ext('decimal', -v if arg.startswith('-') else v)
    if fn in ('ip', 'ipaddr'):
        try:
            return Ext('ip', ipaddress.ip_network(arg, strict=False))
        except ValueError:
            raise CedarError('bad ip ' + arg)
    raise CedarError('unknown extension function ' + fn)


def to_value(j, ext_attrs=None, name=None):
    """JSON (entities file, request context) -> Cedar value.  ext_attrs: attribute names the
    schema types as an extension type, so that a bare string is read as that type."""
    ext_attrs = ext_attrs or {}
    if isinstance(j, str):
        return ext_value(ext_attrs[name], j) if name in ext_attrs else j
    if isinstance(j, (bool, int)):
        return j
    if isinstance(j, list):
        return [to_value(x, ext_attrs, name) for x in j]
    if isinstance(j, dict):
        if '__entity' in j:
            return Ent(j['__entity']['type'], j['__entity']['id'])
        if '__extn' in j:
            return ext_value(j['__extn']['fn'], j['__extn']['arg'])
        if set(j) == {'fn', 'arg'}:
            return ext_value(j['fn'], j['arg'])
        if set(j) == {'type', 'id'} and isinstance(j['id'], str):
            return Ent(j['type'], j['id'])
        return {k: to_value(v, ext_attrs, k) for k, v in j.items()}
    raise CedarError('unsupported JSON value')


def ckey(v):
    """Canonical hashable form (structural equality; sets ignore order and repetition)."""
    if isinstance(v, bool):
        return ('b', v)
    if isinstance(v, int):
        return ('i', v)
    if isinstance(v, str):
        return ('s', v)
    if isinstance(v, Ent):
        return ('e', v.type, v.id)
    if isinstance(v, Ext):
        return ('x', v.kind, str(v.value))
    if isinstance(v, list):
        return ('S', tuple(sorted({ckey(x) for x in v}, key=repr)))
    if isinstance(v, dict):
        return ('R', tuple(sorted((k, ckey(x)) for k, x in v.items())))
    raise CedarError('unknown value')


def entity_ref(j):
    """An entity reference of an entities file: 'T::"id"', {"type", "id"} or {"__entity": {...}}."""
    if isinstance(j, str):
        return parse_entity(j)
    j = j.get('__entity', j)
    return Ent(j['type'], j['id'])


class Store:
    """Entities: attributes, parents (transitive closure on demand), tags; action hierarchy."""

    def __init__(self, entities_json=(), schema_text='', ext_attrs=None):
        self.ext_attrs = dict(ext_attrs or {})
        if schema_text:
            self.ext_attrs.update(schema_ext_attrs(schema_text))
        self.attrs, self.parents, self.tags, self._anc = {}, {}, {}, {}
        for j in entities_json:
            u = entity_ref(j['uid'])
            self.attrs[u] = {k: to_value(v, self.ext_attrs, k) for k, v in j.get('attrs', {}).items()}
            self.parents[u] = {entity_ref(p) for p in j.get('parents', [])}
            self.tags[u] = {k: to_value(v, self.ext_attrs, k) for k, v in j.get('tags', {}).items()}
        for child, pars in schema_actions(schema_text).items():
            self.attrs.setdefault(child, {})
            self.parents.setdefault(child, set()).update(pars)
            for p in pars:
                self.attrs.setdefault(p, {})

    def ancestors(self, u):
        r = self._anc.get(u)
        if r is None:
            r, todo = set(), list(self.parents.get(u, ()))
            while todo:
                p = todo.pop()
                if p not in r:
                    r.add(p)
                    todo.extend(self.parents.get(p, ()))
            self._anc[u] = r
        return r

    def is_in(self, a, b):
        return a == b or b in self.ancestors(a)


def schema_ext_attrs(text):
    return {m.group(1).strip('"'): {'ipaddr': 'ip'}.get(m.group(2), m.group(2))
            for m in re.finditer(r'("[^"]+"|\w+)\??\s*:\s*(datetime|duration|ipaddr|decimal)\b', text)}


def schema_actions(text):
    """{action entity: set of parent action entities} from a .cedarschema text."""
    out = {}
    if not text.strip() or text.lstrip().startswith('{'):
        return out
    toks = tokenize(text)
    ns, depth, ns_depth, i = '', 0, None, 0

    def name_at(i):
        k, v = toks[i]
        return (unquote(v) if k == 'str' else v), i + 1

    while toks[i][0] != 'eof':
        k, v = toks[i]
        if k == 'op' and v == '{':
            depth += 1
        elif k == 'op' and v == '}':
            depth -= 1
            if ns_depth is not None and depth < ns_depth:
                ns, ns_depth = '', None
        elif (k, v) == ('id', 'namespace') and toks[i + 1][0] == 'id':
            j, parts = i + 1, []
            while toks[j][0] == 'id' or toks[j][1] == '::':
                if toks[j][0] == 'id':
                    parts.append(toks[j][1])
                j += 1
            ns, ns_depth = '::'.join(parts), depth + 1
            i = j
            continue
        elif (k, v) == ('id', 'action') and (i == 0 or toks[i - 1][1] in (';', '{', '}')) \
                and toks[i + 1][0] in ('id', 'str'):
            typ = (ns + '::' if ns else '') + 'Action'
            names, j = [], i + 1
            while True:
                nm, j = name_at(j)
                names.append(nm)
                if toks[j][1] != ',':
                    break
                j += 1
            parents = []
            if toks[j] == ('id', 'in'):
                j += 1
                if toks[j][1] == '[':
                    j += 1
                    while toks[j][1] != ']':
                        if toks[j][1] == ',':
                            j += 1
                            continue
                        nm, j = name_at(j)
                        parents.append(nm)
                    j += 1
                else:
                    nm, j = name_at(j)
                    parents.append(nm)
            for nm in names:
                out.setdefault(Ent(typ, nm), set()).update(Ent(typ, p) for p in parents)
            i = j
            continue
        i += 1
    return out


# ------------------------------------------------------------------ evaluation
class Request:
    def __init__(self, principal, action, resource, context=None):
        self.principal, self.action, self.resource = principal, action, resource
        self.context = context or {}

    @staticmethod
    def from_json(j, ext_attrs=None):
        return Request(parse_entity(j['principal']), parse_entity(j['action']), parse_entity(j['resource']),
                       to_value(j.get('context', {}), ext_attrs))


def _bool(v):
    if not isinstance(v, bool):
        raise CedarError('type error: boolean expected')
    return v


def _like(pattern_token, s):
    if not isinstance(s, str):
        raise CedarError('type error: like on a non-string')
    body, rx, i = pattern_token[1:-1], '', 0
    while i < len(body):
        ch = body[i]
        if ch == '\\' and i + 1 < len(body):
            nxt = body[i + 1]
            rx += re.escape('*' if nxt == '*' else json.loads('"\\' + nxt + '"'))
            i += 2
            continue
        rx += '.*' if ch == '*' else re.escape(ch)
        i += 1
    return re.fullmatch(rx, s, re.S) is not None


def evaluate(e, req, store):
    k = e[0]
    if k == 'lit':
        return e[1]
    if k == 'var':
        return getattr(req, e[1])
    if k == 'and':
        return _bool(evaluate(e[1], req, store)) and _bool(evaluate(e[2], req, store))
    if k == 'or':
        return _bool(evaluate(e[1], req, store)) or _bool(evaluate(e[2], req, store))
    if k == 'not':
        return not _bool(evaluate(e[1], req, store))
    if k == 'if':
        return evaluate(e[2] if _bool(evaluate(e[1], req, store)) else e[3], req, store)
    if k == 'neg':
        v = evaluate(e[1], req, store)
        if isinstance(v, bool) or not isinstance(v, int):
            raise CedarError('type error: long expected')
        return -v
    if k == 'bin':
        op = e[1]
        a, b = evaluate(e[2], req, store), evaluate(e[3], req, store)
        if op == '==':
            return ckey(a) == ckey(b)
        if op == '!=':
            return ckey(a) != ckey(b)
        if op == 'in':
            if not isinstance(a, Ent):
                raise CedarError('type error: entity expected on the left of in')
            if isinstance(b, Ent):
                return store.is_in(a, b)
            if isinstance(b, list) and all(isinstance(x, Ent) for x in b):
                return any(store.is_in(a, x) for x in b)
            raise CedarError('type error: entity or set of entities expected on the right of in')
        if isinstance(a, Ext) and isinstance(b, Ext) and a.kind == b.kind and a.kind in ('datetime', 'duration') \
                and op in ('<', '<=', '>', '>='):
            a, b = a.value, b.value
        elif isinstance(a, bool) or isinstance(b, bool) or not isinstance(a, int) or not isinstance(b, int):
            raise CedarError('type error: long expected')
        return {'<': a < b, '<=': a <= b, '>': a > b, '>=': a >= b, '+': a + b, '-': a - b, '*': a * b}[op]
    if k == 'has':
        v = evaluate(e[1], req, store)
        if isinstance(v, Ent):
            return e[2] in store.attrs.get(v, {})
        if isinstance(v, dict):
            return e[2] in v
        raise CedarError('type error: has on a non-record')
    if k == 'like':
        return _like(e[2], evaluate(e[1], req, store))
    if k == 'is':
        v = evaluate(e[1], req, store)
        if not isinstance(v, Ent):
            raise CedarError('type error: is on a non-entity')
        if v.type != e[2]:
            return False
        if e[3] is None:
            return True
        return evaluate(('bin', 'in', ('lit', v), e[3]), req, store)
    if k == 'attr':
        v = evaluate(e[1], req, store)
        rec = store.attrs.get(v) if isinstance(v, Ent) else v if isinstance(v, dict) else None
        if rec is None or e[2] not in rec:
            raise CedarError(f'attribute {e[2]} not found')
        return rec[e[2]]
    if k == 'set':
        return [evaluate(x, req, store) for x in e[1]]
    if k == 'rec':
        return {n: evaluate(x, req, store) for n, x in e[1]}
    if k == 'ext':
        args = [evaluate(x, req, store) for x in e[2]]
        if len(args) != 1 or not isinstance(args[0], str):
            raise CedarError('extension constructors take one string')
        return ext_value(e[1], args[0])
    if k == 'call':
        v = evaluate(e[1], req, store)
        args = [evaluate(x, req, store) for x in e[3]]
        return call(v, e[2], args, store)
    raise CedarError('unknown expression ' + k)


def call(v, name, args, store):
    if name in ('contains', 'containsAll', 'containsAny', 'isEmpty'):
        if not isinstance(v, list):
            raise CedarError('type error: set expected')
        keys = {ckey(x) for x in v}
        if name == 'isEmpty':
            return not keys
        if name == 'contains':
            return ckey(args[0]) in keys
        if not isinstance(args[0], list):
            raise CedarError('type error: set expected')
        other = {ckey(x) for x in args[0]}
        return other <= keys if name == 'containsAll' else bool(other & keys)
    if name in ('hasTag', 'getTag'):
        if not isinstance(v, Ent) or not isinstance(args[0], str):
            raise CedarError('type error in tag access')
        tags = store.tags.get(v, {})
        if name == 'hasTag':
            return args[0] in tags
        if args[0] not in tags:
            raise CedarError('tag not found')
        return tags[args[0]]
    if isinstance(v, Ext):
        a = args[0] if args else None
        if v.kind == 'datetime':
            if name == 'offset' and isinstance(a, Ext) and a.kind == 'duration':
                return Ext('datetime', v.value + a.value)
            if name == 'durationSince' and isinstance(a, Ext) and a.kind == 'datetime':
                return Ext('duration', v.value - a.value)
            if name == 'toDate':
                return Ext('datetime', v.value - v.value % 86400000)
            if name == 'toTime':
                return Ext('duration', v.value % 86400000)
        if v.kind == 'duration':
            div = {'toMilliseconds': 1, 'toSeconds': 1000, 'toMinutes': 60000, 'toHours': 3600000, 'toDays': 86400000}
            if name in div:
                q = abs(v.value) // div[name]
                return -q if v.value < 0 else q
        if v.kind == 'decimal' and isinstance(a, Ext) and a.kind == 'decimal':
            ops = {'lessThan': v.value < a.value, 'lessThanOrEqual': v.value <= a.value,
                   'greaterThan': v.value > a.value, 'greaterThanOrEqual': v.value >= a.value}
            if name in ops:
                return ops[name]
        if v.kind == 'ip':
            if name == 'isInRange' and isinstance(a, Ext) and a.kind == 'ip':
                return v.value.version == a.value.version and v.value.subnet_of(a.value)
            flags = {'isIpv4': v.value.version == 4, 'isIpv6': v.value.version == 6,
                     'isLoopback': v.value.is_loopback, 'isMulticast': v.value.is_multicast}
            if name in flags:
                return flags[name]
    raise CedarError(f'unknown method {name}')


def scope_matches(sc, x, store):
    if sc[0] == 'any':
        return True
    if sc[0] == 'eq':
        return x == sc[1]
    if sc[0] == 'in':
        return any(store.is_in(x, t) for t in sc[1])
    return x.type == sc[1] and (sc[2] is None or store.is_in(x, sc[2]))


def satisfied(p, req, store):
    """True | False | 'error' for one policy."""
    if not (scope_matches(p.principal, req.principal, store) and scope_matches(p.action, req.action, store)
            and scope_matches(p.resource, req.resource, store)):
        return False
    try:
        for kind, e in p.conds:
            if _bool(evaluate(e, req, store)) != (kind == 'when'):
                return False
    except CedarError:
        return 'error'
    return True


def authorize(policies, req, store):
    """('Allow' | 'Deny', satisfied permit ids, satisfied forbid ids, ids of erroring policies)."""
    permits, forbids, errors = [], [], []
    for p in policies:
        r = satisfied(p, req, store)
        if r == 'error':
            errors.append(p.pid)
        elif r:
            (permits if p.effect == 'permit' else forbids).append(p.pid)
    return ('Allow' if (permits and not forbids) else 'Deny'), permits, forbids, errors
