import sys; sys.dont_write_bytecode = True
r"""Bridges to WSO2 Balana 1.2.29 and OW2 AuthzForce Core 21.0.1 (decisions, obligations, advice).

The jars are the sealed ones of the kit and are only read.  The JVM runs with src/java as
working directory and relative ASCII paths; request files, PDP configurations, repaired
policy copies and outputs go to ../work/engines.  Nothing is written under the sealed tree
(the Milestone 1 helpers run_balana, run_authzforce, compile_oracle and strict_copy write
there and are therefore not used; only the pure function request_xml is imported).
"""
import os
import re
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import u1_compiler as C  # noqa: E402
from u1_algebra import NA, P, D  # noqa: E402
from balana_oracle import request_xml, CONTENT_SELECTOR  # noqa: E402  (sealed, read-only, pure)

JAVA = HERE / 'java'
WORK = C.WORK / 'engines'
assert C.SEALED not in WORK.parents and C.SEALED not in JAVA.parents
ENG_REL = r'..\..\..\..\Bai_Bao_Hoi_Nghi_Quoc_Te_2026_2027\CLAUDE_PRO_KIT\22_VJCS_Q1_UPGRADE\03_engines'
JARS = {'balana': ENG_REL + r'\balana_jars\*', 'authzforce': ENG_REL + r'\authzforce_jars\lib\*'}
MAIN = {'balana': 'BalanaObligationProbe', 'authzforce': 'AuthzForceObligationProbe'}
BALANA_CODE = {0: P, 1: D, 2: 'I', 3: NA, 4: 'ID', 5: 'IP', 6: 'IDP'}
AZ_DEC = {'Permit': P, 'Deny': D, 'NotApplicable': NA, 'Indeterminate': 'I'}
AZ_OUT_OF_SCOPE = {'continue-a': 'XACML 2.0 policy; AuthzForce reads XACML 3.0 only',
                   'gpms': 'legacy XACML 1.0 combining algorithms and an undeclared namespace prefix'}
DEPRECATED_HOF = re.compile(r'urn:oasis:names:tc:xacml:1\.0:function:(any-of-any|any-of|all-of|map)(?=["\'<\s])')
NS3 = 'urn:oasis:names:tc:xacml:3.0:core:schema:wd-17'


def compile_probes():
    """javac the two probes into src/java/classes_<engine> (skipped when up to date)."""
    for kind in ('balana', 'authzforce'):
        src, out = JAVA / f'{MAIN[kind]}.java', JAVA / f'classes_{kind}'
        cls = out / f'{MAIN[kind]}.class'
        if cls.exists() and cls.stat().st_mtime >= src.stat().st_mtime:
            continue
        out.mkdir(exist_ok=True)
        proc = subprocess.run(['javac', '-encoding', 'UTF-8', '-nowarn', '-cp', JARS[kind], '-d', out.name,
                               src.name], cwd=JAVA, capture_output=True, text=True, encoding='utf-8',
                              errors='replace')
        if proc.returncode != 0:
            raise RuntimeError(f'javac {kind}: {proc.stderr[-1500:]}')


def strict_copy(policy_path, tag):
    """Schema-valid copy for AuthzForce (HL7): a <Condition> directly under <Policy> is dropped
    and the deprecated XACML 1.0 identifiers of any-of, all-of, any-of-any and map are replaced
    by their 3.0 identifiers.  Same two repairs as Milestone 1; the copy lives in ../work."""
    text = DEPRECATED_HOF.sub(r'urn:oasis:names:tc:xacml:3.0:function:\1',
                              Path(policy_path).read_text(encoding='utf-8'))
    ET.register_namespace('', NS3)
    root = ET.fromstring(text.encode('utf-8'))
    for pol in root.iter(f'{{{NS3}}}Policy'):
        for c in [c for c in pol if c.tag == f'{{{NS3}}}Condition']:
            pol.remove(c)
    WORK.mkdir(parents=True, exist_ok=True)
    out = WORK / f'{tag}_strict.xml'
    out.write_text(ET.tostring(root, encoding='unicode'), encoding='utf-8')
    return out


def _pdp_conf(tag, policy_path, xpath):
    conf = WORK / f'pdp_{tag}.xml'
    flag = ' xPathEnabled="true"' if xpath else ''
    conf.write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<pdp xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" '
        f'xmlns="http://authzforce.github.io/core/xmlns/pdp/8" version="8.1"{flag}>\n'
        '  <policyProvider id="rootPolicyProvider" xsi:type="StaticPolicyProvider">\n'
        f'    <policyLocation>{Path(policy_path).resolve().as_uri()}</policyLocation>\n'
        '  </policyProvider>\n</pdp>\n', encoding='utf-8')
    return conf


def _items(s):
    out = []
    for item in s.split('\u001e') if s else []:
        i = item.find('{')
        ident, body = (item, '') if i < 0 else (item[:i], item[i + 1:].rstrip('}'))
        assigns = []
        for a in body.split('\u001f'):
            if a:
                k, _, v = a.partition('\u001d')
                assigns.append((k, ' '.join(v.split())))
        out.append((ident, tuple(sorted(assigns))))
    return out


def run_engine(kind, policy_path, req_lines, tag, xpath=False):
    """One JVM over a batch of request lines.  Each answer is a dict: dec (P, D, NA, I and,
    for Balana, ID / IP / IDP), status, items = sorted [(kind 'O'|'A', id, assignments)]."""
    compile_probes()
    WORK.mkdir(parents=True, exist_ok=True)
    req, out = WORK / f'{tag}_req.txt', WORK / f'{tag}_{kind}_out.txt'
    req.write_text('\n'.join(req_lines) + '\n', encoding='utf-8')
    if out.exists():
        out.unlink()
    target = policy_path if kind == 'balana' else _pdp_conf(tag, policy_path, xpath)
    rel = lambda p: os.path.relpath(p, JAVA)  # noqa: E731
    proc = subprocess.run(['java', '-Dfile.encoding=UTF-8', '-cp', JARS[kind] + f';classes_{kind}', MAIN[kind],
                           rel(target), rel(req), rel(out)], cwd=JAVA, capture_output=True, text=True,
                          encoding='utf-8', errors='replace')
    if proc.returncode != 0:
        raise RuntimeError(f'{kind} failed: {proc.stderr[-1500:]}')
    if kind == 'balana' and 'Fail to load policy' in proc.stderr:
        raise RuntimeError('Balana could not load ' + Path(policy_path).name)
    rows = []
    for line in out.read_text(encoding='utf-8').split('\n'):    # not splitlines(): U+001D/E/F stay inside a line
        line = line.rstrip('\r')
        if not line:
            continue
        parts = (line.split('\t') + ['', '', '', ''])[:4]
        dec = parts[0]
        if kind == 'balana':
            dec = BALANA_CODE.get(int(dec), 'ERR') if dec.lstrip('-').isdigit() else 'ERR'
        else:
            dec = AZ_DEC.get(dec, 'ERR')
        items = sorted([('O', i, a) for i, a in _items(parts[2])] + [('A', i, a) for i, a in _items(parts[3])])
        rows.append({'dec': dec, 'status': parts[1], 'items': items})
    if len(rows) != len(req_lines):
        raise RuntimeError(f'{kind}: {len(rows)} answers for {len(req_lines)} requests')
    return rows


def refusal(ex):
    msg = str(ex)
    i = msg.find('Exception')
    j = msg.rfind('Caused by')
    return ' '.join((msg[j:] if j >= 0 else msg[max(0, i - 60):] if i >= 0 else msg[-300:]).split())[:300]


def xml_of(req, tree=None):
    return request_xml(C.wire_request(tree, req) if tree is not None else req, CONTENT_SELECTOR)


def phi(v):
    return v if v in (P, D, NA) else 'I'


# ------------------------------------------------------------------ the AuthzForce 21.0.1 profile
def authzforce_profile(tree, sem, req):
    """(decision, obligations) of AuthzForce 21.0.1 as two observed rules predict them.

    AZ-TYPE  an Indeterminate{P} or Indeterminate{D} returned by the combining algorithm of a
             Policy or PolicySet whose target matches leaves the vertex as Indeterminate{DP}.
             A parent combined by permit-overrides (deny-overrides) therefore answers
             Indeterminate where the standard answers Deny (Permit) next to a sibling of that
             value.  A vertex whose own target is Indeterminate keeps the type of Table 7.
    AZ-FC    first carrier: a Policy combined by deny-overrides, permit-overrides,
             deny-unless-permit or permit-unless-deny (ordered variants included) that returns
             its overriding effect d takes the obligations and advice of the first rule of
             value d that has an expression for d, not of the first rule of value d.
    The decision is 'P', 'D', 'NA' or 'I' (AuthzForce reports no Indeterminate type)."""
    vals, tv = C.node_values(tree, sem, req, True, az=True)
    d = vals[tree.root]
    return phi(d), (C.ref_obligations(tree, vals, tv, req, 'fc') if d in (P, D) else [])


# ------------------------------------------------------------------ the Balana 1.2.29 profile
def balana_eval(tree, sem, req, m1_mirror=False):
    """(decision, obligations) of Balana 1.2.29: 'P', 'D', 'NA', 'I' (plain Indeterminate) or
    'IP' / 'ID' / 'IDP', and the sorted obligation and advice instances.

    The decision follows exact_balana of Milestone 1 line by line (deviations D1-D12; that
    sealed function is only read and is the cross-check of this one), with one correction and
    three extensions:
      * D8 belongs to deny-overrides alone.  Balana's XACML 3.0 policy-combining
        deny-overrides returns Indeterminate{D} for (Indeterminate{D}, Permit) and for
        (Indeterminate{D}, Indeterminate{P}) where C.2 returns Indeterminate{DP}; its
        permit-overrides follows C.4 on the mirror inputs and returns Indeterminate{DP}.
        Milestone 1 mirrored D8 and predicts Indeterminate{P} there (the same decision class,
        another extended type).  m1_mirror=True reproduces that prediction, so that the
        sealed function can still be compared line by line;
      * deny-unless-permit and permit-unless-deny: Permit (Deny) exactly when a child returns
        it, a child policy with an Indeterminate target counting as Indeterminate;
      * D13: an Indeterminate obligation or advice assignment is dropped and the decision
        stays (the standard, Section 7.18, makes the decision Indeterminate);
      * the result objects Balana builds: a child's result returned as it is keeps its
        obligations, the non-overriding effect returns the obligations of every child that
        was evaluated to it, and a result created by the algorithm itself carries none.  The
        last point makes D4 lose obligations (D4-O): under XACML 3.0 deny-overrides policy
        combining a child with an Indeterminate target returns a bare Deny at once, so the
        obligations of a later child that really denies never reach the PEP."""
    CE = C.CE
    T, F, U = CE.T, CE.F, CE.U
    NA, IP, ID, IDP, I0 = CE.NA, CE.IP, CE.ID, CE.IDP, CE.I0
    INDET, PSI, SWAP = CE.INDET, CE.PSI, CE.SWAP
    cache = {}
    content = {k.category for k in req.bags if k.selector}

    def aval(aid):
        if aid not in cache:
            a = sem.atoms[aid]
            if any(k.selector and not req.bag(k) and k.category in content for k in a.keys):
                cache[aid] = U                                                    # D12
            else:
                cache[aid] = sem.atom(aid, req)
        return cache[aid]

    seq = frozenset({'seq_apply', 'seq_x2'})                                      # D1, D2

    def target(n):
        return CE.feval(n.target, aval, seq)

    def own(n, v, obs):
        """Result of a vertex whose decision is v: its own expressions join a Permit or Deny."""
        if v in (P, D):
            return v, obs + [(o.kind, o.oid, C.assign(o, req, True)) for o in n.obs if o.effect == v]
        return v, []

    def rule(r):
        tv = target(r)
        ind = I0 if r.version == '2.0' else (IP if r.effect == P else ID)        # D11
        if tv == F:
            return NA, []
        if tv == U:
            return ind, []
        if r.condition is not None:
            cv = CE.feval(r.condition, aval, seq)
            if cv == U:
                return ind, []
            if cv == F:
                return NA, []
        return own(r, r.effect, [])

    def node(n):
        v, obs = combine(n)
        return own(n, v, obs)

    def fa_child(c):
        """(skip, value, obligations) of a child the way first-applicable reads it (D6)."""
        if isinstance(c, C.RuleNode):
            v, obs = rule(c)
            return False, v, obs
        tv = target(c)
        if tv == U:
            return False, I0, []
        if tv == F:
            return True, NA, []
        v, obs = node(c)
        return False, v, obs

    def combine(p):
        kids = [tree.nodes[c] for c in p.children]
        alg = p.alg
        if alg == 'FA':
            for c in kids:
                skip, v, obs = fa_child(c)
                if not skip and v != NA:
                    return v, obs
            return NA, []
        if alg in ('DUP', 'PUD'):
            goal, other = (P, D) if alg == 'DUP' else (D, P)
            kept = []
            for c in kids:
                skip, v, obs = fa_child(c)
                if skip:
                    continue
                if v == goal:
                    return goal, obs
                if v == other:
                    kept += obs
            return other, kept
        if alg in ('DO', 'PO') and p.kind == 'Policy':
            res = [rule(c) for c in kids]
            vals = [v for v, _ in res]
            top = D if alg == 'DO' else P
            if alg == 'DO':
                v = CE.do_combine(IDP if x == I0 else x for x in vals)
            else:
                errd = errp = deny = errdp = False
                v = None
                for x in vals:
                    if x == P:
                        v = P
                        break
                    deny |= x == D
                    errd |= x == ID
                    errp |= x == IP
                    errdp |= x in (IDP, I0)
                if v is None:
                    v = IDP if (errdp or (errp and (errd or deny))) else IP if errp else D if deny else NA   # D7
            if v == top:
                return v, next(obs for x, obs in res if x == top)
            if v in (P, D):
                return v, [o for x, obs in res if x == v for o in obs]
            return v, []
        if alg in ('DO', 'PO'):                          # XACML 3.0 policy combining
            top, flip = (D, False) if alg == 'DO' else (P, True)
            other = P if top == D else D
            errd = errp = errdp = good = False
            seen = set()
            kept = []
            for c in kids:
                tv = target(c)
                if tv == U:
                    if alg == 'DO':
                        return D, []                     # D4, and D4-O: a bare Deny
                    continue                             # D5
                if tv == F:
                    continue
                v, obs = node(c)
                if v == NA:
                    continue
                if v == top:
                    return v, obs
                if v == I0:
                    continue                             # D9
                if v == other:
                    kept += obs
                seen.add(v)
                if flip:
                    v = SWAP[v]
                good |= v == P
                errd |= v == ID
                errp |= v == IP
                errdp |= v == IDP
            r = IDP if errdp else IDP if (errd and errp and good) else ID if errd else P if good \
                else IP if errp else NA                  # D8
            r = SWAP[r] if flip else r
            if alg == 'PO' and not m1_mirror:            # C.4 as written: D8 is not mirrored
                r = IDP if IDP in seen else IDP if (IP in seen and (ID in seen or D in seen)) else IP if IP in seen \
                    else D if D in seen else ID if ID in seen else NA
            return r, (kept if r == other else [])
        if alg in ('LDO_R', 'LPO_R'):
            top = D if alg == 'LDO_R' else P
            other = P if top == D else D
            potential = seen_other = err = False
            first, kept = None, []
            for c in kids:
                v, obs = rule(c)
                if v == top:
                    return top, obs
                if v in INDET:
                    err = True
                    first = first or v
                    if c.effect == top:
                        potential = True
                elif v == other:
                    seen_other = True
                    kept += obs
            if potential:
                return first, []
            if seen_other:
                return other, kept
            return (first, []) if err else (NA, [])
        if alg in ('LDO_P', 'LPO_P'):
            top = D if alg == 'LDO_P' else P
            other = P if top == D else D
            seen_other = err = False
            kept = []
            for c in kids:
                tv = target(c)
                if tv == F:
                    continue
                v, obs = (I0, []) if tv == U else node(c)                      # D10
                if v == NA:
                    continue
                if v == top:
                    return top, obs
                if v in INDET:
                    if top == D:
                        return D, []
                    err = True
                elif v == other:
                    seen_other = True
                    kept += obs
            if seen_other:
                return other, kept
            return (I0, []) if err else (NA, [])
        if alg == 'OOA':
            sel = None
            for c in kids:
                tv = target(c)
                if tv == U:
                    return I0, []
                if tv == T:
                    if sel is not None:
                        return I0, []
                    sel = c
            return (NA, []) if sel is None else node(sel)
        raise ValueError(alg)

    root = tree.nodes[tree.root]
    if isinstance(root, C.RuleNode):
        v, obs = rule(root)
    else:
        tv = target(root)
        v, obs = (NA, []) if tv == F else (I0, []) if tv == U else node(root)     # D3
    return ('I' if v == I0 else v), sorted(obs)


def balana_profile(tree, sem, req):
    """Decision of Balana 1.2.29 as the profile predicts it (see balana_eval)."""
    return balana_eval(tree, sem, req)[0]
