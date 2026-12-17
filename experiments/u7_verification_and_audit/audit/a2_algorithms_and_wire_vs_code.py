import sys; sys.dont_write_bytecode = True
r"""U7 audit a2: Algorithms 1 and 2 of the manuscript and Section S4 of the ESM against the executable code.

    python -I -B -X utf8 audit/a2_algorithms_and_wire_vs_code.py [u6|u7]

The code side is read, never imported: the obligation walk of U1 (u1_algebra.Cut._ob), its WIRE v2.1 form in the
Python reference, the Java and Rust verifiers, and the Lean definitions walkUnits / obProc / kindOf; the bundle
checks of the three verifiers of the target (v2.1 for u6, v2.2 for u7).
Checks
  1. Algorithm 1 (obligation walk): the stop and failure conditions of each line against the code and Lean;
  2. Algorithm 2 (verify): the order of the checks against the order of the reason codes in the three verifiers, and
     every check of the box exists in the code (and conversely for the bundle checks);
  3. the reason-code table of the ESM against the constants of the three languages;
  4. the four hash domain bytes; rules 2.1-a / 2.1-b; the anchors and rules of v2.2 in S4;
  5. the size and version statements about the verifiers (lines, patch sizes, which version a campaign measured).
Output: audit/results/a2_<target>.json.
"""
import re
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_common as AC  # noqa: E402

BUNDLE_ORDER_V21 = ['R_TRUST', 'R_BUNDLE_PARSE', 'R_SIG', 'R_MANIFEST', 'R_TRANSPARENCY_MISSING', 'R_CHECKPOINT', 'R_WITNESS',
                    'R_INCLUSION', 'R_CONSISTENCY']
BUNDLE_ORDER_V22 = ['R_TRUST', 'R_QUORUM', 'R_BUNDLE_PARSE', 'R_SIG', 'R_MANIFEST', 'R_TRANSPARENCY_MISSING', 'R_CHECKPOINT',
                    'R_WITNESS', 'R_POSITION', 'R_INCLUSION', 'R_CONSISTENCY']


def body_of(src, start_rx, end_rx):
    m = re.search(start_rx, src)
    if not m:
        return ''
    e = re.search(end_rx, src[m.end():])
    return src[m.start():m.end() + (e.start() if e else 4000)]


def code_order(body):
    out = []
    for m in re.finditer(r'\b(R_[A-Z_]+)\b', body):
        c = m.group(1)
        if c not in out:
            out.append(c)
    return out


def box(tex, label):
    i = tex.find('label{%s}' % label)
    j = tex.rfind('\\begin{algobox}', 0, i)
    k = tex.find('\\end{algobox}', i)
    return tex[j:k] if j >= 0 and k > 0 else ''


def lines_of(p):
    return Path(p).read_text(encoding='utf-8').count('\n')


def main():
    tgt = AC.target_arg()
    P = AC.target_paths(tgt)
    A = AC.Audit('a2', tgt)
    main_tex, esm_tex = AC.read(P['main_tex']), AC.read(P['esm_tex'])
    ver = P['wire_version']

    # ---------------------------------------------------------------- 1. Algorithm 1 against the walk
    lean_ob = AC.read(AC.LEAN / 'Obligations.lean')
    py_walk = AC.read(P['v_py'])
    alg1 = box(main_tex, 'alg:ob')
    a1 = AC.strip_tex(alg1)
    lean_first = re.search(r"let first := μ != \.all \|\| ord \|\| a == \.FA", lean_ob)
    lean_fc = re.search(r"let fc := μ == \.fc && rc && isFcAlg a && walkAbs a \(cdOf a d\)", lean_ob)
    lean_stop = re.search(r"if fc \|\| \(first && \(unitStat c a d u\)\.allAbs\) then some sub", lean_ob)
    py_first = "first = mode != 'all' or pg.ordered or pg.alg == 'FA'" in py_walk
    A.check('1-code-agrees', bool(lean_first and lean_fc and lean_stop and py_first),
            'the walk of Lean (obProc / walkUnits) and of the Python reference share one stop rule: ordered walk '
            '(mu != all, or ordered, or first-applicable) and first-carrier vertices (mu = fc, rule-combining DO/PO/DUP/PUD, '
            'gamma(d) absorbing)', 'major', 'Lean Obligations.lean, ' + P['v_py'].name)
    stop_line = re.search(r'State[^\n]*L\s*\\gets\s*L\s*\+[^\n]*', alg1) or re.search(r'\\Else[^\n]*', alg1)
    stop_text = AC.strip_tex(stop_line.group(0)) if stop_line else ''
    ok_stop = bool(re.search(r'ordered|first-applicable|\\mathit\{first\}|first and', stop_text + ' ' + a1)) and \
        (bool(re.search(r'rule-combining|first[- ]carrier', a1)) or ('\\mathit{fc}' in alg1 and 'DO, PO, DUP or PUD' in alg1)) and \
        not re.search(r'stop if \$?\\gamma\(d\)\$? is absorbing or \$?\\mu\s*=\s*\$? ?fc', alg1)
    A.check('1-alg1-stop', ok_stop,
            'Algorithm 1 stops after a witness only when the walk is ordered at the vertex (mu != all, or the vertex is ordered '
            'or first-applicable) and gamma(d) is absorbing, or at a first-carrier vertex; never at an unordered vertex under all',
            'major', 'main, Algorithm 1, the line that adds Ob(u, d)',
            'The box says "stop if gamma(d) is absorbing or mu = fc".  Code and Lean stop when fc || (first && allAbs): under '
            'all at an unordered vertex the walk takes every child of value d (Definition 6), and under fc at a vertex that '
            'is not a rule-combining DO/PO/DUP/PUD vertex it is walked as under first.  Example: mu = fc, d = P, a '
            'policy-combining deny-overrides vertex; gamma(P) is not absorbing, so the code collects every Permit child while '
            'the box stops after the first.', 'Obligations.lean walkUnits/obProc; u3_ref walk (first, fc)',
            'define first and fc in the box and use them on the stop and the failure lines')
    ok_fail = bool(re.search(r'first|ordered', AC.strip_tex(re.search(r'If\{not[^\n]*\n[^\n]*', alg1).group(0)) if
                             re.search(r'If\{not[^\n]*\n[^\n]*', alg1) else ''))
    A.check('1-alg1-mixed', ok_fail,
            'Algorithm 1 says when a unit that cannot contribute ends the walk: only on an ordered walk that is not first-carrier '
            '(stop when every state of the unit is absorbing, fail when only some are)', 'moderate',
            'main, Algorithm 1, the "not maybe" line', 'The box writes "if the walk may stop at u then stop when every state '
            'of u is absorbing, else fail" without saying when the walk may stop.', 'walkUnits: if first && !fc && anyAbs',
            'name the condition')

    # ---------------------------------------------------------------- 2. Algorithm 2 against the bundle checks
    srcs = {'python': AC.read(P['v_py']), 'java': AC.read(P['v_java']), 'rust': AC.read(P['v_rust'])}
    bodies = {'python': body_of(srcs['python'], r'def verify_bundle\(', r'\n# -{10,}'),
              'java': body_of(srcs['java'], r'static Result verifyBundle\(', r'\n    static |\n    /\*\*'),
              'rust': body_of(srcs['rust'], r'fn verify_bundle\(', r'\n// -{10,}|\nfn ')}
    orders = {k: [c for c in code_order(v) if c != 'R_NO_EPOCH'] for k, v in bodies.items()}
    want = BUNDLE_ORDER_V22 if ver == 'v2.2' else BUNDLE_ORDER_V21
    A.check('2-bundle-order-code', all(o == want for o in orders.values()),
            'the three verifiers check a bundle in the same order', 'major', 'verifiers ' + ver, str(orders))
    alg2 = box(main_tex, 'alg:verify')
    a2 = AC.strip_tex(alg2)
    has_pos_code = all('R_POSITION' in o for o in orders.values())
    claims_pos = bool(re.search(r'e\s*-\s*e_?0|e-e_0|e - e_0', a2))
    A.check('2-alg2-position-in-code', (not claims_pos) or has_pos_code,
            'every check that Algorithm 2 names exists in the verifiers: the box checks the manifest "at leaf e - e0"',
            'major', 'main, Algorithm 2 line 3; ESM S4',
            'The box and S4 state the position rule, but the WIRE v2.1 verifiers in Python, Java and Rust take the leaf index '
            'from the bundle and never compare it with the epoch (U5c finding K).', 'verify_bundle / verifyBundle / verify_bundle',
            'implement rule 2.2-b (U7 phase 7A) and say WIRE v2.2')
    claims_quorum = bool(re.search(r'2t|quorum', a2))
    A.check('2-alg2-quorum', claims_quorum and all('R_QUORUM' in o for o in orders.values()),
            'Algorithm 2 checks the quorum condition |trusted| + f < 2t of Theorem 6 on the trust anchors, and the verifiers do',
            'major', 'main, Algorithm 2 (Require line and Profile T line)',
            'Theorem 6 needs |trusted| + f < 2t, but neither the box nor the v2.1 verifiers check it: a 1-of-3 configuration, '
            'or one key listed under two names, is accepted.', 'u7_v22_verification.json C_quorum', 'rule 2.2-a, R_QUORUM')
    req = re.search(r'\\Require([^\n]*)', alg2)
    A.check('2-alg2-anchors', bool(req and re.search(r'e_0', req.group(1)) and re.search(r'\bf\b|\$f\$', req.group(1))),
            'the Require line of Algorithm 2 lists the anchor fields the checks use (epoch0 and f)', 'moderate', 'main, Algorithm 2')
    # order of the Profile T checks in the text
    kw = [('checkpoint', 'R_CHECKPOINT'), ('cosignature', 'R_WITNESS'), ('leaf', 'R_POSITION'), ('inclusion', 'R_INCLUSION'),
          ('consistency', 'R_CONSISTENCY')]
    pos = [(a2.find(k), c) for k, c in kw if a2.find(k) >= 0]
    txt_order = [c for _, c in sorted(pos)]
    code_t = [c for c in want if c in dict(kw).values() or c in ('R_CHECKPOINT', 'R_WITNESS', 'R_INCLUSION', 'R_CONSISTENCY', 'R_POSITION')]
    A.check('2-alg2-order-text', [c for c in txt_order if c in code_t] == [c for c in code_t if c in txt_order],
            'the Profile T checks of Algorithm 2 come in the order of the code', 'moderate', 'main, Algorithm 2 line 3',
            f'text {txt_order} vs code {code_t}')
    # certificate checks: the reasons of lines 4-7 exist in the code
    cert_codes = code_order(body_of(srcs['python'], r'def verify_cert\(', r'\ndef ob_digest'))
    A.check('2-cert-order', cert_codes[:9] == ['R_NO_EPOCH', 'R_REQUEST', 'R_PARSE', 'R_OBMODE', 'R_PAGE_ORDER', 'R_PAGE_PARSE',
                                               'R_UNLINKED', 'R_KIND', 'R_KEY'],
            'the certificate checks of Algorithm 2 (lines 4-6) follow the code order (request, certificate, semantics, page '
            'order, page decoding, links, kinds, keys)', 'moderate', 'Python reference', str(cert_codes))

    # ---------------------------------------------------------------- 3. reason codes
    tab = re.findall(r'(\d+) & \\texttt\{([A-Z\\_]+)\}', esm_tex)
    table = {int(n): name.replace('\\_', '_') for n, name in tab}
    java = {name: int(v) for name, v in re.findall(r'\b(R_[A-Z_]+|OK) = (\d+)', srcs['java'])}
    rust = {name: int(v) for name, v in re.findall(r'const (R_[A-Z_]+): u32 = (\d+);', srcs['rust'])}
    pyw = dict(re.findall(r'(\d+) (R_[A-Z_]+|OK)', AC.read(AC.U3 / 'WIRE_SPEC.md')[AC.read(AC.U3 / 'WIRE_SPEC.md').find('## 9.'):][:900]))
    pycodes = {name: int(n) for n, name in pyw.items()}
    for name, v in re.findall(r'^(R_[A-Z_]+) = (\d+)', srcs['python'], re.M):
        pycodes[name] = int(v)
    code_names = {v: k for k, v in java.items() if k != 'OK'}
    same = all(java.get(k) == rust.get(k) == pycodes.get(k) for k in java if k != 'OK')
    A.check('3-codes-languages', same, 'the three verifiers number the reason codes alike', 'major', 'verifiers ' + ver,
            f'java {len(java)}, rust {len(rust)}, python {len(pycodes)}')
    A.check('3-codes-table', {k: v for k, v in table.items() if k != 0} == code_names,
            'the reason-code table of the ESM lists exactly the codes of the verifiers', 'moderate', 'ESM, reason-code table',
            f'missing in the table: {sorted(set(code_names) - set(table))}; extra: {sorted(set(table) - set(code_names) - {0})}')

    # ---------------------------------------------------------------- 4. domain bytes, 2.1 rules, v2.2 rules in S4
    dom = re.findall(r'\\texttt\{0x0(\d)\} for', main_tex)
    A.check('4-domain-bytes', set(dom) >= {'0', '1', '2', '3'} and
            "D_LEAF, D_NODE, D_PAGE, D_KEY = b'\\x00', b'\\x01', b'\\x02', b'\\x03'" in AC.read(AC.U3 / 'src' / 'u3_crypto.py')
            and 'D_LEAF = {0}, D_NODE = {1}, D_PAGE = {2}, D_KEY = {3}' in srcs['java']
            and '&[0u8], man' in srcs['rust'] and '&[1u8], a, b' in srcs['rust'] and '&[2u8], p' in srcs['rust']
            and '&[3u8], raw' in srcs['rust'], 'the four hash domain bytes of the paper are those of the code', 'major', 'main Section 7.2')
    r21 = all('WIRE v2.1, layer 1' in s and 'WIRE v2.1, layer 2' in s for s in (srcs['java'], srcs['rust'])) and \
        "pg.alg == 'FA'" in srcs['python'] and 'def dec_page21' in srcs['python']
    A.check('4-rules-21', r21, 'rules 2.1-a and 2.1-b are in the three verifiers', 'major', 'verifiers ' + ver)
    s4 = esm_tex[esm_tex.find('label{s4}') - 200: esm_tex.find('label{s5}')]
    title = re.search(r'\\section\{([^}]*)\}\\label\{s4\}', esm_tex)
    s4_ok = bool(title and 'v2.2' in title.group(1)) and bool(re.search(r'2\.2-a', s4)) and bool(re.search(r'2\.2-b', s4)) \
        and bool(re.search(r'epoch_?\\?_?0|e_0', s4)) and bool(re.search(r'max\\?_faulty|\$f\$', s4))
    A.check('4-s4-v22', s4_ok, 'ESM S4 describes the wire format the verifiers implement: WIRE v2.2 with the anchor fields '
            'epoch0 and max_faulty and rules 2.2-a / 2.2-b', 'moderate', 'ESM S4',
            'S4 is titled v2.1 and states the position rule as a check of the verifier, which v2.1 does not have.', '', 'retitle and add')

    # ---------------------------------------------------------------- 5. sizes and versions
    tx = AC.strip_tex(main_tex)
    m = re.search(r'Java verifier of ([\d,]+) lines.*?Rust verifier of ([\d,]+) lines', tx)
    jl, rl = (int(x.replace(',', '')) for x in m.groups()) if m else (None, None)
    real = (lines_of(P['v_java']), lines_of(P['v_rust']))
    named_ver = re.search(r'Three verifiers decode WIRE (v2\.\d)', tx)
    A.check('5-verifier-lines', (jl, rl) == real and named_ver and named_ver.group(1) == ver,
            'the line counts of the verifiers are those of the version the sentence names', 'moderate', 'main Section 8 (Code)',
            f'paper: {jl}, {rl} lines for {named_ver.group(1) if named_ver else "?"}; files of {ver}: {real} lines; the paper\'s '
            'counts are those of the v2.0 sources of U3 (newline count + 1)', '03_u3_systems/results/u3_verifiers_and_transparency.json '
            'meta.sources', 'give the counts of the delivered version')
    campaign = re.search(r'Agreement of the verifiers\.?(.{0,400})', tx)
    A.check('5-campaign-version', bool(campaign and re.search(r'v2\.0', campaign.group(1))),
            'the agreement campaign (honest frames, adversarial mutants, Ed25519 and RFC 9162 cases) is attributed to the version '
            'it measured (v2.0, U3)', 'moderate', 'main Section 8 (Agreement of the verifiers)',
            'The paragraph follows "Three verifiers decode WIRE v2.1" but its numbers come from the v2.0 verifiers of U3; the '
            'patched versions were re-checked by the four-way comparison and, in U7, by the v2.2 campaign.', '', 'say v2.0')
    tcb = re.search(r'fewer than ([\d,]+) lines', tx)
    A.check('5-tcb', tcb and max(real) < int(tcb.group(1).replace(',', '')),
            'the trusted base stays below the bound the paper states', 'moderate', 'main Sections 1 and 10', f'{tcb.group(1) if tcb else None} vs {real}')
    return A.write({'bundle_order_code': orders, 'cert_order_code': cert_codes, 'verifier_lines': real})


if __name__ == '__main__':
    main()
