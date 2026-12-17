import sys; sys.dont_write_bytecode = True
r"""U5 probes: two hidden preconditions that the Lean proofs made explicit, checked against
the Python reference of U1 (imported READ-ONLY; work files under 05_u5_lean_core/work/aux).

  A  Theorem 7, semantics `all`.  The proof needs a first-applicable vertex to be walked in
     document order.  The compiler always marks FA as ordered, but the page format does not
     force the flag.  On an FA page WITHOUT the flag, a sealed split page hides a later child
     of value d, and the obligation test returns a strict subset of W_all.

  B  Theorem 4.  Assumption R gives a value outside every finite set; the proof also uses a
     value that PASSES each test.  An order test against the least string ("x < ''") has no
     passing value: the cut is bag-free in the sense of Definition 4 and E(C) != V(C).

Output: results/u5_probe_findings.json
Run:    python -I -B -X utf8 src/u5_probe_findings.py
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
U5 = HERE.parent
PROJECT = U5.parent
WORK = U5 / 'work' / 'aux'
OUT = U5 / 'results' / 'u5_probe_findings.json'
sys.path.insert(0, str(PROJECT / '01_u1_theory_compiler' / 'src'))

import u1_algebra as A  # noqa: E402
import u1_compiler as C  # noqa: E402
import u1_search as S  # noqa: E402
import u1_xml as X  # noqa: E402
from u1_algebra import P, D  # noqa: E402


def rob(rid, eff):
    return X.rule(rid, eff, obs=[X.ob('O', 'ob-' + rid, eff, ('src', rid))])


def ids(obs):
    return [o[1] for o in obs]


def probe_a():
    """FA[R1: Deny+ob, R2: Permit, R3: Deny+ob, R4: Permit, R5: Deny+ob], k = 2."""
    xml = X.doc(X.policy('p', 'FA', [rob('R1', 'D'), X.rule('R2', 'P'), rob('R3', 'D'), X.rule('R4', 'P'),
                                     rob('R5', 'D')]))
    tree, _ = C.compile_xml(xml, 'u5_probe_fa', WORK)
    sem = C.CE.Semantics(tree)
    req = C.Request({})
    out = {'policy': 'first-applicable[R1: Deny + obligation, R2: Permit, R3: Deny + obligation, R4: Permit, '
                     'R5: Deny + obligation], fan-out 2', 'modes': {}}
    for flag in ('ordered (as compiled)', 'ordered flag removed'):
        e = C.Engine(tree, (), 2, 'ii')
        root_pid = e.root.child
        raw = dict(e.raw)
        root_hdr = dict(e.root_hdr)
        ordered = True
        if flag != 'ordered (as compiled)':
            data = raw.pop(root_pid)
            assert b'"ord":1,' in data
            data = data.replace(b'"ord":1,', b'', 1)
            new_pid = A.page_hash(data)
            raw[new_pid] = data
            root_hdr['h'] = new_pid
            root_pid = new_pid
            ordered = False
        atoms, pages = {}, {}
        for pid, data in raw.items():
            pages[pid] = A.parse_page(data, atoms)
        assert pages[root_pid].ordered == ordered and pages[root_pid].alg == 'FA'
        root = A.Slot(root_hdr)
        # the cut: every page but the split page that holds R4, R5 (and its two rules)
        last = pages[root_pid].slots[-1]
        hidden = {last.child} | {s.child for s in pages[last.child].slots}
        cut = A.Cut(pages, root)
        cut.opened = set(pages) - hidden
        v = sorted(cut.values())
        obs, hint = cut.obligations(D, 'all')
        # the reference W_all on the tree, with the vertex read as the page says
        tree.nodes[tree.root].ordered = ordered
        vals, tv = C.node_values(tree, sem, req, True)
        ref = C.ref_obligations(tree, vals, tv, req, 'all')
        cert = {'decision': D, 'pages': [raw[p] for p in sorted(cut.opened)], 'support': {}, 'ob_mode': 'all',
                'obligations': [list(o) for o in (obs or [])]}
        ok, why = A.verify(cert, {'root': root_hdr, 'keys': e.kid, 'xi': [], 'ob_mode': 'all'}, {})
        out['modes'][flag] = {
            'page_is_ordered': ordered, 'sealed': 'the split page of R4, R5 (state {P}, hasOb bit for Deny = 1)',
            'V': v, 'procedure_returns': None if hint else ids(obs), 'W_all_reference': ids(ref),
            'checker_accepts_the_certificate': ok, 'checker_reason': why,
            'certificate_is_missing': sorted(set(ids(ref)) - set(ids(obs or [])))}
    tree.nodes[tree.root].ordered = True
    return out


def probe_b():
    k = X.key('s', 'k')
    cases = {
        'cmp1: one-and-only(k) < ""  (no passing value)':
            X.apply('string-less-than', X.apply('string-one-and-only', X.des(k)), X.val('')),
        'cmp1: one-and-only(k) < "m" (control)':
            X.apply('string-less-than', X.apply('string-one-and-only', X.des(k)), X.val('m')),
        'cmp1: one-and-only(k) = "m" (control)': X.eq1(k, 'm'),
    }
    out = {}
    for name, cond in cases.items():
        xml = X.doc(X.policy('p', 'FA', [X.rule('R1', 'P', cond=cond), X.rule('R2', 'D')]))
        tree, _ = C.compile_xml(xml, 'u5_probe_r_%d' % len(out), WORK)
        e = C.Engine(tree, (), 2, 'ii')
        req = C.Request({})
        dom = {key: ['', 'a', 'm', 'zz'] for key in tree.keys}
        opened = set(e.pages)
        cut = S.make_cut(e, req, opened, [])
        status, exact, occ = S.exact_set(e, req, opened, [], dom)
        atoms = [(a.kind, a.fn, [A.enc(c) for c in a.consts]) for a in e.atoms.values()]
        out[name] = {'atoms': atoms, 'cut': 'every page open, the key unread', 'V': sorted(cut.values()),
                     'E': sorted(exact), 'E_status': status, 'key_read_once': S.key_read_once(occ),
                     'bag_free': S.bag_free(e, occ, dom), 'E_equals_V': sorted(exact) == sorted(cut.values())}
    return out


def main():
    doc = {'A_theorem7_all_needs_ordered_FA': probe_a(), 'B_theorem4_needs_satisfiable_tests': probe_b()}
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else OUT
    out.write_text(json.dumps(doc, ensure_ascii=False, indent=1), encoding='utf-8', newline='\n')
    for fl, r in doc['A_theorem7_all_needs_ordered_FA']['modes'].items():
        print('A', fl, '| V', r['V'], '| procedure', r['procedure_returns'], '| W_all', r['W_all_reference'],
              '| accepted', r['checker_accepts_the_certificate'], '| missing', r['certificate_is_missing'])
    for nm, r in doc['B_theorem4_needs_satisfiable_tests'].items():
        print('B', nm, '| V', r['V'], '| E', r['E'], '| bag_free', r['bag_free'], '| E == V', r['E_equals_V'])


if __name__ == '__main__':
    main()
