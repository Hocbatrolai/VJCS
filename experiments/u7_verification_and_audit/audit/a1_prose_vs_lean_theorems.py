import sys; sys.dont_write_bytecode = True
r"""U7 audit a1: every Definition, Lemma, Proposition, Corollary and Theorem of the manuscript and of the ESM against
the formal statements in 05_u5_lean_core/lean/CertHier/*.lean (read-only) and the independent rebuild of U7.

    python -I -B -X utf8 audit/a1_prose_vs_lean_theorems.py [u6|u7]

Checks
  A. every \Lean{name} of the manuscript and the ESM names a theorem or definition that exists in the Lean sources;
  B. the hypotheses that the Lean statement carries and that prose easily drops (one rule per result: the rule names
     the Lean evidence that it reads, and the phrase that the paper statement must contain);
  C. the counts the paper gives about the development (results, theorems, definitions, modules, lines, axiom sets)
     against the complete inventory and kernel audit of src/u7_lean_rebuild.py (results/u7_lean_rebuild.json);
  D. the scope statements (what is not mechanized) against the catalogue of U5.
Output: audit/results/a1_<target>.json.
"""
import re
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_common as AC  # noqa: E402


def lean_sources():
    out = {}
    for p in sorted(AC.LEAN.glob('*.lean')):
        if p.name != 'AxiomAudit.lean':
            out[p.stem] = AC.read(p)
    return out


def lean_has(srcs, name):
    """A theorem / def / structure named `name` (last component) exists in the sources."""
    short = name.split('.')[-1]
    rx = re.compile(r'(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*'
                    r'(?:theorem|def|abbrev|structure|inductive)\s+(?:[\w.]*\.)?' + re.escape(short) + r'(?=[\s:({\[])')
    return any(rx.search(t) for t in srcs.values())


def lean_stmt(srcs, module, name, lines=12):
    t = srcs[module]
    i = t.find('theorem ' + name)
    if i < 0:
        i = t.find('structure ' + name)
    return t[i:i + 2000] if i >= 0 else ''


def main():
    tgt = AC.target_arg()
    P = AC.target_paths(tgt)
    A = AC.Audit('a1', tgt)
    main_tex, esm_tex = AC.read(P['main_tex']), AC.read(P['esm_tex'])
    srcs = lean_sources()
    rb = AC.load_json(AC.U7 / 'results' / 'u7_lean_rebuild.json')
    u5 = AC.load_json(AC.U5 / 'results' / 'u5_lean_theorems_and_parity.json')

    # ---------------------------------------------------------------- A. Lean names
    i0 = esm_tex.find('label{tab:cases}')
    cases_block = esm_tex[esm_tex.rfind('\\begin{table}', 0, i0):esm_tex.find('\\end{table}', i0)] if i0 > 0 else ''
    case_names = sorted({n.replace('\\_', '_') for n in re.findall(r'\\Lean\{([^}]*)\}', cases_block)})
    names = sorted(set(re.findall(r'\\Lean\{([^}]*)\}', main_tex + esm_tex.replace(cases_block, ''))))
    names = [n.replace('\\_', '_') for n in names]
    missing = [n for n in names if not lean_has(srcs, n)]
    e1_cases = set(AC.load_json(AC.U1 / 'results' / 'u1_e1_engine_and_obligation_parity.json')['cases']['table'])
    A.check('A-esm-case-names', all(c in e1_cases for c in case_names),
            'every case name of ESM Table S8 is a fixed case of experiment E1', 'minor', 'ESM Table S8',
            f'{len(case_names)} names; not in E1: {[c for c in case_names if c not in e1_cases]}')
    A.check('A-lean-names', not missing, 'every \\Lean{} name of the manuscript and the ESM exists in the Lean sources',
            'moderate', 'main + ESM', f'{len(names)} names; missing: {missing}', 'grep of CertHier/*.lean', 'rename to the Lean name')
    A.info('lean_names_cited', len(names))

    def stmt(label, tex=main_tex):
        e = AC.env_by_label(tex, label)
        return AC.strip_tex(e[2]) if e else ''

    # ---------------------------------------------------------------- B. hypotheses, result by result
    # Theorem 1: the Lean hypothesis is Index.Valid (four slot invariants + a root that is not a split page)
    valid = lean_stmt(srcs, 'Index', 'SlotValid')
    A.check('B-thm1-invariants', all(f in valid for f in ('mask :', 'own :', 'lift :', 'lsub :'))
            and re.search(r'four (header|slot) invariants', AC.strip_tex(main_tex[main_tex.find('label{thm:sound}') - 2500:
                                                                                    main_tex.find('label{thm:sound}') + 1800])),
            'Theorem 1 names its hypothesis as the four header invariants that the Lean theorem assumes (Index.Valid), '
            'not only "built in mode (i) or (ii)"', 'minor', 'main, Theorem 1 (thm:sound)',
            'theorem1 assumes ix.Valid: SlotValid = {mask (Lemma 3a), own (Lemma 2), lift (Lemma 4, last claim), lsub (Lemma 3c)} '
            'and a non-split root; the build of modes (i)/(ii) establishes them (Header.lean, SlotValid from Canon).',
            'Index.lean:246 structure SlotValid; Soundness.lean:282 theorem theorem1', 'state the four invariants once')
    # Lemma 1
    s = stmt('lem:folds')
    A.check('B-lem1-legacy', 'reported decision' in s and 'six families' in s,
            'Lemma 1 separates the six XACML 3.0 families (value for value) from the four legacy ones (reported decision)',
            'moderate', 'main, Lemma 1', s[:200], 'Algebra.lean lemma1_appendixC; catalogue correction 3')
    # Lemma 4 (NA-strictness), Lean lemma5
    s = stmt('lem:nastrict')
    l5 = lean_stmt(srcs, 'Header', 'lemma5')
    A.check('B-lem4-modes', 'mode (i) or (ii)' in s and 'NA-strict' in s and '(v.value ρ = .NA ↔ tg.eval ρ = .F)' in l5,
            'Lemma 4 is stated for modes (i)/(ii) and NA-strict families, as Lean lemma5', 'moderate', 'main, Lemma 4', s[:160])
    # Corollary 1: the Lean statement is existential (a page tree, a request and a cut on which the naive rule fails)
    s = stmt('cor:trap')
    c51 = lean_stmt(srcs, 'Refine', 'corollary5_1')
    exist = bool(re.search(r'\b(there (is|are)|has a request|some request|on which)\b', s))
    A.check('B-cor1-existential', exist and '∃' in c51,
            'Corollary 1 claims what Lean proves: an existential (some store with a DUP / PUD vertex, a request and a cut on '
            'which the naive rule certifies a wrong value), not unsoundness "as soon as" a DUP / PUD vertex has lifted constraints',
            'major', 'main, Corollary 1 (cor:trap)',
            'The universal wording is false: a DUP vertex whose own constraint set is contained in its lifted one (target '
            'role = a over rules role = a, role = b) is sealed only by requests that also violate its own constraint, which '
            'make it NotApplicable, so the naive rule certifies the standard value there.  Lean corollary5_1 is the '
            'existential statement.', 'Refine.lean:451 corollary5_1 (∃ root r c, ...)', 'state the corollary existentially')
    # Proposition 2 (collapse), item (2): fixed target
    s = stmt('prop:collapse')
    A.check('B-prop2-fixed-target', 'fixes the target value' in s and 'without fixing its target' in s,
            'Proposition 2(2) keeps the fixed-target condition of Lean proposition6_2 and its counterexample', 'moderate',
            'main, Proposition 2', s[:120], 'Collapse.lean:92 proposition6_2 (ht : SetEq tvs [t]); proposition6_2_counterexample')
    # Lemma 5 (closure bags): transitive relation, finite down-sets
    s = stmt('lem:closure')
    A.check('B-lem5-transitive', 'transitive' in s, 'Lemma 5 needs transitivity only (Lean closure_bag_coarsening)', 'minor',
            'main, Lemma 5', s[:120])
    A.check('B-lem5-finite', bool(re.search(r'finite (down|closure)|down-sets? (are|is) finite|bags? (are|is) finite', s)),
            'Lemma 5 states that the closure bags are finite (Lean IsDownBag: a finite list holding exactly the elements below x)',
            'minor', 'main, Lemma 5 (lem:closure)', 'B(x) = {c : c <= x} is a bag (a finite multiset) only when the down-sets are '
            'finite; the Lean encoding assumes a finite list.', 'Closure.lean:23 IsDownBag', 'add "with finite down-sets"')
    # Definition 5 (bag-free): two-key atoms need (B1); (B2)/(B3) are about one-key occurrences
    d5 = AC.env_by_label(main_tex, 'def:bagfree')
    s = AC.strip_tex(d5[2]) if d5 else ''
    bf = lean_stmt(srcs, 'Exactness', 'BagFreeCut') + srcs['Exactness'][srcs['Exactness'].find('def BagFreeCut'):][:600]
    two_key_rule = bool(re.search(r'every two-key atom[^.]*\(B1\)|two-key atom[^.]*(must|satisfies|satisfy)[^.]*\(B1\)', s))
    one_key_b2 = bool(re.search(r'\(B2\)[^;]*?(one-key|not a two-key)', s))     # up to the end of the (B2) clause
    A.check('B-def5-two-key', two_key_rule and one_key_b2 and 'a.two = true → PairOK' in bf,
            'Definition 5 requires (B1) of every two-key atom on an unread key and applies (B2) / (B3) to one-key occurrences, '
            'as Lean BagFreeCut does; otherwise a half-read pair satisfies (B2) and Theorem 2 fails',
            'major', 'main, Definition 5 (def:bagfree) and Theorem 2',
            'As written, an unread key whose only occurrence is a two-key atom with its other key read has one occurrence of '
            'kind (a) and satisfies (B2) Single; the cut is then "bag-free" and Theorem 2 claims E(C) = V(C).  U5b found 36 '
            'such cuts with E(C) != V(C) (pair vectors), and the paper itself says (B1) must fail there.',
            'Exactness.lean:1296 BagFreeCut (two-key atoms: PairOK; one-key occurrences: KeyBagFree); '
            'theorem4_pair_needs_both_keys_unread', 'make (B1) mandatory for two-key atoms, (B2)/(B3) one-key')
    A.check('B-def5-nonempty-sets', bool(re.search(r'non-empty', s)),
            'Definition 5 (B2) with sealed constraints asks for non-empty constraint sets (Lean Free.conNe), which the proof '
            'of Theorem 2 uses (one element of each S_j)', 'minor', 'main, Definition 5 (B2)', '',
            'Exactness.lean Free.conNe : c.vals ≠ []', 'add "non-empty"')
    # Theorem 2: rich atoms
    s = stmt('thm:exact')
    A.check('B-thm2-rich', 'rich' in s and 'bag-free' in s and 'mode (i) or (ii)' in s,
            'Theorem 2 carries bag-freeness, richness and the build mode (Lean theorem4: Canon, BagFreeCut with Rich1/Rich2)',
            'major', 'main, Theorem 2', s[:160])
    # Theorem 3(a): non-empty clauses in the tree form
    s = stmt('thm:complexity')
    A.check('B-thm3a-nonempty', 'every clause is non-empty' in s,
            'Theorem 3(a) states the tree form for non-empty clauses (Lean theorem3a_tree)', 'major', 'main, Theorem 3(a)', s[:160],
            'Complexity.lean theorem3a_tree, theorem3a_tree_needs_nonempty_clauses')
    # Lemma 6 (small worlds)
    s = stmt('lem:small')
    A.check('B-lem6', '2n_k+2' in s.replace(' ', '') and 'mode (i) or (ii)' in s,
            'Lemma 6 keeps the bound 2n_k+2 and the build mode (Lean lemma4_small_worlds: Canon m)', 'moderate', 'main, Lemma 6', s[:160])
    # Theorem 4 (obligations): exact bits; rc vertices over rules only
    s = stmt('thm:obl')
    ob = lean_stmt(srcs, 'ObligationsProof', 'Index.ObReady')
    A.check('B-thm4-conditions', 'exact obligation bits' in s and re.search(r'only rules|rules only|has only rules', s)
            and 'bitP' in ob and 'wf' in ob,
            'Theorem 4 states its two store conditions as Lean ObReady does: exact obligation bits, and every vertex flagged '
            'rule-combining has only rules as children', 'minor', 'main, Theorem 4 (thm:obl)',
            'The paper writes "let every rule-combining vertex combine rules", a tautology on its face; the condition is that a '
            'vertex carrying the rule-combining flag has rules as its only children (Page.ObWF).', 'ObligationsProof.lean:1158 Index.ObReady',
            'reword')
    # Theorem 5 (padding): B_b(0) = 1 and fixed-width headers; the capped count is defined
    pad = main_tex[main_tex.find('label{thm:pad}') - 400: main_tex.find('label{thm:pad}') + 2600]
    sp = AC.strip_tex(pad)
    A.check('B-thm5-b0', 'B_b(0)=1' in sp.replace(' ', '') and 'fixed-width' in sp,
            'Theorem 5 uses B_b(0) = 1 and fixed-width headers (Lean theorem2_support, decimal_header_leaks)', 'moderate',
            'main, Theorem 5')
    A.check('B-thm5-cap', bool(re.search(r'min\(N|\\min|min\s*\(', pad)),
            'Theorem 5 defines the capped padded count it bounds (Lean padCap b N s = min N (B_b s))', 'minor',
            'main, Theorem 5 (thm:pad)', 'The statement bounds the values "with a cap of N pages" but never defines the capped count.',
            'Padding.lean:31 padCap', 'define min(N, B_b(s))')
    # Proposition 6 (tier law): the boundary condition belongs to the statement
    s = stmt('prop:tier')
    tl = lean_stmt(srcs, 'Tiers', 'tier_law')
    A.check('B-prop6-boundary', 'non-empty' in s and '1 ≤ L ∨ ∀ b ∈ runTrace' in tl,
            'Proposition 6 (tier law) states the boundary condition of Lean tier_law (L >= 1, or every batch non-empty) in the '
            'statement, not only in the proof', 'moderate', 'main, Proposition 6 (prop:tier)',
            'The statement says that with L = 0 the round trips are all batches and derives rt(L) - rt(L+1) = profile(L) for every '
            'L; with an empty batch at L = 0 the left side counts a batch that needs no round trip.',
            'Tiers.lean:177 tier_law (h : 1 ≤ L ∨ ∀ b ∈ runTrace σ store fuel s, b ≠ [])', 'move the condition into the statement')
    # Theorem 6 (binding): position rule, quorum, distinct witnesses
    s = stmt('thm:binding')
    nsv = lean_stmt(srcs, 'EpochCrypto', 'no_split_view')
    A.check('B-thm6-position-quorum', 'e-e_0' in s.replace(' ', '') and '2t' in s and 'hq : W.trusted.length + f < 2 * t' in nsv,
            'Theorem 6 carries the position rule and |trusted| + f < 2t (Lean no_split_view)', 'major', 'main, Theorem 6')
    A.check('B-thm6-distinct', bool(re.search(r'distinct', s)),
            'Theorem 6 counts distinct trusted witnesses (Lean: a quorum is a Nodup list of witness identities); the verifiers '
            'must identify a witness by its key', 'moderate', 'main, Theorem 6 (thm:binding)',
            'Lean PepAccepts.quorum asks for t DISTINCT trusted witnesses.  The verifiers of v2.0 / v2.1 count distinct (name, key) '
            'entries, so one key listed under two names counts twice (U7: v2.1 accepts a bundle cosigned by that single key '
            'under threshold two).  Rule 2.2-a of WIRE v2.2 refuses such anchors.', 'EpochCrypto.lean:851 PepAccepts; '
            'results/u7_v22_verification.json C_quorum', 'say "distinct" and refer to rule 2.2-a')

    # ---------------------------------------------------------------- C. counts
    numbered = [e for e in AC.environments(main_tex, ('lemma', 'proposition', 'corollary', 'theorem'))]
    n_num = len(numbered)
    mm = re.search(r'All (\d+) main results', AC.strip_tex(main_tex))
    claimed = int(mm.group(1)) if mm else None
    explained = bool(re.search(r'(\d+) numbered results', AC.strip_tex(main_tex))) or claimed == n_num
    A.check('C-main-results-count', claimed is not None and explained,
            'the number of "main results" said to be mechanized matches the numbered results of the paper, or the text says '
            'which unnumbered statements complete the count', 'moderate', 'main, abstract, contributions (vi), Section 7',
            f'the paper has {n_num} numbered results (lemmas, propositions, corollaries, theorems) and claims {claimed} main '
            'results; the Lean catalogue counts two corollaries of the padding theorem that the paper states in running text.',
            'catalogue: 24 main groups', 'number the two corollaries or explain the count')
    A.info('numbered_results', n_num)
    th_claim = re.search(r'([\d,]+) theorems and ([\d,]+) definitions in (\d+) modules of ([\d,]+) lines', AC.strip_tex(main_tex))
    if th_claim:
        th, df, mods, lines = (int(x.replace(',', '')) for x in th_claim.groups())
    else:
        th = df = mods = lines = None
    A.check('C-theorem-count', th == rb['theorem_declarations'] == rb['complete_audit_theorems'],
            'the theorem count of the paper equals the complete inventory and kernel audit of the development',
            'moderate', 'main Section 7; ESM S2, Tables S1-S2',
            f'paper: {th}; complete inventory: {rb["theorem_declarations"]}; U5 inventory regex: {rb["theorem_declarations_u5_regex"]}; '
            f'theorems missing from the U5 audit: {[x["name"] for x in rb["theorems_missing_from_u5_audit"]]}',
            'results/u7_lean_rebuild.json (lake build of a byte-exact copy; #print axioms for every declaration)',
            'report the complete count and the complete axiom table')
    A.check('C-defs-modules-lines', df == rb['definition_declarations'] and mods == len(rb['modules']) and lines == rb['module_lines'],
            'definitions, modules and lines of the paper equal the rebuild', 'minor', 'main Section 7', f'{df}, {mods}, {lines}')
    ax_claim = re.search(r'([\d,]+) theorems use none', AC.strip_tex(main_tex))
    A.check('C-axiom-free', ax_claim and int(ax_claim.group(1).replace(',', '')) == rb['axiom_sets_complete'].get('{}', -1),
            'the number of axiom-free theorems equals the complete kernel audit', 'minor', 'main Section 7')
    # ESM Table S1 / S2 against the complete audit
    mods_tab = dict(re.findall(r'\\texttt\{CertHier\.(\w+)\} & [\d,]+ & ([\d,]+) \\\\', esm_tex))
    want = {m['module'].split('.')[-1]: m['theorems'] for m in rb['modules']}
    A.check('C-esm-table-modules', {k: int(v.replace(',', '')) for k, v in mods_tab.items()} == want,
            'ESM Table S1 (theorems per module) equals the complete inventory', 'moderate', 'ESM Table S1',
            f'differences: {[(k, mods_tab.get(k), want[k]) for k in want if int(mods_tab.get(k, "-1").replace(",", "")) != want[k]]}')
    ax_tab = re.findall(r'\\texttt\{\\\{([^}]*)\\\}\} & ([\d,]+)', esm_tex)
    got = {'{' + ', '.join(sorted(x.strip() for x in a.split(',') if x.strip())) + '}': int(c.replace(',', '')) for a, c in ax_tab}
    A.check('C-esm-table-axioms', got == rb['axiom_sets_complete'],
            'ESM Table S2 (axiom sets) equals the complete kernel audit', 'moderate', 'ESM Table S2', f'paper {got} vs audit {rb["axiom_sets_complete"]}')

    # ---------------------------------------------------------------- D. scope
    nm = main_tex[main_tex.find('What is not mechanized'):][:2500]
    A.check('D-scope-EC-equivalence', bool(re.search(r'two descriptions|E\\?\(C\\?\)[^.]*equivalen|equivalence of the two', nm)),
            'Section 7 lists, among what is not mechanized, the equivalence of the two descriptions of E(C) that Definition 4 '
            'asserts ("equivalently"): Lean takes the second as the definition (catalogue, not mechanised item 7; ESM Table S6)',
            'minor', 'main, Definition 4 and Section 7', '', 'U5_LEAN_CATALOG_EN.md section 5 item 7', 'add it to the list')
    a_txt = AC.strip_tex(main_tex[main_tex.find('\\begin{abstract}'):main_tex.find('\\end{abstract}')])
    A.check('D-abstract-scope', bool(re.search(r'cited|on paper|except|outside', a_txt)) or not re.search(r'All \d+ main results are mechanized', a_txt),
            'the abstract does not claim more mechanization than the scope table grants (cited hardness, a paper step in Lemma 6, '
            'the entropy step of Theorem 5, the flat layout of Theorem 3(b))', 'moderate', 'abstract',
            a_txt[a_txt.find('Lean') - 60:a_txt.find('Lean') + 80] if 'Lean' in a_txt else '', 'Table 4 scope column', 'qualify the sentence')
    s1 = esm_tex[esm_tex.find('\\emph{Values.}'):][:2600]
    A.check('D-esm-lemma6-bits', not re.search(r'plus \$\\log_2 m\$', s1),
            'ESM S1 bounds the bit size of the re-chosen values correctly: a string c.0x00^i grows by i bytes, not by log2 m bits',
            'minor', 'ESM S1, proof of Lemma 6 (values)', 'The proof says "every new value has bit size bounded by the size of the cut '
            'plus log2 m"; for strings the i-th value above c is c followed by i zero bytes, 8i bits longer (still polynomial).',
            '', 'state 8m bits for strings, log2 m + 1 for integers and dates')
    return A.write({'numbered_results': n_num, 'lean_names_cited': len(names)})


if __name__ == '__main__':
    main()
