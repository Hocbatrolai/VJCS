import sys; sys.dont_write_bytecode = True
r"""U5 catalogue: which Lean theorem carries which result of the paper.

ENTRIES is the hand-written map (result of the paper -> Lean theorem names, with the exact
scope of the mechanised statement).  File, line and axiom set of every theorem are filled
in by the test suite from the sources and from the kernel audit; nothing here is a number.

GROUP maps every entry to one of the 26 results of the paper (Lemma 1 has four entries,
Theorem 4 four, Theorem 7 three, Theorem 3 five); a result is `complete` when every entry of its
group is.  Two of the 26 groups (the table of values, the IAM counterexample) are not main
results of the paper; the other 24 are (U5c: Theorem 3, Lemma 4, Proposition 9, Theorem 2,
Corollaries 3 and 4, the epoch proposition and the end-to-end binding join the 16 of U5/U5b).
"""

ENTRIES = [
    {'id': 'M1-values', 'module': 1, 'paper': 'Section 1.1; WIRE_SPEC section 4 (14 slot states)',
     'statement': 'The six values, psi, swap, the strong Kleene connectives, Table 4, Tables 6-7, the typed F5 step; the '
                  'slot domain has exactly 14 states numbered 0-13 as in the wire format.',
     'theorems': ['St.card', 'St.code_lt', 'St.ofCode_code', 'St.code_injective', 'f5_spec', 'table7_NA', 'deMorgan3'],
     'scope': 'complete'},
    {'id': 'M1-lemma1-monoid', 'module': 1, 'paper': 'Lemma 1, (F1)-(F3); Table 1',
     'statement': 'For all ten families: associativity on the whole 14-state domain, two-sided unit on the state space, '
                  'closure, gamma(F, NA) = unit, gamma independent of the target for nine families; join of deny-overrides '
                  'is the least upper bound of its order.',
     'theorems': ['lemma1_monoid', 'op_assoc', 'op_unit_left', 'op_unit_right', 'carrier_op', 'carrier_gamma', 'gamma_F_NA',
                  'gamma_ignores_target', 'joinDO_is_lub', 'op_comm'],
     'scope': 'complete'},
    {'id': 'M1-lemma1-absorbing', 'module': 1, 'paper': 'Lemma 1, absorbing states; Definition 2 (NA-strict)',
     'statement': 'absorbing a s holds exactly when s is in the state space and s + x = s for every state x; eight families '
                  'are NA-strict, DUP and PUD are not.',
     'theorems': ['absorbing_iff', 'absorbing_op', 'absorbing_op_left', 'naStrict_iff', 'final_unit_DUP', 'final_unit_PUD'],
     'scope': 'complete'},
    {'id': 'M1-rebracket', 'module': 1, 'paper': 'Lemma 1 / Section 1.4, split-page re-bracketing invariance',
     'statement': 'Any nested layout of split pages (binary, k-ary, unbalanced) over a sequence of children folds to the '
                  'state of the flat sequence; the same on the page index itself, and the value of a vertex is the XACML '
                  'value over its children whatever the layout.',
     'theorems': ['Lay.rebracket', 'Lays.rebracket', 'Lay.layout_irrelevant', 'foldSt_append', 'Slots.csts_members',
                  'Page.value_layout_free'],
     'scope': 'complete (every layout, not only fan-out k)'},
    {'id': 'M1-appendixC', 'module': 1, 'paper': 'Lemma 1, agreement with XACML 3.0 Appendix C (C.2-C.13)',
     'statement': 'For child sequences of EVERY length: the six XACML 3.0 folds equal the sequential pseudo-code value for '
                  'value; the four legacy folds equal it on the reported decision (their pseudo-code has one Indeterminate).',
     'theorems': ['lemma1_appendixC', 'comb_DO_eq_C2', 'comb_PO_eq_C4', 'comb_DUP_eq_C6', 'comb_PUD_eq_C7', 'comb_FA_eq_C8',
                  'comb_OOA_eq_C9', 'comb_LDO_R_eq_C10', 'comb_LPO_R_eq_C12', 'comb_LDO_P_eq_C10', 'comb_LPO_P_eq_C12'],
     'scope': 'complete; U1 checked lengths up to four'},
    {'id': 'M2-lemma2', 'module': 2, 'paper': 'Lemma 2 (own constraints)',
     'statement': 'If the known bags violate a constraint of Con_own(target) the abstract value set of the target is {F}; on '
                  'a request the target is F, the value NA and the contribution the unit of any parent fold.',
     'theorems': ['conOwn_sound', 'lemma2_target', 'lemma2_rule', 'lemma2_policy'],
     'scope': 'complete (Con_own as the compiler extracts it: one level of and / or)'},
    {'id': 'M2-lemma3', 'module': 2, 'paper': 'Lemma 3 (header invariants a, b, c)',
     'statement': 'For a canonical header in mode (i) or (ii): the static mask contains the contribution on every request; '
                  'own non-empty implies unit in mask; lift non-empty implies lm within mask and lm non-empty.',
     'theorems': ['lemma3', 'slotValid_of_canon', 'Page.canon_valid', 'Index.canon_valid', 'Index.build_canon'],
     'scope': 'complete'},
    {'id': 'M2-lemma5', 'module': 2, 'paper': 'Lemma 5 (NA-strictness), items 1-5',
     'statement': 'Under a violated constraint of Con_lift(v): every slot contributes the unit and c0 = phi(1); the value is '
                  'T7(target, F5(c0)); NA-strict: value NA, unit to every parent other than OOA, N / E / 1:NA to an OOA parent '
                  'by the target; DUP / PUD: c0 = D / P with the four target cases; the contribution lies in LM_p(v) for '
                  'every parent fold p (all 10 x 10 pairs and the root).',
     'theorems': ['lemma5', 'slot_unit_of_cc', 'Slots.sets_unit', 'Slots.csts_unit', 'liftedMask_strict',
                  'contrib_sub_liftedMask'],
     'scope': 'complete'},
    {'id': 'M2-cor51', 'module': 2, 'paper': 'Corollary 5.1 (the trap)',
     'statement': 'On a single DUP vertex and on a single PUD vertex the naive rule accepts NotApplicable with zero pages '
                  'while the standard value is Deny / Permit; repair (ii) certifies the standard value on the same cut.',
     'theorems': ['corollary5_1', 'Trap.dup_standard', 'Trap.dup_naive', 'Trap.dup_i', 'Trap.dup_ii', 'Trap.pud_naive',
                  'Trap.golden_naive', 'Trap.golden_ii'],
     'scope': 'complete (closed computations checked by the kernel)'},
    {'id': 'M2-boundary', 'module': 2, 'paper': 'U2, 0.1-A: AWS IAM identity + permissions boundary',
     'statement': 'On DO[DUP[DO[identity]], DUP[DO[boundary]]] the naive rule seals the boundary layer to NA and certifies '
                  'Permit for a request the standard denies; repair (ii) returns exactly {Deny} on the same cut.',
     'theorems': ['boundary_false_permit', 'Boundary.standard', 'Boundary.naive_false_permit', 'Boundary.repair_i',
                  'Boundary.repair_ii'],
     'scope': 'complete (closed computations checked by the kernel)'},
    {'id': 'M2-prop52', 'module': 2, 'paper': 'Proposition 5.2 (repair (ii) refines repair (i))',
     'statement': 'For every page tree, split layout and cut: V(ii)(C) is contained in V(i)(C); every (i)-certificate is a '
                  '(ii)-certificate.',
     'theorems': ['proposition5_2', 'proposition5_2_certificates', 'Page.canonize_refines', 'slotSet_refines'],
     'scope': 'complete'},
    {'id': 'M2-prop6', 'module': 2, 'paper': 'Proposition 6 (Collapse), items 1-3 and the counterexample of item 2',
     'statement': 'comb_DUP = kappa_P o comb_PO and comb_PUD = kappa_D o comb_DO for every sequence; (1) abstract combined '
                  'values transfer, the converse fails; (2) fixed target and PO state fix the DUP value up to F5, and a cut '
                  'that certifies PO without fixing the target need not certify DUP; (3) totality and the zero-page root.',
     'theorems': ['collapse_DUP', 'collapse_PUD', 'proposition6_1', 'proposition6_1_transfer', 'proposition6_1_converse_fails',
                  'proposition6_2', 'proposition6_2_counterexample', 'proposition6_2_IP', 'proposition6_3',
                  'mask_singleton_certifies'],
     'scope': 'complete'},
    {'id': 'M2-cor61', 'module': 2, 'paper': 'Corollary 6.1 (AWS IAM / Cedar = DUP o DO)',
     'statement': 'For every number of statements valued in {NA, P, D} the IAM decision procedure is DUP[DO[...]]; the same '
                  'for Cedar with an erroring policy contributing NA.',
     'theorems': ['corollary6_1_iam', 'corollary6_1_cedar', 'deny_by_default_not_strict'],
     'scope': 'complete as a statement about the documented decision procedures (a modelling claim, as in U1)'},
    {'id': 'M2-U21', 'module': 2, 'paper': 'Lemma U2.1 (closure-bag encoding, token-cap coarsening)',
     'statement': 'For any relation with a closure bag: some pattern of S lies below x iff the bag of x meets S; a coarser '
                  'pattern set is a sound (weaker) header constraint. Instances: prefix order (IAM wildcards, PX tokens) '
                  'and ancestors of a finite hierarchy (Cedar in).',
     'theorems': ['closure_bag_encoding', 'closure_bag_coarsening', 'closure_constraint', 'coarsening_sound',
                  'iam_wildcard_encoding', 'iam_wildcard_coarsening', 'px_encoding', 'cedar_in_encoding',
                  'cedar_in_coarsening', 'mem_prefixes', 'mem_ancBag'],
     'scope': 'complete; needs transitivity only (a preorder), reflexivity for the constraint reading'},
    {'id': 'M3-thm1', 'module': 3, 'paper': 'Theorem 1 (two-step cut soundness)',
     'statement': 'For every index with valid headers, request r and cut C for r: the standard value lies in E(C), and E(C) '
                  'is contained in V(C); an accepted certificate carries the standard decision. Instantiated for canonical '
                  'indexes and for the index built by the Lean header compiler (modes (i), (ii), ten families, any layout).',
     'theorems': ['theorem1', 'certificate_sound', 'theorem1_canonical', 'theorem1_compiled', 'Page.contrib_mono',
                  'Page.contrib_full', 'slotSet_mono', 'E_decided'],
     'scope': 'complete; E(C) is taken in its second description (union of V(C[rho]))'},
    {'id': 'M3-prop8', 'module': 3, 'paper': 'Proposition 8 (monotonicity; greedy minimality of CERT*)',
     'statement': 'C within C2 implies V(C2) within V(C); one pass of greedy deletion over an accepted certificate, in any '
                  'order, returns an accepted certificate contained in every accepted sub-certificate of it.',
     'theorems': ['Index.V_mono', 'greedy_minimal', 'certStar_minimal', 'accepts_mono', 'greedy_invariant'],
     'scope': 'complete for the decision test (as in the paper, not for the obligation test)'},
    {'id': 'M3-thm4', 'module': 3, 'paper': 'Theorem 4 (bag-free exactness)',
     'statement': 'Structural half: every element of V(C) is a value of every world that meets a demand list drawn from the '
                  'occurrences of C (Definition 3), each occurrence used once. Hence joint realisability gives E(C) = V(C). '
                  'The three conditions of Definition 4 give realisability: (B3) Free with private witnesses, (B2) Single '
                  'and the constraints-only case key by key, and (B1) Pair for the two keys of a two-key atom together '
                  '(different keys, both unread, no other occurrence of either).',
     'theorems': ['theorem4', 'theorem4_exact_stop', 'theorem4_core', 'theorem4_stop', 'Index.extract', 'Page.extract',
                  'jr_of_bagFree', 'jr_of_keys_pairs', 'PairOK.unique', 'PairOK.occ_eq', 'jr_of_keys', 'keyJR_free',
                  'keyJR_single_atom', 'keyJR_single_asg', 'bagFreeCut_of_oneKey', 'theorem4_example_B1',
                  'theorem4_example_B3'],
     'scope': 'complete: (B1) Pair, (B2) Single and (B3) Free. The hypothesis on the value domain is Rich1 / Rich2 (every '
              'static value of a test is attained), stronger than Assumption R (see M3-thm4-gap); M3-thm4-rich says when '
              'the syntax of the atom gives it'},
    {'id': 'M3-thm4-rich', 'module': 3, 'paper': 'Theorem 4, syntactic conditions for attainable tests (U5b)',
     'statement': 'Rich1 holds for every one-key comparison (eq, lt, gt, le, ge; constant on either side) with an integer '
                  'constant, for is_in, for boolean-one-and-only, for an equality match, and for a membership test exactly '
                  'when its set is not empty; string-less-than(x, s) is rich exactly when s is not the least string. Rich2 '
                  'holds for every two-key atom, with witness bags drawn from any two comparable distinct values.',
     'theorems': ['rich1_int_cmp', 'rich1_str_lt_iff', 'rich1_str_lt_nonempty', 'not_rich1_str_lt_empty', 'rich1_member_iff',
                  'rich1_member', 'rich1_isIn', 'rich1_bool1', 'rich1_match', 'rich1_cmp1', 'rich_eq_match',
                  'rich2_any_of_any', 'rich2_any_of_any_on', 'int_cmp_witness', 'fn_pass_fail'],
     'scope': 'complete'},
    {'id': 'M3-thm4-pair-gap', 'module': 3, 'paper': 'Theorem 4, (B1) needs both keys unread (new, U5b)',
     'statement': 'There is a cut of a compiled index whose only occurrence is a two-key atom with different keys and '
                  'attainable values, the only occurrence of its one unread key (the cut is key-read-once), the other key '
                  'being read, with E(C) different from V(C). Key-read-once does not imply (B1) or (B2).',
     'theorems': ['theorem4_pair_needs_both_keys_unread', 'PairExample.halfNotE', 'PairExample.halfV', 'PairExample.halfOccs',
                  'PairExample.halfValue'],
     'scope': 'complete (closed computations checked by the kernel); confirmed on the Python reference '
              '(results/u5b_four_way.json, pair)'},
    {'id': 'M3-thm4-gap', 'module': 3, 'paper': 'Theorem 4, hidden precondition (new)',
     'statement': 'There is a cut of a compiled index whose only occurrence is a one-key atom (condition (B2), and '
                  'key-read-once) with E(C) different from V(C): the test has no passing value.',
     'theorems': ['theorem4_needs_satisfiable_tests', 'ExactCex.notE', 'ExactCex.V', 'ExactCex.notRich'],
     'scope': 'complete; confirmed on the Python reference with the XACML test string-less-than(x, "")'},
    {'id': 'M4-thm7', 'module': 4, 'paper': 'Theorem 7 (obligation-complete certificates), items 1-4',
     'statement': '(1) if Ob(C, d) returns L on a cut with V(C) = {d}, then W(root) = L on every request that agrees with the '
                  'known keys, for first / all / fc; (2) on the full cut the procedure returns; (3) a slot with ob_d = 0 '
                  'returns the empty list without being opened; (4) a vertex of value d has no failing assignment, and an '
                  'unread fallible assignment keeps psi(d) among the abstract values.',
     'theorems': ['theorem7', 'theorem7_sound', 'theorem7_compiled', 'obProc_sound', 'walkUnits_sound', 'unit_not_maybe',
                  'unit_sure', 'theorem7_complete', 'theorem7_complete_index', 'theorem7_pruning', 'theorem7_f5',
                  'theorem7_f5_unread'],
     'scope': 'complete under two explicit conditions on the signed store: exact hasOb bits, rule-combining vertices over '
              'rules. Stated for WIRE v2.1, where a first-applicable vertex is ordered by definition: nothing is asked of '
              'the ordered flag (see M4-thm7-v21)'},
    {'id': 'M4-thm7-v21', 'module': 4, 'paper': "Theorems 7 and 7' under WIRE v2.1: the first-applicable patch (U5b)",
     'statement': 'Layer 2 (the walk treats a first-applicable vertex as ordered) gives Theorems 7 and 7-prime with no '
                  'hypothesis on the flag; layer 1 (a disclosed first-applicable page without the flag is rejected) gives '
                  'the same for the unchanged walk of v2.0; where layer 1 passes the two walks return the same result; on '
                  'a store whose first-applicable pages carry the flag, page test, walk and W are those of v2.0.',
     'theorems': ['theorem7_v21', "theorem7'_v21", 'theorem7_v21_page_test', 'v21_no_regression', 'Index.obligations20_eq',
                  'obProc20_eq', 'theorem7_v20', 'Page.W20_eq', 'kindOf20_eq', 'Page.faCheck_of_faOrd', 'Slots.units_faCheck',
                  'walkUnits_congr'],
     'scope': 'complete'},
    {'id': 'M4-thm7-v20-gap', 'module': 4, 'paper': 'Theorem 7 of WIRE v2.0 needs the ordered flag (finding A of U5, now a theorem)',
     'statement': 'On a compiled five-rule first-applicable store without the flag, with every other hypothesis of Theorem 7 '
                  'met and a cut that certifies Deny, the walk of v2.0 under `all` returns two instances; W as v2.0 reads the '
                  'page has three and W of the policy has one. The page test of v2.1 rejects the cut and the walk of v2.1 '
                  'returns W of the policy.',
     'theorems': ['theorem7_v20_needs_ordered_FA', 'FAExploit.walk20', 'FAExploit.walk20L', 'FAExploit.w20', 'FAExploit.w21',
                  'FAExploit.pageTest', 'FAExploit.walk21', 'FAExploit.walk20_flag', 'FAExploit.ready', 'FAExploit.V'],
     'scope': 'complete (closed computations checked by the kernel); the same store passes the Python, Java and Rust '
              'verifiers of v2.0 and is rejected by the four verifiers of v2.1 (results/u5b_four_way.json)'},
    {'id': 'M4-thm7L', 'module': 4, 'paper': "Theorem 7' (rule L, U3)",
     'statement': 'The procedure with the suffix look-ahead is sound for the three semantics, and it accepts every cut the '
                  'U1 procedure accepts, with the same list.',
     'theorems': ["theorem7'", 'ruleL_extends', 'scan_sound', 'obProc_ruleL', 'walkUnits_ruleL'],
     'scope': 'complete'},
    {'id': 'M4-tier', 'module': 4, 'paper': 'U4, 0.1-D and section 11: tier-identity law',
     'statement': 'With a collision-free hash check, verified cache and network lead a strategy through the same batches; '
                  'the run with L levels at hand needs one round trip per batch whose deepest page is at level >= L; '
                  'rt(L) - rt(L+1) = profile(L); rt is non-increasing and 0 when every level is at hand.',
     'theorems': ['tier_law', 'tier_law_profile', 'runTrace_source_invariant', 'tier_trace_invariant', 'runTier_eq',
                  'tier_monotone', 'tier_all_local', 'countGe_succ'],
     'scope': 'complete for a deterministic batch strategy modelled as a state machine'},
    {'id': 'M4-hyb', 'module': 4, 'paper': 'U4, 0.1-F: hybrid strategy HYB',
     'statement': 'Whatever HYB returns, from the local levels or from the one-shot certificate, is the standard decision; it '
                  'agrees with the one-shot strategy, needs at most one round trip, zero exactly when the local levels '
                  'certify, and a local decision is stable under every larger cut.',
     'theorems': ['hyb_sound', 'hyb_eq_oneShot', 'hyb_local_stable', 'hyb_zero_iff'],
     'scope': 'complete'},
    # ------------------------------------------------------------------ U5c: CertHier.Complexity
    {'id': 'M5-lemma4', 'module': 5, 'paper': 'Lemma 4 (small worlds)',
     'statement': 'On an index built in mode (i) or (ii), every world rho of a cut has a companion that agrees with the '
                  'known keys, keeps a sub-bag of every bag, gives every unread key k at most 2 n_k + 2 elements (n_k the '
                  'occurrences of k in the cut, Definition 3) and has the same abstract value set on the cut; hence every '
                  'value of E(C) is the value of such a small world. The proof is a congruence theorem: V(C[rho]) depends on '
                  'rho only through the known keys and the values of the occurrences.',
     'theorems': ['lemma4_small_worlds', 'lemma4', 'E_iff_small', 'Index.V_congr', 'Page.congr_occ', 'slot_congr',
                  'Occ.same_small', 'smallWorld_length', 'wit_flatMap_length', 'bagSim_shrink'],
     'scope': 'complete for the number of elements of every bag; that the values themselves can be re-chosen among the '
              'constants of the cut and a few fresh values (polynomial bit size) is not mechanised'},
    {'id': 'M5-thm3a', 'module': 5, 'paper': 'Theorem 3(a), EXACT-STOP: the two reductions from CNF-SAT',
     'statement': 'For every CNF formula: on the index the compiler builds for FA[ rule Permit with condition phi ; rule Deny ] '
                  'and on the cut that opens every page and reads no key, E(C) = {Deny} iff phi is unsatisfiable; the same '
                  'for the condition-free tree DO -> PO -> FA of depth three when no clause is empty.',
     'theorems': ['theorem3a', 'theorem3a_sat', 'cnfIndex_value', 'cnfFm_eval', 'E_allOpen', 'theorem3a_tree',
                  'cnfTreeIndex_value', 'clausePol_value', 'litPol_value'],
     'scope': 'complete (two-way correctness of both reductions on the compiled index; membership in coNP from Lemma 4); '
              'the NP-completeness of SAT and of SAT with at most three occurrences per variable (Tovey 1984) is cited'},
    {'id': 'M5-thm3a-gap', 'module': 5, 'paper': 'Theorem 3(a), the tree form needs non-empty clauses (new, U5c)',
     'statement': 'The formula with one empty clause is unsatisfiable, yet its condition-free tree has the value '
                  'NotApplicable on every world (an empty PO set is NA and DO ignores NA): E(C) = {NA}, not {Deny}.',
     'theorems': ['theorem3a_tree_needs_nonempty_clauses', 'combV_PO_pd', 'combV_DO_pd'],
     'scope': 'complete (closed computation checked by the kernel); confirmed on the U1 gadget: E(C) = {NA}, {D, P}, {D, P} '
              'for three unsatisfiable formulas with an empty clause (results/u5c_probe_findings.json)'},
    {'id': 'M5-thm3b', 'module': 5, 'paper': 'Theorem 3(b), MIN-CERT: the reduction from VERTEX COVER, and the APX arithmetic',
     'statement': 'For every graph and every K: some certificate of at most N_idx + K elements (N_idx = m + 1 opened index '
                  'pages in the flat layout) is accepted for Permit on the request {z}, ..., {z} iff the graph has a vertex '
                  'cover of at most K vertices; on graphs of maximum degree 3 every cover has at least |E| / 3 vertices, and a '
                  'certificate within (1 + E/D) of the optimum reads at most (1 + 7E/D) tau + E/D keys.',
     'theorems': ['theorem3b', 'vc_claim', 'vcIndex_value', 'vcIndex_V', 'edge_D', 'edge_contrib_NA', 'foldSets_DO_D',
                  'cubic_cover_bound', 'cover_edges_le', 'apx_transfer', 'vc_flat_pages'],
     'scope': 'complete for the flat layout and the condition form; the split layouts of a fixed fan-out and the variant with '
              'the tests in the target are paper proofs, tested in U1 (T07) and here against u1_search.optimal_cut; the '
              'APX-hardness of VERTEX COVER on cubic graphs (Alimonti and Kann 2000) is cited'},
    {'id': 'M5-thm3bstar', 'module': 5, 'paper': 'Theorem 3(b*), SEMANTIC-MIN-CERT: the reduction from the exists-forall DNF',
     'statement': 'For every well-formed exists-forall DNF formula and every request with p_i = n_i = {t}: some certificate of '
                  'at most n + 2 elements has E(C) = {Permit} on the index of FA[ rule Permit with condition G and Psi ; rule '
                  'Deny ] iff the formula is true; the request built from a term without a complementary pair of y-literals is '
                  'permitted, and a formula without such a term is false.',
     'theorems': ['theorem3bStar', 'qIndex_value', 'qV_world', 'q_D_of_sealed', 'QBF2.req_value', 'QBF2.req_pairs',
                  'QBF2.not_holds_of_inconsistent', 'QBF2.cond_eval', 'QBF2.lits_of_bags', 'nodup_subset_length_le'],
     'scope': 'complete (two-way, on Index.E, the guard G and the budget n + 2 included); membership in Sigma_2^P from Lemma 4; '
              'the Sigma_2^P-completeness of exists-forall 3DNF is cited'},
    {'id': 'M5-thm3c', 'module': 5, 'paper': 'Theorem 3(c), the tree programme for a fixed key set',
     'statement': 'The bottom-up programme with dominance pruning (as u1_search._dp) returns k exactly when k is the fewest '
                  'opened index pages of a cut that certifies d under the knowledge K, and returns nothing exactly when no '
                  'such cut exists, on every valid index with distinct page numbers.',
     'theorems': ['theorem3c', 'theorem3c_none', 'Page.opts_sound', 'Slots.opts_sound', 'Page.opts_complete',
                  'Slots.opts_complete', 'prune_sound', 'prune_complete', 'option_achieves', 'option_dominates',
                  'Page.contrib_o_congr'],
     'scope': 'complete for the optimality of the programme; its running time (at most 2^|S| sets per page) and the 2^f poly '
              'corollary for MIN-CERT are paper arguments, the corollary tested against u1_search (1,062 checks)'},
    {'id': 'M5-prop9', 'module': 5, 'paper': 'Proposition 9 (the lower bound and its two parts)',
     'statement': 'Every certificate (O, Q) of d satisfies |O| >= lb_idx, the optimum of Theorem 3(c) with every key read, and '
                  'its keys, with the request attributes, fix the decision over every completion of the other keys; hence '
                  '|Q| >= lb_sup and |O| + |Q| >= lb_idx + lb_sup.',
     'theorems': ['proposition9', 'proposition9_bound', 'knowQ_agrees'],
     'scope': 'complete (lb_sup as any lower bound on the sizes of the key sets that fix the decision)'},
    # ------------------------------------------------------------------ U5c: CertHier.Padding
    {'id': 'M6-thm2', 'module': 6, 'paper': 'Theorem 2 (sensitivity-typed power-of-b padding)',
     'statement': 'For b >= 2 the padded count B_b(s) is the least power of b not below s; for certificates of at most b^K '
                  'pages it takes exactly K + 1 values, each attained; with a cap N it takes at most ceil(log_b N) + 1 values '
                  'and n <= B_N(n) <= B(n) < 2 max(1, n) for b = 2; the padded frame of WIRE_SPEC section 11 (fixed-width '
                  'header, pages of at most B_max bytes) has one of K + 1 lengths, the same length for the same padded count; '
                  'over q queries the transcript is one of (K + 1)^q words.',
     'theorems': ['theorem2_support', 'theorem2_capped', 'theorem2_i', 'theorem2_bytes', 'theorem2_queries', 'padCount_mem',
                  'padCount_pow', 'le_padCount', 'clog_spec', 'cert_fits', 'frameLen_eq_of_padCount_eq', 'words_length'],
     'scope': 'complete for the support (at most m values); the step to I(H; B | V) <= log2 m bits is the Hartley bound of '
              'information theory, cited'},
    {'id': 'M6-thm2-gap', 'module': 6, 'paper': 'Theorem 2, a header of varying width breaks the bound (the lesson of U3, 0.1-M)',
     'statement': 'With b = 2, certificates of 9 and 10 pages share the padded count 16, yet a decimal page-count field gives '
                  'their frames different lengths; up to 128 pages the fixed-width frame has 8 lengths and the decimal one 10, '
                  'more than K + 2 = 9.',
     'theorems': ['decimal_header_leaks', 'decimal_header_classes'],
     'scope': 'complete (closed computations checked by the kernel)'},
    {'id': 'M6-cor3', 'module': 6, 'paper': 'Corollary 3 (paced queries)',
     'statement': 'A paced emitter releases the answer at t_req + Delta whenever the computation takes at most Delta, whatever '
                  'the hidden state; the client-side release instant t0 + B Delta + delta takes at most K + 1 values, and at '
                  'most (K + 1)(J_max + 1) with up to J_max skipped grid points.',
     'theorems': ['cor3_paced', 'cor3_invariant', 'cor3_release'],
     'scope': 'complete for the support; the data-processing inequality I(H; T | V) <= I(H; B | V) is cited'},
    {'id': 'M6-cor4', 'module': 6, 'paper': 'Corollary 4 (the overhead of power-of-b padding)',
     'statement': 'For b >= 2 and s >= 1: s <= B_b(s) <= b (s - 1) + 1 < b s, and B_b(s) <= b (s - 1) for s >= 2; for b = 2, '
                  's <= B(s) <= 2s - 1 < 2s.',
     'theorems': ['cor4_overhead', 'cor4_sharp', 'cor4_two'],
     'scope': 'complete; the expected overhead (b - 1) / ln b for a uniform fractional part of log_b n is real analysis, '
              'not mechanised'},
    # ------------------------------------------------------------------ U5c: CertHier.EpochCrypto
    {'id': 'M7-epoch', 'module': 7, 'paper': 'Proposition on epochs: maintenance, dirty region, schedule invariance',
     'statement': 'On the canonical k-ary trie of depth D of a store, incremental maintenance of a batch of changed keys gives '
                  'at every node, the root included, the hash of the full rebuild; maintained epoch after epoch it ends at '
                  'the full rebuild of the final store whatever the grouping of the events into epochs; the nodes hashed again '
                  'are among Delta D + 1 (the root and the D nodes on each changed path), exactly Delta D + 1 when the changed '
                  'keys start with different digits; a store of fact sets does not depend on the order of the events.',
     'theorems': ['incHash_correct', 'maintain_correct', 'epoch_schedule_invariant', 'factStore_order_free', 'dirty_bound',
                  'dirty_count', 'dirty_tight', 'dirtyNodes_length', 'dirty_mem', 'trieHash_congr', 'foldl_perm'],
     'scope': 'complete for a canonical trie of fixed depth (full k-ary, a function of the store); the sparse trie and the '
              'bitemporal intervals of U2 enter as leaf values'},
    {'id': 'M7-crypto', 'module': 7, 'paper': 'Proposition on end-to-end cryptographic binding (Merkle, Ed25519, RFC 9162; A3, A4, A5)',
     'statement': 'Under symbolic collision resistance with the domain bytes 0x00-0x03, an injective page encoding and '
                  'unforgeable signatures: RFC 9162 inclusion and consistency proofs are sound and complete; a pinned '
                  'enforcement point sees an append-only log; with the leaf index of an epoch fixed by the epoch and a '
                  'witness quorum with |trusted| + f < 2t, two enforcement points never hold different manifests for one '
                  'epoch; the root hash binds the whole page index; composed with Theorem 1 and Theorem 7 under WIRE v2.1, '
                  'every accepted certificate carries the decision, obligations and advice of the store the owner signed.',
     'theorems': ['end_to_end_certified_decision', 'end_to_end_certified_obligations', 'pep_agreement', 'no_split_view',
                  'quorum_intersect', 'pep_append_only', 'consistency_sound', 'cons_sound', 'cons_complete', 'incl_sound',
                  'incl_complete', 'mth_inj', 'Page.hash_inj', 'Index.eq_of_hash', 'accepted_manifest', 'domains_disjoint',
                  'hash_node_inj'],
     'scope': 'complete under the explicit hypotheses CollisionFree, Width32, Unforgeable and an injective page encoding; '
              'the RFC 9162 trees are the recursive definitions of the RFC, and the iterative verifiers of U3 agree with '
              'them on 5,408 checks with real SHA-256 (not proved equal)'},
    {'id': 'M7-a4-gap', 'module': 7, 'paper': 'Split view needs the binding of the leaf index to the epoch (new, U5c)',
     'statement': 'A log holding two different manifests for the same epoch under one checkpoint that an honest witness '
                  'cosigns: an enforcement point that takes the leaf index from the bundle accepts either manifest, for every '
                  'hash function.',
     'theorems': ['split_view_without_binding'],
     'scope': 'complete; confirmed on the Python, Java and Rust verifiers of WIRE v2.0 and v2.1, the binaries of U3 included, '
              'with and without a pinned checkpoint (results/u5c_probe_findings.json)'},
]

GROUP = {
    'M1-values': 'Values and tables', 'M1-lemma1-monoid': 'Lemma 1', 'M1-lemma1-absorbing': 'Lemma 1', 'M1-rebracket': 'Lemma 1',
    'M1-appendixC': 'Lemma 1', 'M2-lemma2': 'Lemma 2', 'M2-lemma3': 'Lemma 3', 'M2-lemma5': 'Lemma 5',
    'M2-cor51': 'Corollary 5.1', 'M2-boundary': 'IAM permissions-boundary counterexample', 'M2-prop52': 'Proposition 5.2',
    'M2-prop6': 'Proposition 6', 'M2-cor61': 'Corollary 6.1', 'M2-U21': 'Lemma U2.1', 'M3-thm1': 'Theorem 1',
    'M3-prop8': 'Proposition 8', 'M3-thm4': 'Theorem 4', 'M3-thm4-rich': 'Theorem 4', 'M3-thm4-pair-gap': 'Theorem 4',
    'M3-thm4-gap': 'Theorem 4', 'M4-thm7': 'Theorem 7', 'M4-thm7-v21': 'Theorem 7', 'M4-thm7-v20-gap': 'Theorem 7',
    'M4-thm7L': "Theorem 7'", 'M4-tier': 'Tier-identity law', 'M4-hyb': 'HYB',
    # U5c
    'M5-lemma4': 'Lemma 4', 'M5-thm3a': 'Theorem 3', 'M5-thm3a-gap': 'Theorem 3', 'M5-thm3b': 'Theorem 3',
    'M5-thm3bstar': 'Theorem 3', 'M5-thm3c': 'Theorem 3', 'M5-prop9': 'Proposition 9', 'M6-thm2': 'Theorem 2',
    'M6-thm2-gap': 'Theorem 2', 'M6-cor3': 'Corollary 3 (paced queries)', 'M6-cor4': 'Corollary 4 (padding overhead)',
    'M7-epoch': 'Proposition on epochs', 'M7-crypto': 'End-to-end cryptographic binding',
    'M7-a4-gap': 'End-to-end cryptographic binding',
}

# The two groups that are not main results of the paper (a table and a counterexample).
NOT_MAIN = ['Values and tables', 'IAM permissions-boundary counterexample']

NOT_MECHANISED = [
    'The partial evaluation of a two-key atom with one key read: the checker keeps the static set of such an atom, so a '
    'cut with a half-read pair is sound but may be inexact (M3-thm4-pair-gap); a sharper evaluator is not modelled.',
    'Theorem 3: the hardness of the source problems (SAT and its bounded-occurrence form, Tovey 1984; VERTEX COVER on '
    'cubic graphs and its APX-hardness, Alimonti and Kann 2000; the exists-forall 3DNF, Stockmeyer and Wrathall) and the '
    'polynomial running time of the reductions are cited; 3(b) is mechanised for the flat layout with the tests in the '
    'condition (the split layouts and the in-target variant are tested, not proved); the linear running time of the tree '
    'programme and the 2^f poly corollary are paper arguments.',
    'Lemma 4 bounds the number of elements of every bag; re-choosing the values themselves among the constants of the cut '
    'and a few fresh values, which a witness of polynomial bit size also needs, is not mechanised.',
    'Information theory: the Hartley bound I(H; B | V) <= log2 m of Theorem 2, the data-processing inequality of '
    'Corollary 3, and the expected overhead (b - 1) / ln b of the overhead corollary (real analysis).',
    'Cryptography is symbolic: collision resistance (CollisionFree, with the domain bytes of WIRE_SPEC section 2), digest '
    'width, unforgeability and the injectivity of the page and manifest encodings are hypotheses; Ed25519, the C2SP '
    'checkpoint notes and the bit-level iterative algorithms of RFC 9162 sections 2.1.3.2 and 2.1.4.2 are not modelled '
    '(the iterative verifiers of U3 are compared with the recursive specification on real SHA-256).',
    'The epoch proposition is mechanised for a canonical full k-ary trie of fixed depth; the sparse trie and the '
    'bitemporal validity intervals of U2 enter only as leaf values, and the dirty region of the policy index (ancestors '
    'or self of the changed vertices) follows from the same congruence of hashes, not restated.',
    'The equivalence of the two descriptions of E(C) (worlds with sigma versus the union of V(C[rho])): the second is the '
    'definition used here.',
    'The fan-out-k layout function of the compiler: the theorems hold for every split layout, so it is not needed.',
    'The JSON reader, SHA-256 and the port of verify / exact_set / bag_free / the verdict line in U5Check: executable '
    'code, tested, not proved.',
    'The wire format itself (binary decoders, signature bytes, the bundle layout): the Lean executable reads certificates at '
    'the level of U1; the four-way check compares its verdicts with those of the wire verifiers on the same certificates. '
    'The transparency evidence is modelled at the level of hash trees (RFC 9162 inclusion and consistency, EpochCrypto) '
    'and checked in the u5c mode on the trees of u3_crypto, not on decoded bundles.',
]

KEY = ['lemma1_monoid', 'lemma1_appendixC', 'Lays.rebracket', 'lemma2_target', 'lemma3', 'lemma5', 'corollary5_1',
       'boundary_false_permit', 'proposition5_2', 'collapse_DUP', 'collapse_PUD', 'proposition6_2_counterexample',
       'corollary6_1_iam', 'closure_bag_encoding', 'coarsening_sound', 'theorem1', 'theorem1_compiled', 'certStar_minimal',
       'theorem4', 'theorem4_core', 'theorem4_needs_satisfiable_tests', 'theorem7', "theorem7'", 'ruleL_extends',
       'theorem7_complete_index', 'tier_law', 'tier_law_profile', 'hyb_sound',
       # U5b
       'jr_of_keys_pairs', 'theorem4_example_B1', 'theorem4_pair_needs_both_keys_unread', 'rich1_int_cmp', 'rich1_str_lt_iff',
       'rich1_str_lt_nonempty', 'rich2_any_of_any', 'theorem7_v21', "theorem7'_v21", 'theorem7_v21_page_test',
       'v21_no_regression', 'theorem7_v20_needs_ordered_FA',
       # U5c
       'lemma4_small_worlds', 'Index.V_congr', 'theorem3a', 'theorem3a_tree', 'theorem3a_tree_needs_nonempty_clauses',
       'theorem3b', 'cubic_cover_bound', 'apx_transfer', 'theorem3bStar', 'theorem3c', 'theorem3c_none', 'proposition9',
       'theorem2_support', 'theorem2_bytes', 'theorem2_queries', 'decimal_header_classes', 'cor3_invariant', 'cor4_overhead',
       'incHash_correct', 'maintain_correct', 'dirty_bound', 'dirty_tight', 'incl_sound', 'consistency_sound',
       'no_split_view', 'split_view_without_binding', 'end_to_end_certified_decision', 'end_to_end_certified_obligations',
       'pep_agreement', 'Page.hash_inj']
