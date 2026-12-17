# U5 — Lean 4 Catalogue (with the U5b closure and the U5c completion)

**Project.** *Certifying Access Decisions from Partial Evidence in Hierarchical and Bitemporal Policy Stores* (VJCS upgrade, milestone U5 of U7, closed by the patch milestones U5b and U5c).
**Status.** **24/24 main results** of the paper are mechanised with scope `complete`; with the table of values and the IAM counterexample, 26/26 complete (40 catalogue entries, 307 theorems listed); no entry is partial. U5c added Theorem 3 (a, b, b*, c), Lemma 4, Proposition 9, Theorem 2 with its two corollaries, the epoch proposition and the end-to-end cryptographic binding: 294 theorems in three modules, on top of the 578 of U5 and U5b.
**Scope of this file.** For every result of the paper that is mechanised: the Lean theorems that carry it, their file and line, the axioms each depends on as reported by `#print axioms`, and the exact scope of the mechanised statement. Generated 2026-12-13 23:21 by `build_report.py` from `results/u5_lean_theorems_and_parity.json`; do not edit.

---

## 1. The development at a glance

| | |
|---|---|
| Prover | Lean 4.36.0, Lake 5.0.0, Windows x86-64 |
| Libraries | `Init` only: no Mathlib, no Std, no `import Lean`; `lake-manifest.json` lists no package |
| Theorem modules | 18 files under `lean/CertHier/`, 13,871 lines |
| Theorems / definitions | 872 / 525 |
| `sorry`, `admit`, declared axioms, `unsafe`, `native_decide`, `partial` | 0 in the theorem modules (text scan with comments removed) |
| Kernel audit | `lean/CertHier/AxiomAudit.lean`: one `#print axioms` per theorem, 872 lines; no `sorryAx`; every axiom set within {propext, Quot.sound, Classical.choice}; 39 theorems use no axiom |
| Build | `lake build`, 37.3 s, no warning |
| Parity | `lake exe u5_golden_check`: 42,570 checks against `u1_golden_vectors.json` and the auxiliary vectors, 0 mismatches |
| Four-way check (U5b) | `src/u5b_four_way_check.py`: 2,422 certificates through the Lean executable and the Python, Java and Rust verifiers of WIRE v2.1, 0 disagreements |
| U5c checks | `lake exe u5_golden_check u5c`: 11,342 checks of the reductions, the tree programme, the padding rule, the RFC 9162 trees (real SHA-256) and the epoch trie against U1 and U3, 0 mismatches |
| Test suite | `test_u5_all.py`: 19/19 tests, 3,155 checks |

| Module | Lines | Theorems |
|---|---:|---:|
| `CertHier.Basic` | 138 | 14 |
| `CertHier.Algebra` | 1,049 | 93 |
| `CertHier.Model` | 647 | 40 |
| `CertHier.Index` | 273 | 4 |
| `CertHier.Soundness` | 481 | 35 |
| `CertHier.Header` | 965 | 47 |
| `CertHier.Refine` | 536 | 43 |
| `CertHier.Collapse` | 335 | 28 |
| `CertHier.Closure` | 249 | 17 |
| `CertHier.Tiers` | 349 | 18 |
| `CertHier.Obligations` | 371 | 0 |
| `CertHier.ObligationsProof` | 1,637 | 94 |
| `CertHier.WireV21` | 366 | 29 |
| `CertHier.Exactness` | 1,740 | 96 |
| `CertHier.Layout` | 261 | 20 |
| `CertHier.Padding` | 364 | 33 |
| `CertHier.Complexity` | 2,949 | 210 |
| `CertHier.EpochCrypto` | 1,161 | 51 |

Axiom sets over all theorems:

| Axiom set | Theorems |
|---|---:|
| `{Classical.choice, Quot.sound, propext}` | 479 |
| `{propext}` | 184 |
| `{Quot.sound, propext}` | 167 |
| `∅` | 39 |
| `{Quot.sound}` | 3 |

## 2. How the model is set up

* **Values and families** (`Algebra`). `V6`, `T3`, the 14-state slot domain `St` (numbered as in the wire format), ten families as `(unit, op, gamma, final)` on that domain, with `carrier` for the state space of each.
* **Requests and formulas** (`Model`). Typed values, bags, the six atom kinds with `MustBePresent`, strong Kleene formulas, partial knowledge `Known`, abstract evaluation `Fm.aset`, the Obligation-Indeterminate rule F5 in concrete (`f5On`) and abstract (`f5Choices`) form.
* **Index and cuts** (`Index`). Pages and slots are a mutual inductive type; a split page is an ordinary vertex. A cut is a marking of opened pages by page number together with a knowledge function, kept outside the tree. `Page.contrib` is rule (H4), `headerSet` rules (H1)-(H4), `Index.V` the abstract value, `Index.E` the exact value in its second description (the union of V(C[rho])).
* **Valid and canonical headers** (`Index`, `Header`). `SlotValid` is four invariants of a header; Theorem 1 needs nothing else. `HdrCanon` says that a header is the one Section 1.4 prescribes; `Page.canon_valid` derives the invariants (Lemmas 2, 3, 5). `Index.build` is the header compiler.
* **Obligations** (`Obligations`). `Page.W` is Definition 5 for `first`, `all`, `fc`; `obProc` is the checker procedure, with rule L behind a flag. Both are those of WIRE v2.1: a first-applicable vertex is walked with a stop whatever its `ordered` flag says, and `Page.faCheck` is the page test. The reading of v2.0 is kept as `kindOf20`, `Page.W20`, `obProc20`.
* **WIRE v2.1** (`WireV21`). The two layers of the first-applicable patch, their agreement, the absence of regression, and the store on which v2.0 fails.
* **Complexity** (`Complexity`, U5c). The three gadgets of Theorem 3 are page trees given to the header compiler (`Index.build .ii`); a certificate is a list of `CutElem` (opened pages, read keys) and its cost its length. `Index.V_congr` (V(C[rho]) depends on rho only through the known keys and the values of the occurrences of Definition 3) gives Lemma 4 with `smallWorld`. `optPages` is the tree programme of `u1_search._dp` with dominance pruning.
* **Padding** (`Padding`, U5c). `padCount b s = b^clog`, `padCap`, `frameLen` (fixed-width header of WIRE_SPEC section 11), `padFrame`, `pacedEmit`, `releaseT`.
* **Epochs and cryptography** (`EpochCrypto`, U5c). `trieHash` (canonical k-ary trie), `incHash` (incremental maintenance), `dirtyNodes`; a hash is a function on byte lists with the domain bytes 0x00-0x03, `CollisionFree` and `Width32` are hypotheses; `mth`, `inclPath`, `consPath` are MTH, PATH and SUBPROOF of RFC 9162, `rootFrom` and `consRec` their recursive verifiers; `WitnessNet`, `PepAccepts`; `Page.hashWith` hashes the page index as a Merkle DAG; `Owner`, `Unforgeable`.

The executable `u5_golden_check` calls these functions and no reimplementation of them.

## 3. Results of the paper and the theorems that carry them

The 40 entries below belong to 26 results of the paper; **26/26 complete**.

| Result of the paper | Entries | Theorems listed | Scope |
|---|---:|---:|---|
| Values and tables | 1 | 7 | complete |
| Lemma 1 | 4 | 33 | complete |
| Lemma 2 | 1 | 4 | complete |
| Lemma 3 | 1 | 5 | complete |
| Lemma 5 | 1 | 6 | complete |
| Corollary 5.1 | 1 | 8 | complete |
| IAM permissions-boundary counterexample | 1 | 5 | complete |
| Proposition 5.2 | 1 | 4 | complete |
| Proposition 6 | 1 | 10 | complete |
| Corollary 6.1 | 1 | 3 | complete |
| Lemma U2.1 | 1 | 11 | complete |
| Theorem 1 | 1 | 8 | complete |
| Proposition 8 | 1 | 5 | complete |
| Theorem 4 | 4 | 41 | complete |
| Theorem 7 | 3 | 34 | complete |
| Theorem 7' | 1 | 5 | complete |
| Tier-identity law | 1 | 8 | complete |
| HYB | 1 | 4 | complete |
| Lemma 4 | 1 | 10 | complete |
| Theorem 3 | 5 | 44 | complete |
| Proposition 9 | 1 | 3 | complete |
| Theorem 2 | 2 | 14 | complete |
| Corollary 3 (paced queries) | 1 | 3 | complete |
| Corollary 4 (padding overhead) | 1 | 3 | complete |
| Proposition on epochs | 1 | 11 | complete |
| End-to-end cryptographic binding | 2 | 18 | complete |
| **26 results** | **40** | **307** | **26/26 complete** |

### M1-values — Section 1.1; WIRE_SPEC section 4 (14 slot states)

*Result of the paper.* Values and tables.

The six values, psi, swap, the strong Kleene connectives, Table 4, Tables 6-7, the typed F5 step; the slot domain has exactly 14 states numbered 0-13 as in the wire format.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.St.card` | `lean/CertHier/Algebra.lean:137` | {propext} |
| `CertHier.St.code_lt` | `lean/CertHier/Algebra.lean:134` | {propext} |
| `CertHier.St.ofCode_code` | `lean/CertHier/Algebra.lean:135` | {propext} |
| `CertHier.St.code_injective` | `lean/CertHier/Algebra.lean:136` | {propext} |
| `CertHier.f5_spec` | `lean/CertHier/Algebra.lean:100` | {propext} |
| `CertHier.table7_NA` | `lean/CertHier/Algebra.lean:91` | {propext} |
| `CertHier.deMorgan3` | `lean/CertHier/Algebra.lean:96` | {propext} |

### M1-lemma1-monoid — Lemma 1, (F1)-(F3); Table 1

*Result of the paper.* Lemma 1.

For all ten families: associativity on the whole 14-state domain, two-sided unit on the state space, closure, gamma(F, NA) = unit, gamma independent of the target for nine families; join of deny-overrides is the least upper bound of its order.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.lemma1_monoid` | `lean/CertHier/Algebra.lean:1040` | {propext} |
| `CertHier.op_assoc` | `lean/CertHier/Algebra.lean:315` | {propext} |
| `CertHier.op_unit_left` | `lean/CertHier/Algebra.lean:328` | {propext} |
| `CertHier.op_unit_right` | `lean/CertHier/Algebra.lean:330` | {propext} |
| `CertHier.carrier_op` | `lean/CertHier/Algebra.lean:319` | {propext} |
| `CertHier.carrier_gamma` | `lean/CertHier/Algebra.lean:324` | {propext} |
| `CertHier.gamma_F_NA` | `lean/CertHier/Algebra.lean:334` | {propext} |
| `CertHier.gamma_ignores_target` | `lean/CertHier/Algebra.lean:342` | {propext} |
| `CertHier.joinDO_is_lub` | `lean/CertHier/Algebra.lean:190` | {propext} |
| `CertHier.op_comm` | `lean/CertHier/Algebra.lean:371` | {propext} |

### M1-lemma1-absorbing — Lemma 1, absorbing states; Definition 2 (NA-strict)

*Result of the paper.* Lemma 1.

absorbing a s holds exactly when s is in the state space and s + x = s for every state x; eight families are NA-strict, DUP and PUD are not.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.absorbing_iff` | `lean/CertHier/Algebra.lean:352` | {propext} |
| `CertHier.absorbing_op` | `lean/CertHier/Algebra.lean:357` | {propext} |
| `CertHier.absorbing_op_left` | `lean/CertHier/Algebra.lean:361` | {propext} |
| `CertHier.naStrict_iff` | `lean/CertHier/Algebra.lean:366` | {propext} |
| `CertHier.final_unit_DUP` | `lean/CertHier/Algebra.lean:367` | {propext} |
| `CertHier.final_unit_PUD` | `lean/CertHier/Algebra.lean:368` | {propext} |

### M1-rebracket — Lemma 1 / Section 1.4, split-page re-bracketing invariance

*Result of the paper.* Lemma 1.

Any nested layout of split pages (binary, k-ary, unbalanced) over a sequence of children folds to the state of the flat sequence; the same on the page index itself, and the value of a vertex is the XACML value over its children whatever the layout.

*Scope.* complete (every layout, not only fan-out k).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.Lay.rebracket` | `lean/CertHier/Algebra.lean:467` | {Quot.sound, propext} |
| `CertHier.Lays.rebracket` | `lean/CertHier/Algebra.lean:474` | {Quot.sound, propext} |
| `CertHier.Lay.layout_irrelevant` | `lean/CertHier/Algebra.lean:486` | {Quot.sound, propext} |
| `CertHier.foldSt_append` | `lean/CertHier/Algebra.lean:395` | {Quot.sound, propext} |
| `CertHier.Slots.csts_members` | `lean/CertHier/Layout.lean:50` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.value_layout_free` | `lean/CertHier/Layout.lean:63` | {Classical.choice, Quot.sound, propext} |

### M1-appendixC — Lemma 1, agreement with XACML 3.0 Appendix C (C.2-C.13)

*Result of the paper.* Lemma 1.

For child sequences of EVERY length: the six XACML 3.0 folds equal the sequential pseudo-code value for value; the four legacy folds equal it on the reported decision (their pseudo-code has one Indeterminate).

*Scope.* complete; U1 checked lengths up to four.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.lemma1_appendixC` | `lean/CertHier/Algebra.lean:1029` | {Quot.sound, propext} |
| `CertHier.comb_DO_eq_C2` | `lean/CertHier/Algebra.lean:623` | {Quot.sound, propext} |
| `CertHier.comb_PO_eq_C4` | `lean/CertHier/Algebra.lean:676` | {Quot.sound, propext} |
| `CertHier.comb_DUP_eq_C6` | `lean/CertHier/Algebra.lean:731` | {Quot.sound, propext} |
| `CertHier.comb_PUD_eq_C7` | `lean/CertHier/Algebra.lean:737` | {Quot.sound, propext} |
| `CertHier.comb_FA_eq_C8` | `lean/CertHier/Algebra.lean:766` | {Quot.sound, propext} |
| `CertHier.comb_OOA_eq_C9` | `lean/CertHier/Algebra.lean:815` | {propext} |
| `CertHier.comb_LDO_R_eq_C10` | `lean/CertHier/Algebra.lean:876` | {propext} |
| `CertHier.comb_LPO_R_eq_C12` | `lean/CertHier/Algebra.lean:926` | {propext} |
| `CertHier.comb_LDO_P_eq_C10` | `lean/CertHier/Algebra.lean:972` | {propext} |
| `CertHier.comb_LPO_P_eq_C12` | `lean/CertHier/Algebra.lean:1020` | {propext} |

### M2-lemma2 — Lemma 2 (own constraints)

*Result of the paper.* Lemma 2.

If the known bags violate a constraint of Con_own(target) the abstract value set of the target is {F}; on a request the target is F, the value NA and the contribution the unit of any parent fold.

*Scope.* complete (Con_own as the compiler extracts it: one level of and / or).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.conOwn_sound` | `lean/CertHier/Header.lean:191` | {Classical.choice, Quot.sound, propext} |
| `CertHier.lemma2_target` | `lean/CertHier/Header.lean:226` | {Classical.choice, Quot.sound, propext} |
| `CertHier.lemma2_rule` | `lean/CertHier/Header.lean:234` | {Classical.choice, Quot.sound, propext} |
| `CertHier.lemma2_policy` | `lean/CertHier/Header.lean:244` | {Classical.choice, Quot.sound, propext} |

### M2-lemma3 — Lemma 3 (header invariants a, b, c)

*Result of the paper.* Lemma 3.

For a canonical header in mode (i) or (ii): the static mask contains the contribution on every request; own non-empty implies unit in mask; lift non-empty implies lm within mask and lm non-empty.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.lemma3` | `lean/CertHier/Header.lean:824` | {Classical.choice, Quot.sound, propext} |
| `CertHier.slotValid_of_canon` | `lean/CertHier/Header.lean:675` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.canon_valid` | `lean/CertHier/Header.lean:778` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Index.canon_valid` | `lean/CertHier/Header.lean:799` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Index.build_canon` | `lean/CertHier/Refine.lean:81` | {Classical.choice, Quot.sound, propext} |

### M2-lemma5 — Lemma 5 (NA-strictness), items 1-5

*Result of the paper.* Lemma 5.

Under a violated constraint of Con_lift(v): every slot contributes the unit and c0 = phi(1); the value is T7(target, F5(c0)); NA-strict: value NA, unit to every parent other than OOA, N / E / 1:NA to an OOA parent by the target; DUP / PUD: c0 = D / P with the four target cases; the contribution lies in LM_p(v) for every parent fold p (all 10 x 10 pairs and the root).

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.lemma5` | `lean/CertHier/Header.lean:889` | {Classical.choice, Quot.sound, propext} |
| `CertHier.slot_unit_of_cc` | `lean/CertHier/Header.lean:602` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Slots.sets_unit` | `lean/CertHier/Header.lean:647` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Slots.csts_unit` | `lean/CertHier/Header.lean:861` | {Classical.choice, Quot.sound, propext} |
| `CertHier.liftedMask_strict` | `lean/CertHier/Header.lean:528` | {Classical.choice, Quot.sound, propext} |
| `CertHier.contrib_sub_liftedMask` | `lean/CertHier/Header.lean:553` | {Classical.choice, Quot.sound, propext} |

### M2-cor51 — Corollary 5.1 (the trap)

*Result of the paper.* Corollary 5.1.

On a single DUP vertex and on a single PUD vertex the naive rule accepts NotApplicable with zero pages while the standard value is Deny / Permit; repair (ii) certifies the standard value on the same cut.

*Scope.* complete (closed computations checked by the kernel).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.corollary5_1` | `lean/CertHier/Refine.lean:451` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Trap.dup_standard` | `lean/CertHier/Refine.lean:410` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Trap.dup_naive` | `lean/CertHier/Refine.lean:418` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Trap.dup_i` | `lean/CertHier/Refine.lean:421` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Trap.dup_ii` | `lean/CertHier/Refine.lean:424` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Trap.pud_naive` | `lean/CertHier/Refine.lean:428` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Trap.golden_naive` | `lean/CertHier/Refine.lean:441` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Trap.golden_ii` | `lean/CertHier/Refine.lean:443` | {Classical.choice, Quot.sound, propext} |

### M2-boundary — U2, 0.1-A: AWS IAM identity + permissions boundary

*Result of the paper.* IAM permissions-boundary counterexample.

On DO[DUP[DO[identity]], DUP[DO[boundary]]] the naive rule seals the boundary layer to NA and certifies Permit for a request the standard denies; repair (ii) returns exactly {Deny} on the same cut.

*Scope.* complete (closed computations checked by the kernel).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.boundary_false_permit` | `lean/CertHier/Refine.lean:524` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Boundary.standard` | `lean/CertHier/Refine.lean:505` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Boundary.naive_false_permit` | `lean/CertHier/Refine.lean:509` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Boundary.repair_i` | `lean/CertHier/Refine.lean:512` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Boundary.repair_ii` | `lean/CertHier/Refine.lean:516` | {Classical.choice, Quot.sound, propext} |

### M2-prop52 — Proposition 5.2 (repair (ii) refines repair (i))

*Result of the paper.* Proposition 5.2.

For every page tree, split layout and cut: V(ii)(C) is contained in V(i)(C); every (i)-certificate is a (ii)-certificate.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.proposition5_2` | `lean/CertHier/Refine.lean:360` | {Classical.choice, Quot.sound, propext} |
| `CertHier.proposition5_2_certificates` | `lean/CertHier/Refine.lean:369` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.canonize_refines` | `lean/CertHier/Refine.lean:338` | {Classical.choice, Quot.sound, propext} |
| `CertHier.slotSet_refines` | `lean/CertHier/Refine.lean:134` | {Classical.choice, Quot.sound, propext} |

### M2-prop6 — Proposition 6 (Collapse), items 1-3 and the counterexample of item 2

*Result of the paper.* Proposition 6.

comb_DUP = kappa_P o comb_PO and comb_PUD = kappa_D o comb_DO for every sequence; (1) abstract combined values transfer, the converse fails; (2) fixed target and PO state fix the DUP value up to F5, and a cut that certifies PO without fixing the target need not certify DUP; (3) totality and the zero-page root.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.collapse_DUP` | `lean/CertHier/Collapse.lean:17` | {Quot.sound, propext} |
| `CertHier.collapse_PUD` | `lean/CertHier/Collapse.lean:22` | {Quot.sound, propext} |
| `CertHier.proposition6_1` | `lean/CertHier/Collapse.lean:48` | {Quot.sound, propext} |
| `CertHier.proposition6_1_transfer` | `lean/CertHier/Collapse.lean:66` | {Quot.sound, propext} |
| `CertHier.proposition6_1_converse_fails` | `lean/CertHier/Collapse.lean:72` | {propext} |
| `CertHier.proposition6_2` | `lean/CertHier/Collapse.lean:92` | {Quot.sound, propext} |
| `CertHier.proposition6_2_counterexample` | `lean/CertHier/Collapse.lean:180` | {Classical.choice, Quot.sound, propext} |
| `CertHier.proposition6_2_IP` | `lean/CertHier/Collapse.lean:197` | {propext} |
| `CertHier.proposition6_3` | `lean/CertHier/Collapse.lean:205` | {Classical.choice, Quot.sound, propext} |
| `CertHier.mask_singleton_certifies` | `lean/CertHier/Collapse.lean:222` | {Classical.choice, Quot.sound, propext} |

### M2-cor61 — Corollary 6.1 (AWS IAM / Cedar = DUP o DO)

*Result of the paper.* Corollary 6.1.

For every number of statements valued in {NA, P, D} the IAM decision procedure is DUP[DO[...]]; the same for Cedar with an erroring policy contributing NA.

*Scope.* complete as a statement about the documented decision procedures (a modelling claim, as in U1).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.corollary6_1_iam` | `lean/CertHier/Collapse.lean:295` | {Quot.sound, propext} |
| `CertHier.corollary6_1_cedar` | `lean/CertHier/Collapse.lean:307` | {Quot.sound, propext} |
| `CertHier.deny_by_default_not_strict` | `lean/CertHier/Collapse.lean:333` | {propext} |

### M2-U21 — Lemma U2.1 (closure-bag encoding, token-cap coarsening)

*Result of the paper.* Lemma U2.1.

For any relation with a closure bag: some pattern of S lies below x iff the bag of x meets S; a coarser pattern set is a sound (weaker) header constraint. Instances: prefix order (IAM wildcards, PX tokens) and ancestors of a finite hierarchy (Cedar in).

*Scope.* complete; needs transitivity only (a preorder), reflexivity for the constraint reading.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.closure_bag_encoding` | `lean/CertHier/Closure.lean:27` | ∅ |
| `CertHier.closure_bag_coarsening` | `lean/CertHier/Closure.lean:38` | ∅ |
| `CertHier.closure_constraint` | `lean/CertHier/Closure.lean:53` | {propext} |
| `CertHier.coarsening_sound` | `lean/CertHier/Closure.lean:68` | {propext} |
| `CertHier.iam_wildcard_encoding` | `lean/CertHier/Closure.lean:128` | {Quot.sound, propext} |
| `CertHier.iam_wildcard_coarsening` | `lean/CertHier/Closure.lean:133` | {Quot.sound, propext} |
| `CertHier.px_encoding` | `lean/CertHier/Closure.lean:153` | {Quot.sound, propext} |
| `CertHier.cedar_in_encoding` | `lean/CertHier/Closure.lean:235` | {Quot.sound, propext} |
| `CertHier.cedar_in_coarsening` | `lean/CertHier/Closure.lean:241` | {Quot.sound, propext} |
| `CertHier.mem_prefixes` | `lean/CertHier/Closure.lean:90` | {Quot.sound, propext} |
| `CertHier.mem_ancBag` | `lean/CertHier/Closure.lean:199` | {Quot.sound, propext} |

### M3-thm1 — Theorem 1 (two-step cut soundness)

*Result of the paper.* Theorem 1.

For every index with valid headers, request r and cut C for r: the standard value lies in E(C), and E(C) is contained in V(C); an accepted certificate carries the standard decision. Instantiated for canonical indexes and for the index built by the Lean header compiler (modes (i), (ii), ten families, any layout).

*Scope.* complete; E(C) is taken in its second description (union of V(C[rho])).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem1` | `lean/CertHier/Soundness.lean:282` | {Classical.choice, Quot.sound, propext} |
| `CertHier.certificate_sound` | `lean/CertHier/Soundness.lean:300` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem1_canonical` | `lean/CertHier/Header.lean:809` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem1_compiled` | `lean/CertHier/Refine.lean:89` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.contrib_mono` | `lean/CertHier/Soundness.lean:160` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.contrib_full` | `lean/CertHier/Soundness.lean:225` | {Classical.choice, Quot.sound, propext} |
| `CertHier.slotSet_mono` | `lean/CertHier/Soundness.lean:105` | {Classical.choice, Quot.sound, propext} |
| `CertHier.E_decided` | `lean/CertHier/Soundness.lean:307` | {Classical.choice, Quot.sound, propext} |

### M3-prop8 — Proposition 8 (monotonicity; greedy minimality of CERT*)

*Result of the paper.* Proposition 8.

C within C2 implies V(C2) within V(C); one pass of greedy deletion over an accepted certificate, in any order, returns an accepted certificate contained in every accepted sub-certificate of it.

*Scope.* complete for the decision test (as in the paper, not for the obligation test).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.Index.V_mono` | `lean/CertHier/Soundness.lean:276` | {Classical.choice, Quot.sound, propext} |
| `CertHier.greedy_minimal` | `lean/CertHier/Soundness.lean:387` | {Quot.sound, propext} |
| `CertHier.certStar_minimal` | `lean/CertHier/Soundness.lean:471` | {Classical.choice, Quot.sound, propext} |
| `CertHier.accepts_mono` | `lean/CertHier/Soundness.lean:454` | {Classical.choice, Quot.sound, propext} |
| `CertHier.greedy_invariant` | `lean/CertHier/Soundness.lean:326` | {Quot.sound, propext} |

### M3-thm4 — Theorem 4 (bag-free exactness)

*Result of the paper.* Theorem 4.

Structural half: every element of V(C) is a value of every world that meets a demand list drawn from the occurrences of C (Definition 3), each occurrence used once. Hence joint realisability gives E(C) = V(C). The three conditions of Definition 4 give realisability: (B3) Free with private witnesses, (B2) Single and the constraints-only case key by key, and (B1) Pair for the two keys of a two-key atom together (different keys, both unread, no other occurrence of either).

*Scope.* complete: (B1) Pair, (B2) Single and (B3) Free. The hypothesis on the value domain is Rich1 / Rich2 (every static value of a test is attained), stronger than Assumption R (see M3-thm4-gap); M3-thm4-rich says when the syntax of the atom gives it.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem4` | `lean/CertHier/Exactness.lean:1322` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem4_exact_stop` | `lean/CertHier/Exactness.lean:1328` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem4_core` | `lean/CertHier/Exactness.lean:654` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem4_stop` | `lean/CertHier/Exactness.lean:668` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Index.extract` | `lean/CertHier/Exactness.lean:633` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.extract` | `lean/CertHier/Exactness.lean:519` | {Classical.choice, Quot.sound, propext} |
| `CertHier.jr_of_bagFree` | `lean/CertHier/Exactness.lean:1315` | {Classical.choice, Quot.sound, propext} |
| `CertHier.jr_of_keys_pairs` | `lean/CertHier/Exactness.lean:1205` | {Classical.choice, Quot.sound, propext} |
| `CertHier.PairOK.unique` | `lean/CertHier/Exactness.lean:1175` | {Classical.choice, Quot.sound, propext} |
| `CertHier.PairOK.occ_eq` | `lean/CertHier/Exactness.lean:1168` | {Classical.choice, Quot.sound, propext} |
| `CertHier.jr_of_keys` | `lean/CertHier/Exactness.lean:716` | {Classical.choice, Quot.sound, propext} |
| `CertHier.keyJR_free` | `lean/CertHier/Exactness.lean:936` | {Classical.choice, Quot.sound, propext} |
| `CertHier.keyJR_single_atom` | `lean/CertHier/Exactness.lean:1059` | {Classical.choice, Quot.sound, propext} |
| `CertHier.keyJR_single_asg` | `lean/CertHier/Exactness.lean:1074` | {Classical.choice, Quot.sound, propext} |
| `CertHier.bagFreeCut_of_oneKey` | `lean/CertHier/Exactness.lean:1301` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem4_example_B1` | `lean/CertHier/Layout.lean:235` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem4_example_B3` | `lean/CertHier/Layout.lean:146` | {Classical.choice, Quot.sound, propext} |

### M3-thm4-rich — Theorem 4, syntactic conditions for attainable tests (U5b)

*Result of the paper.* Theorem 4.

Rich1 holds for every one-key comparison (eq, lt, gt, le, ge; constant on either side) with an integer constant, for is_in, for boolean-one-and-only, for an equality match, and for a membership test exactly when its set is not empty; string-less-than(x, s) is rich exactly when s is not the least string. Rich2 holds for every two-key atom, with witness bags drawn from any two comparable distinct values.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.rich1_int_cmp` | `lean/CertHier/Exactness.lean:1496` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_str_lt_iff` | `lean/CertHier/Exactness.lean:1555` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_str_lt_nonempty` | `lean/CertHier/Exactness.lean:1529` | {Classical.choice, Quot.sound, propext} |
| `CertHier.not_rich1_str_lt_empty` | `lean/CertHier/Exactness.lean:1540` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_member_iff` | `lean/CertHier/Exactness.lean:1461` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_member` | `lean/CertHier/Exactness.lean:1431` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_isIn` | `lean/CertHier/Exactness.lean:1404` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_bool1` | `lean/CertHier/Exactness.lean:1423` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_match` | `lean/CertHier/Exactness.lean:1387` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich1_cmp1` | `lean/CertHier/Exactness.lean:1366` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich_eq_match` | `lean/CertHier/Exactness.lean:1337` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich2_any_of_any` | `lean/CertHier/Exactness.lean:1632` | {Classical.choice, Quot.sound, propext} |
| `CertHier.rich2_any_of_any_on` | `lean/CertHier/Exactness.lean:1591` | {Classical.choice, Quot.sound, propext} |
| `CertHier.int_cmp_witness` | `lean/CertHier/Exactness.lean:1478` | {Classical.choice, Quot.sound, propext} |
| `CertHier.fn_pass_fail` | `lean/CertHier/Exactness.lean:1572` | {Classical.choice, Quot.sound, propext} |

### M3-thm4-pair-gap — Theorem 4, (B1) needs both keys unread (new, U5b)

*Result of the paper.* Theorem 4.

There is a cut of a compiled index whose only occurrence is a two-key atom with different keys and attainable values, the only occurrence of its one unread key (the cut is key-read-once), the other key being read, with E(C) different from V(C). Key-read-once does not imply (B1) or (B2).

*Scope.* complete (closed computations checked by the kernel); confirmed on the Python reference (results/u5b_four_way.json, pair).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem4_pair_needs_both_keys_unread` | `lean/CertHier/Layout.lean:251` | {Classical.choice, Quot.sound, propext} |
| `CertHier.PairExample.halfNotE` | `lean/CertHier/Layout.lean:220` | {Classical.choice, Quot.sound, propext} |
| `CertHier.PairExample.halfV` | `lean/CertHier/Layout.lean:206` | {Classical.choice, Quot.sound, propext} |
| `CertHier.PairExample.halfOccs` | `lean/CertHier/Layout.lean:204` | {Classical.choice, Quot.sound, propext} |
| `CertHier.PairExample.halfValue` | `lean/CertHier/Layout.lean:214` | {Classical.choice, Quot.sound, propext} |

### M3-thm4-gap — Theorem 4, hidden precondition (new)

*Result of the paper.* Theorem 4.

There is a cut of a compiled index whose only occurrence is a one-key atom (condition (B2), and key-read-once) with E(C) different from V(C): the test has no passing value.

*Scope.* complete; confirmed on the Python reference with the XACML test string-less-than(x, "").

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem4_needs_satisfiable_tests` | `lean/CertHier/Exactness.lean:1731` | {Classical.choice, Quot.sound, propext} |
| `CertHier.ExactCex.notE` | `lean/CertHier/Exactness.lean:1708` | {Classical.choice, Quot.sound, propext} |
| `CertHier.ExactCex.V` | `lean/CertHier/Exactness.lean:1694` | {Classical.choice, Quot.sound, propext} |
| `CertHier.ExactCex.notRich` | `lean/CertHier/Exactness.lean:1719` | {Classical.choice, Quot.sound, propext} |

### M4-thm7 — Theorem 7 (obligation-complete certificates), items 1-4

*Result of the paper.* Theorem 7.

(1) if Ob(C, d) returns L on a cut with V(C) = {d}, then W(root) = L on every request that agrees with the known keys, for first / all / fc; (2) on the full cut the procedure returns; (3) a slot with ob_d = 0 returns the empty list without being opened; (4) a vertex of value d has no failing assignment, and an unread fallible assignment keeps psi(d) among the abstract values.

*Scope.* complete under two explicit conditions on the signed store: exact hasOb bits, rule-combining vertices over rules. Stated for WIRE v2.1, where a first-applicable vertex is ordered by definition: nothing is asked of the ordered flag (see M4-thm7-v21).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem7` | `lean/CertHier/ObligationsProof.lean:1181` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_sound` | `lean/CertHier/ObligationsProof.lean:1173` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_compiled` | `lean/CertHier/ObligationsProof.lean:1628` | {Classical.choice, Quot.sound, propext} |
| `CertHier.obProc_sound` | `lean/CertHier/ObligationsProof.lean:1086` | {Classical.choice, Quot.sound, propext} |
| `CertHier.walkUnits_sound` | `lean/CertHier/ObligationsProof.lean:864` | {Classical.choice, Quot.sound, propext} |
| `CertHier.unit_not_maybe` | `lean/CertHier/ObligationsProof.lean:693` | {Classical.choice, Quot.sound, propext} |
| `CertHier.unit_sure` | `lean/CertHier/ObligationsProof.lean:774` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_complete` | `lean/CertHier/ObligationsProof.lean:1504` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_complete_index` | `lean/CertHier/ObligationsProof.lean:1547` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_pruning` | `lean/CertHier/ObligationsProof.lean:1287` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_f5` | `lean/CertHier/ObligationsProof.lean:1298` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_f5_unread` | `lean/CertHier/ObligationsProof.lean:1322` | {propext} |

### M4-thm7-v21 — Theorems 7 and 7' under WIRE v2.1: the first-applicable patch (U5b)

*Result of the paper.* Theorem 7.

Layer 2 (the walk treats a first-applicable vertex as ordered) gives Theorems 7 and 7-prime with no hypothesis on the flag; layer 1 (a disclosed first-applicable page without the flag is rejected) gives the same for the unchanged walk of v2.0; where layer 1 passes the two walks return the same result; on a store whose first-applicable pages carry the flag, page test, walk and W are those of v2.0.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem7_v21` | `lean/CertHier/WireV21.lean:185` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7'_v21` | `lean/CertHier/WireV21.lean:195` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_v21_page_test` | `lean/CertHier/WireV21.lean:205` | {Classical.choice, Quot.sound, propext} |
| `CertHier.v21_no_regression` | `lean/CertHier/WireV21.lean:216` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Index.obligations20_eq` | `lean/CertHier/WireV21.lean:173` | {Classical.choice, Quot.sound, propext} |
| `CertHier.obProc20_eq` | `lean/CertHier/WireV21.lean:146` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem7_v20` | `lean/CertHier/WireV21.lean:226` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.W20_eq` | `lean/CertHier/WireV21.lean:61` | {Classical.choice, Quot.sound, propext} |
| `CertHier.kindOf20_eq` | `lean/CertHier/WireV21.lean:30` | {propext} |
| `CertHier.Page.faCheck_of_faOrd` | `lean/CertHier/WireV21.lean:73` | {propext} |
| `CertHier.Slots.units_faCheck` | `lean/CertHier/WireV21.lean:118` | {Classical.choice, Quot.sound, propext} |
| `CertHier.walkUnits_congr` | `lean/CertHier/WireV21.lean:131` | {Classical.choice, Quot.sound, propext} |

### M4-thm7-v20-gap — Theorem 7 of WIRE v2.0 needs the ordered flag (finding A of U5, now a theorem)

*Result of the paper.* Theorem 7.

On a compiled five-rule first-applicable store without the flag, with every other hypothesis of Theorem 7 met and a cut that certifies Deny, the walk of v2.0 under `all` returns two instances; W as v2.0 reads the page has three and W of the policy has one. The page test of v2.1 rejects the cut and the walk of v2.1 returns W of the policy.

*Scope.* complete (closed computations checked by the kernel); the same store passes the Python, Java and Rust verifiers of v2.0 and is rejected by the four verifiers of v2.1 (results/u5b_four_way.json).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem7_v20_needs_ordered_FA` | `lean/CertHier/WireV21.lean:327` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.walk20` | `lean/CertHier/WireV21.lean:290` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.walk20L` | `lean/CertHier/WireV21.lean:295` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.w20` | `lean/CertHier/WireV21.lean:300` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.w21` | `lean/CertHier/WireV21.lean:303` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.pageTest` | `lean/CertHier/WireV21.lean:306` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.walk21` | `lean/CertHier/WireV21.lean:309` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.walk20_flag` | `lean/CertHier/WireV21.lean:315` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.ready` | `lean/CertHier/WireV21.lean:278` | {Classical.choice, Quot.sound, propext} |
| `CertHier.FAExploit.V` | `lean/CertHier/WireV21.lean:282` | {Classical.choice, Quot.sound, propext} |

### M4-thm7L — Theorem 7' (rule L, U3)

*Result of the paper.* Theorem 7'.

The procedure with the suffix look-ahead is sound for the three semantics, and it accepts every cut the U1 procedure accepts, with the same list.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem7'` | `lean/CertHier/ObligationsProof.lean:1190` | {Classical.choice, Quot.sound, propext} |
| `CertHier.ruleL_extends` | `lean/CertHier/ObligationsProof.lean:1278` | {Classical.choice, Quot.sound, propext} |
| `CertHier.scan_sound` | `lean/CertHier/ObligationsProof.lean:822` | {Classical.choice, Quot.sound, propext} |
| `CertHier.obProc_ruleL` | `lean/CertHier/ObligationsProof.lean:1244` | {Classical.choice, Quot.sound, propext} |
| `CertHier.walkUnits_ruleL` | `lean/CertHier/ObligationsProof.lean:1199` | {Classical.choice, Quot.sound, propext} |

### M4-tier — U4, 0.1-D and section 11: tier-identity law

*Result of the paper.* Tier-identity law.

With a collision-free hash check, verified cache and network lead a strategy through the same batches; the run with L levels at hand needs one round trip per batch whose deepest page is at level >= L; rt(L) - rt(L+1) = profile(L); rt is non-increasing and 0 when every level is at hand.

*Scope.* complete for a deterministic batch strategy modelled as a state machine.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.tier_law` | `lean/CertHier/Tiers.lean:177` | {Quot.sound, propext} |
| `CertHier.tier_law_profile` | `lean/CertHier/Tiers.lean:215` | {Quot.sound, propext} |
| `CertHier.runTrace_source_invariant` | `lean/CertHier/Tiers.lean:65` | {Quot.sound} |
| `CertHier.tier_trace_invariant` | `lean/CertHier/Tiers.lean:186` | {Quot.sound, propext} |
| `CertHier.runTier_eq` | `lean/CertHier/Tiers.lean:102` | {Quot.sound, propext} |
| `CertHier.tier_monotone` | `lean/CertHier/Tiers.lean:226` | {Quot.sound, propext} |
| `CertHier.tier_all_local` | `lean/CertHier/Tiers.lean:236` | {Classical.choice, Quot.sound, propext} |
| `CertHier.countGe_succ` | `lean/CertHier/Tiers.lean:196` | {Quot.sound, propext} |

### M4-hyb — U4, 0.1-F: hybrid strategy HYB

*Result of the paper.* HYB.

Whatever HYB returns, from the local levels or from the one-shot certificate, is the standard decision; it agrees with the one-shot strategy, needs at most one round trip, zero exactly when the local levels certify, and a local decision is stable under every larger cut.

*Scope.* complete.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.hyb_sound` | `lean/CertHier/Tiers.lean:290` | {Classical.choice, Quot.sound, propext} |
| `CertHier.hyb_eq_oneShot` | `lean/CertHier/Tiers.lean:306` | {Classical.choice, Quot.sound, propext} |
| `CertHier.hyb_local_stable` | `lean/CertHier/Tiers.lean:324` | {Classical.choice, Quot.sound, propext} |
| `CertHier.hyb_zero_iff` | `lean/CertHier/Tiers.lean:338` | {Classical.choice, Quot.sound, propext} |

### M5-lemma4 — Lemma 4 (small worlds)

*Result of the paper.* Lemma 4.

On an index built in mode (i) or (ii), every world rho of a cut has a companion that agrees with the known keys, keeps a sub-bag of every bag, gives every unread key k at most 2 n_k + 2 elements (n_k the occurrences of k in the cut, Definition 3) and has the same abstract value set on the cut; hence every value of E(C) is the value of such a small world. The proof is a congruence theorem: V(C[rho]) depends on rho only through the known keys and the values of the occurrences.

*Scope.* complete for the number of elements of every bag; that the values themselves can be re-chosen among the constants of the cut and a few fresh values (polynomial bit size) is not mechanised.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.lemma4_small_worlds` | `lean/CertHier/Complexity.lean:702` | {Classical.choice, Quot.sound, propext} |
| `CertHier.lemma4` | `lean/CertHier/Complexity.lean:714` | {Classical.choice, Quot.sound, propext} |
| `CertHier.E_iff_small` | `lean/CertHier/Complexity.lean:724` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Index.V_congr` | `lean/CertHier/Complexity.lean:344` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.congr_occ` | `lean/CertHier/Complexity.lean:286` | {Classical.choice, Quot.sound, propext} |
| `CertHier.slot_congr` | `lean/CertHier/Complexity.lean:220` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Occ.same_small` | `lean/CertHier/Complexity.lean:576` | {Classical.choice, Quot.sound, propext} |
| `CertHier.smallWorld_length` | `lean/CertHier/Complexity.lean:686` | {Classical.choice, Quot.sound, propext} |
| `CertHier.wit_flatMap_length` | `lean/CertHier/Complexity.lean:675` | {Classical.choice, Quot.sound, propext} |
| `CertHier.bagSim_shrink` | `lean/CertHier/Complexity.lean:511` | {Quot.sound, propext} |

### M5-thm3a — Theorem 3(a), EXACT-STOP: the two reductions from CNF-SAT

*Result of the paper.* Theorem 3.

For every CNF formula: on the index the compiler builds for FA[ rule Permit with condition phi ; rule Deny ] and on the cut that opens every page and reads no key, E(C) = {Deny} iff phi is unsatisfiable; the same for the condition-free tree DO -> PO -> FA of depth three when no clause is empty.

*Scope.* complete (two-way correctness of both reductions on the compiled index; membership in coNP from Lemma 4); the NP-completeness of SAT and of SAT with at most three occurrences per variable (Tovey 1984) is cited.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem3a` | `lean/CertHier/Complexity.lean:896` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem3a_sat` | `lean/CertHier/Complexity.lean:916` | {Classical.choice, Quot.sound, propext} |
| `CertHier.cnfIndex_value` | `lean/CertHier/Complexity.lean:887` | {Classical.choice, Quot.sound, propext} |
| `CertHier.cnfFm_eval` | `lean/CertHier/Complexity.lean:871` | {Classical.choice, Quot.sound, propext} |
| `CertHier.E_allOpen` | `lean/CertHier/Complexity.lean:35` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem3a_tree` | `lean/CertHier/Complexity.lean:1072` | {Classical.choice, Quot.sound, propext} |
| `CertHier.cnfTreeIndex_value` | `lean/CertHier/Complexity.lean:1060` | {Classical.choice, Quot.sound, propext} |
| `CertHier.clausePol_value` | `lean/CertHier/Complexity.lean:1038` | {Classical.choice, Quot.sound, propext} |
| `CertHier.litPol_value` | `lean/CertHier/Complexity.lean:1022` | {Classical.choice, Quot.sound, propext} |

### M5-thm3a-gap — Theorem 3(a), the tree form needs non-empty clauses (new, U5c)

*Result of the paper.* Theorem 3.

The formula with one empty clause is unsatisfiable, yet its condition-free tree has the value NotApplicable on every world (an empty PO set is NA and DO ignores NA): E(C) = {NA}, not {Deny}.

*Scope.* complete (closed computation checked by the kernel); confirmed on the U1 gadget: E(C) = {NA}, {D, P}, {D, P} for three unsatisfiable formulas with an empty clause (results/u5c_probe_findings.json).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem3a_tree_needs_nonempty_clauses` | `lean/CertHier/Complexity.lean:1098` | {Classical.choice, Quot.sound, propext} |
| `CertHier.combV_PO_pd` | `lean/CertHier/Complexity.lean:945` | {Quot.sound, propext} |
| `CertHier.combV_DO_pd` | `lean/CertHier/Complexity.lean:955` | {Quot.sound, propext} |

### M5-thm3b — Theorem 3(b), MIN-CERT: the reduction from VERTEX COVER, and the APX arithmetic

*Result of the paper.* Theorem 3.

For every graph and every K: some certificate of at most N_idx + K elements (N_idx = m + 1 opened index pages in the flat layout) is accepted for Permit on the request {z}, ..., {z} iff the graph has a vertex cover of at most K vertices; on graphs of maximum degree 3 every cover has at least |E| / 3 vertices, and a certificate within (1 + E/D) of the optimum reads at most (1 + 7E/D) tau + E/D keys.

*Scope.* complete for the flat layout and the condition form; the split layouts of a fixed fan-out and the variant with the tests in the target are paper proofs, tested in U1 (T07) and here against u1_search.optimal_cut; the APX-hardness of VERTEX COVER on cubic graphs (Alimonti and Kann 2000) is cited.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem3b` | `lean/CertHier/Complexity.lean:1577` | {Classical.choice, Quot.sound, propext} |
| `CertHier.vc_claim` | `lean/CertHier/Complexity.lean:1494` | {Classical.choice, Quot.sound, propext} |
| `CertHier.vcIndex_value` | `lean/CertHier/Complexity.lean:1633` | {Classical.choice, Quot.sound, propext} |
| `CertHier.vcIndex_V` | `lean/CertHier/Complexity.lean:1407` | {Classical.choice, Quot.sound, propext} |
| `CertHier.edge_D` | `lean/CertHier/Complexity.lean:1441` | {Classical.choice, Quot.sound, propext} |
| `CertHier.edge_contrib_NA` | `lean/CertHier/Complexity.lean:1539` | {Classical.choice, Quot.sound, propext} |
| `CertHier.foldSets_DO_D` | `lean/CertHier/Complexity.lean:1263` | {Quot.sound, propext} |
| `CertHier.cubic_cover_bound` | `lean/CertHier/Complexity.lean:1690` | {Classical.choice, Quot.sound, propext} |
| `CertHier.cover_edges_le` | `lean/CertHier/Complexity.lean:1661` | {Classical.choice, Quot.sound, propext} |
| `CertHier.apx_transfer` | `lean/CertHier/Complexity.lean:1698` | {Quot.sound, propext} |
| `CertHier.vc_flat_pages` | `lean/CertHier/Complexity.lean:1711` | {Quot.sound, propext} |

### M5-thm3bstar — Theorem 3(b*), SEMANTIC-MIN-CERT: the reduction from the exists-forall DNF

*Result of the paper.* Theorem 3.

For every well-formed exists-forall DNF formula and every request with p_i = n_i = {t}: some certificate of at most n + 2 elements has E(C) = {Permit} on the index of FA[ rule Permit with condition G and Psi ; rule Deny ] iff the formula is true; the request built from a term without a complementary pair of y-literals is permitted, and a formula without such a term is false.

*Scope.* complete (two-way, on Index.E, the guard G and the budget n + 2 included); membership in Sigma_2^P from Lemma 4; the Sigma_2^P-completeness of exists-forall 3DNF is cited.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem3bStar` | `lean/CertHier/Complexity.lean:2096` | {Classical.choice, Quot.sound, propext} |
| `CertHier.qIndex_value` | `lean/CertHier/Complexity.lean:1817` | {Classical.choice, Quot.sound, propext} |
| `CertHier.qV_world` | `lean/CertHier/Complexity.lean:2009` | {Classical.choice, Quot.sound, propext} |
| `CertHier.q_D_of_sealed` | `lean/CertHier/Complexity.lean:2035` | {Classical.choice, Quot.sound, propext} |
| `CertHier.QBF2.req_value` | `lean/CertHier/Complexity.lean:2303` | {Classical.choice, Quot.sound, propext} |
| `CertHier.QBF2.req_pairs` | `lean/CertHier/Complexity.lean:2293` | {Quot.sound, propext} |
| `CertHier.QBF2.not_holds_of_inconsistent` | `lean/CertHier/Complexity.lean:2336` | {Quot.sound, propext} |
| `CertHier.QBF2.cond_eval` | `lean/CertHier/Complexity.lean:1808` | {Classical.choice, Quot.sound, propext} |
| `CertHier.QBF2.lits_of_bags` | `lean/CertHier/Complexity.lean:1893` | {Classical.choice, Quot.sound, propext} |
| `CertHier.nodup_subset_length_le` | `lean/CertHier/Complexity.lean:1358` | {Classical.choice, Quot.sound, propext} |

### M5-thm3c — Theorem 3(c), the tree programme for a fixed key set

*Result of the paper.* Theorem 3.

The bottom-up programme with dominance pruning (as u1_search._dp) returns k exactly when k is the fewest opened index pages of a cut that certifies d under the knowledge K, and returns nothing exactly when no such cut exists, on every valid index with distinct page numbers.

*Scope.* complete for the optimality of the programme; its running time (at most 2^|S| sets per page) and the 2^f poly corollary for MIN-CERT are paper arguments, the corollary tested against u1_search (1,062 checks).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem3c` | `lean/CertHier/Complexity.lean:2838` | {Classical.choice, Quot.sound, propext} |
| `CertHier.theorem3c_none` | `lean/CertHier/Complexity.lean:2869` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.opts_sound` | `lean/CertHier/Complexity.lean:2596` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Slots.opts_sound` | `lean/CertHier/Complexity.lean:2652` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.opts_complete` | `lean/CertHier/Complexity.lean:2711` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Slots.opts_complete` | `lean/CertHier/Complexity.lean:2736` | {Classical.choice, Quot.sound, propext} |
| `CertHier.prune_sound` | `lean/CertHier/Complexity.lean:2390` | {propext} |
| `CertHier.prune_complete` | `lean/CertHier/Complexity.lean:2422` | {Quot.sound, propext} |
| `CertHier.option_achieves` | `lean/CertHier/Complexity.lean:2806` | {Classical.choice, Quot.sound, propext} |
| `CertHier.option_dominates` | `lean/CertHier/Complexity.lean:2828` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.contrib_o_congr` | `lean/CertHier/Complexity.lean:2503` | {Classical.choice, Quot.sound, propext} |

### M5-prop9 — Proposition 9 (the lower bound and its two parts)

*Result of the paper.* Proposition 9.

Every certificate (O, Q) of d satisfies |O| >= lb_idx, the optimum of Theorem 3(c) with every key read, and its keys, with the request attributes, fix the decision over every completion of the other keys; hence |Q| >= lb_sup and |O| + |Q| >= lb_idx + lb_sup.

*Scope.* complete (lb_sup as any lower bound on the sizes of the key sets that fix the decision).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.proposition9` | `lean/CertHier/Complexity.lean:2913` | {Classical.choice, Quot.sound, propext} |
| `CertHier.proposition9_bound` | `lean/CertHier/Complexity.lean:2940` | {Classical.choice, Quot.sound, propext} |
| `CertHier.knowQ_agrees` | `lean/CertHier/Complexity.lean:2895` | {Classical.choice, Quot.sound, propext} |

### M6-thm2 — Theorem 2 (sensitivity-typed power-of-b padding)

*Result of the paper.* Theorem 2.

For b >= 2 the padded count B_b(s) is the least power of b not below s; for certificates of at most b^K pages it takes exactly K + 1 values, each attained; with a cap N it takes at most ceil(log_b N) + 1 values and n <= B_N(n) <= B(n) < 2 max(1, n) for b = 2; the padded frame of WIRE_SPEC section 11 (fixed-width header, pages of at most B_max bytes) has one of K + 1 lengths, the same length for the same padded count; over q queries the transcript is one of (K + 1)^q words.

*Scope.* complete for the support (at most m values); the step to I(H; B | V) <= log2 m bits is the Hartley bound of information theory, cited.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.theorem2_support` | `lean/CertHier/Padding.lean:137` | {Quot.sound, propext} |
| `CertHier.theorem2_capped` | `lean/CertHier/Padding.lean:149` | {Quot.sound, propext} |
| `CertHier.theorem2_i` | `lean/CertHier/Padding.lean:161` | {Quot.sound, propext} |
| `CertHier.theorem2_bytes` | `lean/CertHier/Padding.lean:211` | {Quot.sound, propext} |
| `CertHier.theorem2_queries` | `lean/CertHier/Padding.lean:275` | {Quot.sound, propext} |
| `CertHier.padCount_mem` | `lean/CertHier/Padding.lean:129` | {Quot.sound, propext} |
| `CertHier.padCount_pow` | `lean/CertHier/Padding.lean:120` | {Quot.sound, propext} |
| `CertHier.le_padCount` | `lean/CertHier/Padding.lean:111` | {Quot.sound, propext} |
| `CertHier.clog_spec` | `lean/CertHier/Padding.lean:81` | {Quot.sound, propext} |
| `CertHier.cert_fits` | `lean/CertHier/Padding.lean:190` | {Quot.sound, propext} |
| `CertHier.frameLen_eq_of_padCount_eq` | `lean/CertHier/Padding.lean:221` | ∅ |
| `CertHier.words_length` | `lean/CertHier/Padding.lean:257` | {propext} |

### M6-thm2-gap — Theorem 2, a header of varying width breaks the bound (the lesson of U3, 0.1-M)

*Result of the paper.* Theorem 2.

With b = 2, certificates of 9 and 10 pages share the padded count 16, yet a decimal page-count field gives their frames different lengths; up to 128 pages the fixed-width frame has 8 lengths and the decimal one 10, more than K + 2 = 9.

*Scope.* complete (closed computations checked by the kernel).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.decimal_header_leaks` | `lean/CertHier/Padding.lean:239` | ∅ |
| `CertHier.decimal_header_classes` | `lean/CertHier/Padding.lean:245` | {propext} |

### M6-cor3 — Corollary 3 (paced queries)

*Result of the paper.* Corollary 3 (paced queries).

A paced emitter releases the answer at t_req + Delta whenever the computation takes at most Delta, whatever the hidden state; the client-side release instant t0 + B Delta + delta takes at most K + 1 values, and at most (K + 1)(J_max + 1) with up to J_max skipped grid points.

*Scope.* complete for the support; the data-processing inequality I(H; T | V) <= I(H; B | V) is cited.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.cor3_paced` | `lean/CertHier/Padding.lean:293` | {Quot.sound, propext} |
| `CertHier.cor3_invariant` | `lean/CertHier/Padding.lean:303` | {Quot.sound, propext} |
| `CertHier.cor3_release` | `lean/CertHier/Padding.lean:313` | {Quot.sound, propext} |

### M6-cor4 — Corollary 4 (the overhead of power-of-b padding)

*Result of the paper.* Corollary 4 (padding overhead).

For b >= 2 and s >= 1: s <= B_b(s) <= b (s - 1) + 1 < b s, and B_b(s) <= b (s - 1) for s >= 2; for b = 2, s <= B(s) <= 2s - 1 < 2s.

*Scope.* complete; the expected overhead (b - 1) / ln b for a uniform fractional part of log_b n is real analysis, not mechanised.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.cor4_overhead` | `lean/CertHier/Padding.lean:328` | {Quot.sound, propext} |
| `CertHier.cor4_sharp` | `lean/CertHier/Padding.lean:346` | {Quot.sound, propext} |
| `CertHier.cor4_two` | `lean/CertHier/Padding.lean:359` | {Quot.sound, propext} |

### M7-epoch — Proposition on epochs: maintenance, dirty region, schedule invariance

*Result of the paper.* Proposition on epochs.

On the canonical k-ary trie of depth D of a store, incremental maintenance of a batch of changed keys gives at every node, the root included, the hash of the full rebuild; maintained epoch after epoch it ends at the full rebuild of the final store whatever the grouping of the events into epochs; the nodes hashed again are among Delta D + 1 (the root and the D nodes on each changed path), exactly Delta D + 1 when the changed keys start with different digits; a store of fact sets does not depend on the order of the events.

*Scope.* complete for a canonical trie of fixed depth (full k-ary, a function of the store); the sparse trie and the bitemporal intervals of U2 enter as leaf values.

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.incHash_correct` | `lean/CertHier/EpochCrypto.lean:78` | {Classical.choice, Quot.sound, propext} |
| `CertHier.maintain_correct` | `lean/CertHier/EpochCrypto.lean:258` | {Classical.choice, Quot.sound, propext} |
| `CertHier.epoch_schedule_invariant` | `lean/CertHier/EpochCrypto.lean:232` | {Quot.sound, propext} |
| `CertHier.factStore_order_free` | `lean/CertHier/EpochCrypto.lean:309` | {Quot.sound} |
| `CertHier.dirty_bound` | `lean/CertHier/EpochCrypto.lean:141` | {Classical.choice, Quot.sound, propext} |
| `CertHier.dirty_count` | `lean/CertHier/EpochCrypto.lean:146` | {Classical.choice, Quot.sound, propext} |
| `CertHier.dirty_tight` | `lean/CertHier/EpochCrypto.lean:175` | {Classical.choice, Quot.sound, propext} |
| `CertHier.dirtyNodes_length` | `lean/CertHier/EpochCrypto.lean:116` | {propext} |
| `CertHier.dirty_mem` | `lean/CertHier/EpochCrypto.lean:121` | {Classical.choice, Quot.sound, propext} |
| `CertHier.trieHash_congr` | `lean/CertHier/EpochCrypto.lean:38` | {Quot.sound, propext} |
| `CertHier.foldl_perm` | `lean/CertHier/EpochCrypto.lean:293` | ∅ |

### M7-crypto — Proposition on end-to-end cryptographic binding (Merkle, Ed25519, RFC 9162; A3, A4, A5)

*Result of the paper.* End-to-end cryptographic binding.

Under symbolic collision resistance with the domain bytes 0x00-0x03, an injective page encoding and unforgeable signatures: RFC 9162 inclusion and consistency proofs are sound and complete; a pinned enforcement point sees an append-only log; with the leaf index of an epoch fixed by the epoch and a witness quorum with |trusted| + f < 2t, two enforcement points never hold different manifests for one epoch; the root hash binds the whole page index; composed with Theorem 1 and Theorem 7 under WIRE v2.1, every accepted certificate carries the decision, obligations and advice of the store the owner signed.

*Scope.* complete under the explicit hypotheses CollisionFree, Width32, Unforgeable and an injective page encoding; the RFC 9162 trees are the recursive definitions of the RFC, and the iterative verifiers of U3 agree with them on 5,408 checks with real SHA-256 (not proved equal).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.end_to_end_certified_decision` | `lean/CertHier/EpochCrypto.lean:1098` | {Classical.choice, Quot.sound, propext} |
| `CertHier.end_to_end_certified_obligations` | `lean/CertHier/EpochCrypto.lean:1114` | {Classical.choice, Quot.sound, propext} |
| `CertHier.pep_agreement` | `lean/CertHier/EpochCrypto.lean:1133` | {Classical.choice, Quot.sound, propext} |
| `CertHier.no_split_view` | `lean/CertHier/EpochCrypto.lean:902` | {Classical.choice, Quot.sound, propext} |
| `CertHier.quorum_intersect` | `lean/CertHier/EpochCrypto.lean:864` | {Classical.choice, Quot.sound, propext} |
| `CertHier.pep_append_only` | `lean/CertHier/EpochCrypto.lean:968` | {Classical.choice, Quot.sound, propext} |
| `CertHier.consistency_sound` | `lean/CertHier/EpochCrypto.lean:772` | {Classical.choice, Quot.sound, propext} |
| `CertHier.cons_sound` | `lean/CertHier/EpochCrypto.lean:690` | {Classical.choice, Quot.sound, propext} |
| `CertHier.cons_complete` | `lean/CertHier/EpochCrypto.lean:779` | {Classical.choice, Quot.sound, propext} |
| `CertHier.incl_sound` | `lean/CertHier/EpochCrypto.lean:508` | {Classical.choice, Quot.sound, propext} |
| `CertHier.incl_complete` | `lean/CertHier/EpochCrypto.lean:564` | {Classical.choice, Quot.sound, propext} |
| `CertHier.mth_inj` | `lean/CertHier/EpochCrypto.lean:421` | {Classical.choice, Quot.sound, propext} |
| `CertHier.Page.hash_inj` | `lean/CertHier/EpochCrypto.lean:1023` | {propext} |
| `CertHier.Index.eq_of_hash` | `lean/CertHier/EpochCrypto.lean:1056` | {propext} |
| `CertHier.accepted_manifest` | `lean/CertHier/EpochCrypto.lean:1081` | {propext} |
| `CertHier.domains_disjoint` | `lean/CertHier/EpochCrypto.lean:343` | {propext} |
| `CertHier.hash_node_inj` | `lean/CertHier/EpochCrypto.lean:355` | {propext} |

### M7-a4-gap — Split view needs the binding of the leaf index to the epoch (new, U5c)

*Result of the paper.* End-to-end cryptographic binding.

A log holding two different manifests for the same epoch under one checkpoint that an honest witness cosigns: an enforcement point that takes the leaf index from the bundle accepts either manifest, for every hash function.

*Scope.* complete; confirmed on the Python, Java and Rust verifiers of WIRE v2.0 and v2.1, the binaries of U3 included, with and without a pinned checkpoint (results/u5c_probe_findings.json).

| Lean theorem | File : line | Axioms (`#print axioms`) |
|---|---|---|
| `CertHier.split_view_without_binding` | `lean/CertHier/EpochCrypto.lean:940` | {Classical.choice, Quot.sound, propext} |

## 4. Corrections to the paper statements that the mechanisation forces

1. **Theorem 4 needs satisfiable tests.** Assumption R provides, for a finite set of constants, a value outside it — a value that fails a test. The proof also uses a value that passes each test. Without it the statement is false: `CertHier.theorem4_needs_satisfiable_tests` gives a cut with a single one-key atom occurrence (condition (B2), and key-read-once) and E(C) ≠ V(C). On the Python reference the XACML test `string-less-than(one-and-only(k), "")` gives V(C) = {D, IP, P} and E(C) = {D, IP} on a cut that `bag_free` and `key_read_once` both accept (`results/u5_probe_findings.json`). The mechanised statement asks that every static value of the atom is attained on some bag (`Rich1`, and `Rich2` for a two-key atom). The syntax of the atom gives this for an equality match (`rich_eq_match`), for every comparison with an integer constant (`rich1_int_cmp`), for `is_in`, for a membership test in a non-empty set (`rich1_member_iff`) and for every two-key atom (`rich2_any_of_any`); `string-less-than(x, s)` is rich exactly when s is not the least string (`rich1_str_lt_iff`).
2. **Theorem 7 under WIRE v2.0 needs three conditions on the signed store**: the hasOb bits equal the bits of the subtree (an over-approximation breaks the first-carrier semantics), a rule-combining vertex combines rules, and a first-applicable vertex is marked ordered. The compiler satisfies all three; the wire format of v2.0 does not check the third. On a first-applicable page without the flag, under the semantics `all`, the Python, Java and Rust verifiers of v2.0 accept a certificate with the list `ob-R1, ob-R3`, which misses `ob-R5` of the page as written and is not the list `ob-R1` of the policy either (`theorem7_v20_needs_ordered_FA`). **Under WIRE v2.1 two conditions remain** (`Page.ObWF`): `theorem7_v21` and `theorem7'_v21` ask nothing of the flag. Only first-applicable needs document order: the proof uses it nowhere else.
3. **Lemma 1, legacy algorithms.** The four legacy folds agree with Appendix C on the reported decision (NA, P, D, Indeterminate), not value for value: their pseudo-code has a single Indeterminate.
4. **Lemma U2.1** holds for every transitive relation; antisymmetry is not used.
5. **Tier law.** The closed form needs L ≥ 1 or non-empty batches; an empty batch at L = 0 is counted by one side only.
6. **Definition 3.** The pages below a slot in case (H1) need not be counted as occurrences. The Lean occurrence list is contained in that of the reference on 432 of 432 cuts and equal on 350.
7. **Key-read-once does not imply (B1) or (B2)** (U5b). When a two-key atom has one key read and one unread, the unread key has a single occurrence, yet (B1) fails and the cut may be inexact: `theorem4_pair_needs_both_keys_unread`. On the pair vectors 90 of 324 cuts are key-read-once and not bag-free, all of them with a half-read pair, and 36 of these have E(C) ≠ V(C).
8. **Theorem 3(a), the tree form needs non-empty clauses** (U5c). An empty clause is an empty PO set, of value NotApplicable, and deny-overrides ignores NA: the formula with one empty clause is unsatisfiable, yet E(C) = {NA} (`theorem3a_tree_needs_nonempty_clauses`). On the U1 gadget (3 formulas with an empty clause) the tree form gives {NA} or {D, P}, never {D}; the condition form is right on all of them. `theorem3a_tree` holds when every clause has a literal (formulas with an empty clause are mapped to a fixed negative instance, as the paper already does in 3(b*)).
9. **Transparency alone does not stop split view** (U5c). The verifiers of WIRE v2 take the leaf index of the manifest from the bundle. A log that holds two manifests for the same epoch under one checkpoint lets two enforcement points accept different manifests, whatever the hash function (`split_view_without_binding`); on the code of U3 the 10 verifier configurations (Python, Java, Rust; v2.0 and v2.1; with and without a pinned checkpoint) accept both manifests of epoch 7, logged at leaves 7 and 8 under a checkpoint cosigned by 3 of 3 witnesses. Two conditions suffice and are proved (`no_split_view`, `pep_agreement`): the leaf index of an epoch is fixed by the epoch, and |trusted| + f < 2t; with 3 trusted witnesses and threshold 2 this tolerates no corrupt witness.

## 5. What is not mechanised

1. The partial evaluation of a two-key atom with one key read: the checker keeps the static set of such an atom, so a cut with a half-read pair is sound but may be inexact (M3-thm4-pair-gap); a sharper evaluator is not modelled.
2. Theorem 3: the hardness of the source problems (SAT and its bounded-occurrence form, Tovey 1984; VERTEX COVER on cubic graphs and its APX-hardness, Alimonti and Kann 2000; the exists-forall 3DNF, Stockmeyer and Wrathall) and the polynomial running time of the reductions are cited; 3(b) is mechanised for the flat layout with the tests in the condition (the split layouts and the in-target variant are tested, not proved); the linear running time of the tree programme and the 2^f poly corollary are paper arguments.
3. Lemma 4 bounds the number of elements of every bag; re-choosing the values themselves among the constants of the cut and a few fresh values, which a witness of polynomial bit size also needs, is not mechanised.
4. Information theory: the Hartley bound I(H; B | V) <= log2 m of Theorem 2, the data-processing inequality of Corollary 3, and the expected overhead (b - 1) / ln b of the overhead corollary (real analysis).
5. Cryptography is symbolic: collision resistance (CollisionFree, with the domain bytes of WIRE_SPEC section 2), digest width, unforgeability and the injectivity of the page and manifest encodings are hypotheses; Ed25519, the C2SP checkpoint notes and the bit-level iterative algorithms of RFC 9162 sections 2.1.3.2 and 2.1.4.2 are not modelled (the iterative verifiers of U3 are compared with the recursive specification on real SHA-256).
6. The epoch proposition is mechanised for a canonical full k-ary trie of fixed depth; the sparse trie and the bitemporal validity intervals of U2 enter only as leaf values, and the dirty region of the policy index (ancestors or self of the changed vertices) follows from the same congruence of hashes, not restated.
7. The equivalence of the two descriptions of E(C) (worlds with sigma versus the union of V(C[rho])): the second is the definition used here.
8. The fan-out-k layout function of the compiler: the theorems hold for every split layout, so it is not needed.
9. The JSON reader, SHA-256 and the port of verify / exact_set / bag_free / the verdict line in U5Check: executable code, tested, not proved.
10. The wire format itself (binary decoders, signature bytes, the bundle layout): the Lean executable reads certificates at the level of U1; the four-way check compares its verdicts with those of the wire verifiers on the same certificates. The transparency evidence is modelled at the level of hash trees (RFC 9162 inclusion and consistency, EpochCrypto) and checked in the u5c mode on the trees of u3_crypto, not on decoded bundles.

## 6. Differential conformance

`lake exe u5_golden_check <u1_golden_vectors.json> <u5_aux_vectors.json> <out.json> [tiers_offline.json]`

Golden file SHA-256 `d2b5801ad3a4bc35c0242da17079c2caf31c5728220929f33add0776026f6d3a`.

| Section | Checks | Mismatches |
|---|---:|---:|
| `values` | 82 | 0 |
| `folds` | 5,418 | 0 |
| `lemma5` | 1,583 | 0 |
| `proposition6` | 100 | 0 |
| `theorem1` | 731 | 0 |
| `theorem7` | 3,779 | 0 |
| `certificates` | 286 | 0 |
| `theorem4_bag_free` | 3,664 | 0 |
| `header_compiler` | 1,850 | 0 |
| `rule_L` | 22,684 | 0 |
| `closure_bag` | 480 | 0 |
| `tier_law` | 1,913 | 0 |
| **Total** | **42,570** | **0** |

The first seven sections are the seven sections of the golden file of U1. `theorem4_bag_free` repeats the `theorem1` checks on other stores; `header_compiler` compares the headers that `CertHier.mkHdr` computes with the stored ones on 364 slots; `rule_L` compares the U1 obligation test and rule L with `u1_algebra.Cut` and `u3_obl.CutL` on 3,057 cuts, 63 of which only rule L settles.

On the golden file the Lean executable is compared with the Python reference directly, and the Java and Rust verifiers were compared with the same reference in milestone U3: there the four-language agreement is transitive through Python. Section 8 is the direct comparison.

## 7. U5c checks

`lake exe u5_golden_check u5c ../results/u5c_vectors.json out.json` reads the vectors that `src/u5c_make_vectors.py` writes from the Python code of U1 (`u1_reductions`, `u1_search`, `u1_compiler`) and U3 (`u3_crypto`), and runs the functions of `CertHier.Complexity`, `CertHier.Padding` and `CertHier.EpochCrypto` on them: the gadgets as the compiler builds them, `optPages`, `padCount`, `mth` / `inclPath` / `consPath` / `rootFrom` / `consRec` with SHA-256, `maintainStep` / `trieHash` / `dirtyNodes`.

| Section | Content | Checks | Mismatches |
|---|---|---:|---:|
| `theorem3a_cnf` | E(C), V(C) of both CNF gadgets; Theorem 3(a); empty clauses | 280 | 0 |
| `theorem3b_vc` | MIN-CERT optimum (optPages over every key set) = m + 1 + tau = optimal_cut | 120 | 0 |
| `theorem3bstar_qsat` | exists-forall truth; semantic_min_cert of U1; E(C) = {P} on the certificate of n + 2 | 126 | 0 |
| `theorem3c_dp` | optPages = u1_search.min_index_pages (pages, decision); lb_idx | 1,062 | 0 |
| `merkle_rfc9162` | MTH, PATH, PROOF byte for byte with u3_crypto; iterative verdicts = recursive | 5,408 | 0 |
| `theorem2_padding` | padCount = pow2 of U3; frame length; Corollaries 3 and 4 | 2,918 | 0 |
| `epoch_trie` | incremental = rebuild; roots = Python reference; dirty region <= Delta D + 1 | 1,428 | 0 |
| **Total** | | **11,342** | **0** |

The RFC 9162 section compares the recursive specification proved in Lean with the iterative implementation of U3 on 5,408 checks, honest and mutated proofs; the tree programme agrees with `u1_search.min_index_pages` on 354 (request, key set) cases.

## 8. Four-way check under WIRE v2.1 (U5b)

`python -I -B -X utf8 src/u5b_four_way_check.py` builds one list of certificates and gives it to four executables: the Lean executable (`u5_golden_check fourway`, the certificate at the level of U1), and the Python (`v21_verifiers/u3_ref_v21.py`), Java (`javac --release 21`, run on JVM 24.0.2) and Rust (`rustc -O --edition 2021`, rustc 1.96.0) verifiers on the wire v2 bytes of the same certificate. Every implementation prints one verdict line per certificate (reason code, or `0`, the decision and a digest of the obligation list); the lines are compared one by one.

| Group | Certificates | Accepted | Rejected | Reason codes met (the same in the four implementations) |
|---|---:|---:|---:|---|
| golden: 18 certificates and their recorded forgeries | 143 | 18 | 125 | 2 ×36, 5 ×18, 12 ×21, 14 ×15, 15 ×35 |
| fixed cases of U1, three semantics, with mutants | 1,683 | 622 | 1,061 | 2 ×228, 4 ×99, 5 ×138, 10 ×74, 12 ×158, 13 ×15, 14 ×58, 15 ×291 |
| rule L certificates, manifest with and without the flag | 126 | 126 | 0 | — |
| K-Market and GPMS, fan-out 16, with mutants | 240 | 90 | 150 | 2 ×34, 4 ×16, 5 ×32, 10 ×15, 12 ×29, 13 ×11, 14 ×1, 15 ×12 |
| five-rule first-applicable store, with and without the flag | 14 | 6 | 8 | 3 ×8 |
| stores with two-key atoms | 216 | 54 | 162 | 12 ×162 |
| **Total** | **2,422** | | | |

Disagreements under v2.1: **0**. The same stream through the v2.0 verifiers (the Lean prediction `Index.obligations20`, the Python reference of U3, Java and Rust rebuilt from the unchanged sources of U3 and as shipped by U3): 0 disagreements, and 8 lines differ between v2.0 and v2.1, all of them on the first-applicable store without the flag.

| Version | Verifier | Certificate with `ob-R1, ob-R3` | Certificate with `ob-R1` |
|---|---|---|---|
| v2.0 | Lean (prediction, `Index.obligations20`) | **accepted** (`0 D d8796e0c145d6878`) | rejected, code 15 |
| v2.0 | Python `u3_ref` (U3) | **accepted** (`0 D d8796e0c145d6878`) | rejected, code 15 |
| v2.0 | Java, rebuilt from the unchanged U3 source | **accepted** (`0 D d8796e0c145d6878`) | rejected, code 15 |
| v2.0 | Rust, rebuilt from the unchanged U3 source | **accepted** (`0 D d8796e0c145d6878`) | rejected, code 15 |
| v2.0 | Java, class files as shipped by U3 | **accepted** (`0 D d8796e0c145d6878`) | rejected, code 15 |
| v2.0 | Rust, `verifier.exe` as shipped by U3 | **accepted** (`0 D d8796e0c145d6878`) | rejected, code 15 |
| v2.1 | Lean (`Index.obligations`, `Page.faCheck`) | rejected, code 3 | rejected, code 3 |
| v2.1 | Python `u3_ref_v21` | rejected, code 3 | rejected, code 3 |
| v2.1 | Java v2.1 | rejected, code 3 | rejected, code 3 |
| v2.1 | Rust v2.1 | rejected, code 3 | rejected, code 3 |

*Scope.* The Lean executable checks the trusted core (links between pages, the value set, the obligations, the page rule of v2.1). Signatures, transparency evidence and the binary decoders are outside it; they are compared among Python, Java and Rust (U3).

The three v2.1 sources are generated from the v2.0 sources by `src/u5b_make_v21.py` (Java +5/−1 lines, Rust +7/−1); see `v21_verifiers/V21_PATCH.diff` and `v21_verifiers/WIRE_SPEC_v2.1_DELTA.md`.

## 9. Reproducing

```
cd 05_u5_lean_core/lean        # TEMP and TMP must point to an existing directory (build.sh sets D:\DevTools\tmp)
lake build
lake env lean CertHier/AxiomAudit.lean
lake exe u5_golden_check ../../01_u1_theory_compiler/results/u1_golden_vectors.json ../results/u5_aux_vectors.json out.json
lake exe u5_golden_check u5c ../results/u5c_vectors.json out_u5c.json
cd ..
python -I -B -X utf8 src/u5b_make_v21.py check
python -I -B -X utf8 src/u5b_four_way_check.py
python -I -B -X utf8 src/u5c_make_vectors.py
python -I -B -X utf8 src/u5c_probe_findings.py
```
