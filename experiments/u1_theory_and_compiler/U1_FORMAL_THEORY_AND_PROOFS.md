# U1 — Formal Theory and Proofs

**Project.** *Certifying Access Decisions from Partial Evidence in Hierarchical and Bitemporal Policy Stores* (VJCS upgrade, milestone U1 of U7).
**Scope of this file.** Full statements and proofs of Lemma 5, Proposition 6, Theorems 1, 3, 4 and 7, the supporting lemmas, the engine observations that fix the obligation semantics, and a condensed sketch of Theorem 3 sized for the 34-page manuscript.
**Companion code.** `src/u1_algebra.py` (trusted core), `src/u1_compiler.py`, `src/u1_search.py`, `src/u1_engines.py`, `src/u1_reductions.py`; every statement below names the script that checks it, and Section 11 collects the counts.

---

## 0. What is new with respect to Milestone 4 and U0

1. **One algebra for ten families.** The six algorithms of XACML 3.0 and the four legacy forms are presented as folds over finite monoids (Table 1). Theorem 1 is proved once, for any fold that satisfies three axioms; the ten families are instances.
2. **Lemma 5 (NA-strictness).** The header rule of Milestones 1–4 ("a violated lifted constraint seals the subtree to NotApplicable") is sound exactly for the eight families whose empty fold is NotApplicable. For deny-unless-permit and permit-unless-deny it certifies wrong decisions (112 of 1,000 requests on K-Market after one algorithm switch). Two repairs are given; repair (ii) keeps the constraint and attaches a *lifted mask*, and it is never less informative than repair (i).
3. **Proposition 6 (Collapse), corrected.** DUP and PUD are a PO or DO fold followed by a two-valued collapse. The transfer of certificates holds at the level of combined values; at the level of vertex values it needs the target to be fixed, and a three-line counterexample shows that the restriction cannot be dropped. AWS IAM and Cedar are the composition DUP over DO on three values.
4. **Theorem 3 (three complexity classes).** Exact stopping is coNP-complete, the smallest abstract certificate is NP-complete (and has no polynomial-time approximation scheme unless P = NP), and the smallest *exactly decided* certificate is Σ₂ᴾ-complete. For a fixed key set a tree programme is optimal in polynomial time.
5. **Theorem 4 (bag-free exactness).** The read-once condition of U0 is replaced by a weaker one that looks at bags: several atoms may read the same unread key as long as each has a private witness value. On the benchmark traces the share of provably exact cuts rises from 74.8% to 99.6%.
6. **Theorem 7 (obligation-complete certificates).** Certificates carry the obligations and advice of the decision under a witness semantics pinned in the signed manifest. Three semantics are needed in practice, not two: the third one (*first carrier*) is what AuthzForce 21.0.1 computes.
7. **Engine observations.** Five behaviours of the two reference engines were isolated with minimal policies (Section 9): AZ-FC and AZ-TYPE on AuthzForce, D4-O, D13 and the one-sided D8 on Balana.

Notation is fixed in Section 1. Proofs are complete unless a line says otherwise; the only results used from outside are the NP-completeness of VERTEX COVER and of SAT with at most three occurrences per variable, the Σ₂ᴾ-completeness of ∃∀-3DNF, and the APX-hardness of VERTEX COVER on cubic graphs.

---

## 1. Model

### 1.1 Values, requests, atoms

The decision values are V6 = {NA, P, D, IP, ID, IDP}: NotApplicable, Permit, Deny and the three extended Indeterminate values I{P}, I{D}, I{DP} of XACML 3.0, Section 7.10. Two maps are used throughout: ψ sends P to IP, D to ID and fixes the other four values; `swap` exchanges P with D and IP with ID.

A *request* r assigns a bag (a finite multiset of typed values, possibly empty) to every attribute key. A set ξ of keys travels with the access request and is known to the enforcement point; the bags of the remaining keys are held by an attribute store and are disclosed one key at a time through authenticated *support pages*.

An *atom* reads one or two keys and returns T, F or U (Indeterminate). The compiler produces six kinds: `match`, `is_in` and `member` (true when some element of the bag passes a test), `any_of_any` over two bags, and `cmp1`, `bool1` (a test on the single element of a bag, U when the bag does not have exactly one element). An atom over a designator with `MustBePresent` returns U on the empty bag. A *formula* combines atoms with the strong Kleene connectives.

*Assumption R (rich domains).* Every bag is admissible for an unread key, the empty bag included, and for every finite set of constants of a data type there is a value of that type outside the set. Section 5 is the only place where R is used.

### 1.2 Policy trees and the standard semantics

A policy tree has rules at the leaves, policies above rules and policy sets above policies or sets. A vertex v has a target τ_v (a formula, `true` when absent); a rule has an effect e ∈ {P, D} and an optional condition; an inner vertex has a combining algorithm a_v and a flag `ordered`; any vertex may carry obligation and advice expressions, each tied to one effect.

The value ⟦v⟧(r) ∈ V6 follows XACML 3.0:

* **Rule (Table 4).** NA if the target is F; ψ(e) if the target is U; otherwise e, NA or ψ(e) as the condition is T, F or U.
* **Policy and policy set (Tables 6–7).** Let c₀ be the combined value of the children (Section 1.3). Then ⟦v⟧(r) = T7(t, c) where t = τ_v(r), c = F5_v(c₀, r), and T7(F, c) = NA, T7(T, c) = c, T7(U, c) = ψ(c).
* **F5 (Obligation-Indeterminate, Section 7.18).** If c₀ ∈ {P, D} and an expression of v with that effect has an attribute assignment that evaluates to Indeterminate on r, then F5_v(c₀, r) = ψ(c₀); otherwise F5_v(c₀, r) = c₀. The same rule applies to a rule whose value is its effect.

The typing of F5 is not stated in the standard, which says only that the vertex "SHALL be Indeterminate". The typed reading ψ(c₀) is the one AuthzForce implements: permit-overrides over a Deny rule with a failing obligation and a plain Deny rule returns Deny, which a plain or DP-typed Indeterminate would not allow (cases `f5_*`, Section 9).

### 1.3 Ten combining families as folds

**Definition 1 (fold).** A combining family is a tuple a = (S_a, 1_a, ⊕_a, γ_a, φ_a) where (S_a, ⊕_a, 1_a) is a finite monoid, γ_a maps the pair (target value, value) of a child to its *contribution* in S_a, and φ_a : S_a → V6 is the finalisation. The combined value of children c_1, …, c_m is

    comb_a = φ_a( γ_a(t_1, v_1) ⊕_a … ⊕_a γ_a(t_m, v_m) ).

Three axioms are required:

* (F1) ⊕_a is associative with unit 1_a;
* (F2) a child whose target is F contributes the unit: γ_a(F, NA) = 1_a;
* (F3) γ_a depends on the child only through (t, v).

For nine families γ_a ignores t, and we write γ_a(v). A state s is *absorbing* when s ⊕ x = s for every x.

**Table 1.** The ten families.

| Family | States S_a | Unit | ⊕_a | γ_a | φ_a | Absorbing |
|---|---|---|---|---|---|---|
| DO deny-overrides | V6 | NA | join of the order NA < IP < P < IDP < D, NA < ID < IDP | identity | identity | D |
| PO permit-overrides | V6 | NA | the same after `swap` | identity | identity | P |
| FA first-applicable | V6 | NA | x ⊕ y = x if x ≠ NA, else y | identity | identity | every s ≠ NA |
| OOA only-one-applicable | {N, E} ∪ {1:v} | N | N is the unit; any two other states give E | N, E, 1:v for target F, U, T | N ↦ NA, E ↦ IDP, 1:v ↦ v | E |
| DUP deny-unless-permit | V6 | NA | as PO | identity | κ_P: P ↦ P, else D | P |
| PUD permit-unless-deny | V6 | NA | as DO | identity | κ_D: D ↦ D, else P | D |
| LDO_R legacy rule DO | chain NA < IP < P < IDP < D | NA | maximum | ID ↦ IDP, else identity | identity | D |
| LPO_R legacy rule PO | chain NA < ID < D < IDP < P | NA | maximum | IP ↦ IDP, else identity | identity | P |
| LDO_P legacy policy DO | chain NA < P < D | NA | maximum | IP, ID, IDP ↦ D | identity | D |
| LPO_P legacy policy PO | chain NA < IDP < D < P | NA | maximum | IP, ID ↦ IDP | identity | P |

**Lemma 1 (the folds are the standard).** Each row of Table 1 satisfies (F1)–(F3), and comb_a equals the result of the pseudo-code of XACML 3.0 Appendix C.2, C.4, C.6–C.13 on every sequence of child values.

*Proof.* Joins of a semilattice and maxima of a chain are associative, commutative and idempotent with the bottom as unit. The FA operation keeps the leftmost element that differs from NA, which is associative. For OOA, any product with two factors different from N is E on both bracketings. (F2) holds because γ is the identity or a chain map that fixes NA, and N is the OOA contribution of a child with target F. Agreement with Appendix C is a finite statement for each family, because the pseudo-code reads the children only through the Boolean flags it sets; it is checked exhaustively on all sequences of length at most four (test T01). ∎

**Definition 2 (NA-strict).** A family is *NA-strict* when φ_a(1_a) = NA.

Eight families are NA-strict. DUP and PUD are not: φ_DUP(NA) = D and φ_PUD(NA) = P.

### 1.4 The index: pages, slots, headers

Fix a fan-out k ≥ 2. Every vertex of the tree has one *page*. A policy or set v with at most k children has one *slot* per child. With more children the page has k slots (two when k = 2), each pointing to a *split page* that covers a run of consecutive children, and so on recursively; a split page for children c_lo, …, c_hi of v has no target, and its *state* is the partial fold γ(c_lo) ⊕ … ⊕ γ(c_hi) ∈ S_{a_v}. By (F1) the fold of the slot states of a page, taken in order, is the state of the vertex, whatever the layout.

A slot that points to an index vertex x under the fold p (the algorithm of the tree vertex that x contributes to; for the root slot, kept in the signed manifest, there is no fold and contributions are values) carries a *header*

    H = ( h, kind, m, own, lift, lm, ob ).

* h is the SHA-256 hash of the canonical bytes of the page of x.
* m ⊆ S_p is the *static mask*: the abstract contribution set of x (Section 1.5) when no key is known and every slot of x contributes its own mask.
* `own` and `lift` are sets of *constraints*. A constraint is a pair (key, finite value set S); a request r *violates* it when the bag r(key) is non-empty and disjoint from S.
* lm ⊆ S_p is the *lifted mask*, used when a constraint of `lift` is violated.
* ob = (ob_P, ob_D): ob_d = 1 exactly when some vertex of the subtree of x, x included, carries an obligation or advice expression of effect d.

The constraint sets are computed as follows.

* Con_own(v), for a rule or policy v: for every conjunct of τ_v that is a disjunction of conjunctions, each containing an equality match on key k, the pair (k, set of the matched constants).
* cc(p, c), the constraints that force child c to contribute 1_p: Con_own(c), together with Con_lift(c) when c is an inner vertex, a_c is NA-strict and p ≠ OOA.
* Con_lift(v) = Merge{ cc(a_v, c) : c a child of v }, where Merge keeps the keys constrained in every member and takes the union of the value sets.
* For a split page x under p: own = Merge{ cc(p, c) : c a member of x } and lift = ∅.

Three *header modes* differ only in `lift` and `lm`:

* **naive** (Milestones 1–4, U0): cc adds Con_lift(c) for every inner vertex, and lm = {1_p} for every policy slot under p ≠ OOA.
* **(i)**: a vertex that is not NA-strict has lift = ∅; elsewhere lm = {1_p} under p ≠ OOA and lift = ∅ under OOA.
* **(ii)** (default): every policy slot keeps lift = Con_lift(v), and lm is the *lifted mask*

      LM_p(v) = γ_p-image of { T7(t, c) : t ∈ τ̂_v , c ∈ F̂5_v(φ_{a_v}(1_{a_v})) },

  where τ̂_v is the static value set of the target and F̂5_v(c) is {c, ψ(c)} when c ∈ {P, D} and v has an expression of effect c with an assignment that can fail, and {c} otherwise.

### 1.5 Cuts, the abstract value V(C) and the exact value E(C)

A *cut* for a request r is a pair C = (O, Q): O is a set of opened pages that contains the parent of each of its members, and Q is a set of read keys. The *known* keys are ξ ∪ Q, with the bags of r. A slot is *sealed* when its page is not in O.

**Abstract evaluation.** Atoms whose keys are all known take their value; any other atom takes its static set ({T, F}, or {T, F, U} when it can be Indeterminate). Formulas are evaluated on sets, connective by connective. For a slot s under the fold p the *header set* is

* (H1) {1_p} if a constraint of `own` is violated by the known bags;
* (H2) otherwise lm, if s is sealed and a constraint of `lift` is violated;
* (H3) otherwise m, if s is sealed;
* (H4) otherwise the contribution set computed from the opened page: the fold of the header sets of its slots (all products), then φ, F5 (ψ(d) is added to a possible value d ∈ {P, D} when an F5 key of the page is unread, and replaces d when the assignment is known to fail), T7 over the possible target values, and γ_p.

In naive mode (H2) is applied to opened slots as well. V(C) is the header set of the root slot. The checker accepts the decision d when V(C) = {d}.

**Exact evaluation.** A *world* of C is a pair (ρ, σ): ρ gives a bag to every key and agrees with r on the known keys, and σ picks, for every sealed slot reachable through opened pages, one element of its header set under ρ, that is, by (H1)–(H3) with all keys known. The value of a world is obtained by evaluating the opened pages on ρ with the sealed slots contributing σ. E(C) is the set of values of all worlds. Equivalently E(C) is the union of V(C[ρ]) over all ρ, where C[ρ] is C with every key read as in ρ.

E(C) is what a checker that reasons perfectly about the disclosed pages can conclude: it knows the opened pages and the known bags, and of a sealed subtree it knows the header and nothing else.

---

## 2. Lemma 5: NA-strictness and the lifting of constraints

**Lemma 2 (own constraints).** If r violates a constraint of Con_own(v) then τ_v(r) = F, hence ⟦v⟧(r) = NA and v contributes the unit to any parent fold.

*Proof.* Let the constraint (k, S) come from the conjunct δ = δ_1 ∨ … ∨ δ_q of τ_v, where δ_j contains an equality match of k against a constant of S. The bag r(k) is non-empty and misses S, so each of these matches is F (the bag is non-empty, hence `MustBePresent` plays no part). A Kleene conjunction with a false member is F, so every δ_j is F, δ is F and τ_v(r) = F. Tables 4 and 7 give NA, and (F2) gives the unit. ∎

**Lemma 5 (NA-strictness).** Let v be an inner vertex with family a, and let r violate a constraint of Con_lift(v), computed in mode (i) or (ii). Then:

1. every child of v contributes 1_a, and the combined value of v is c₀ = φ_a(1_a);
2. ⟦v⟧(r) = T7(τ_v(r), F5_v(c₀, r));
3. if a is NA-strict then ⟦v⟧(r) = NA whatever the target is; v contributes 1_p to every parent fold p ≠ OOA and N, E or 1:NA to an OOA parent according to its target;
4. if a is DUP (PUD) then c₀ = D (P), and ⟦v⟧(r) is c₀ or ψ(c₀) when the target is T, ψ(c₀) when it is U, and NA only when it is F;
5. in all cases the contribution of v to its parent fold p lies in LM_p(v).

*Proof.* By induction on the height of v. Let (k, S) ∈ Con_lift(v) be violated. By the definition of Merge every child c has a constraint (k, S_c) ∈ cc(a, c) with S_c ⊆ S, and r violates it as well. If (k, S_c) ∈ Con_own(c), Lemma 2 gives ⟦c⟧(r) = NA with target F, a contribution 1_a. Otherwise (k, S_c) ∈ Con_lift(c), and by the definition of cc the vertex c is inner, a_c is NA-strict and a ≠ OOA. The induction hypothesis (item 3) gives ⟦c⟧(r) = NA, and γ_a(NA) = 1_a. This proves item 1, and item 2 is the definition of the semantics. For item 3, c₀ = NA; F5 leaves NA alone and T7(t, NA) = NA for every t because ψ(NA) = NA; the OOA contribution depends on the target only. Item 4 is the same computation with c₀ ∈ {P, D}. For item 5, τ_v(r) ∈ τ̂_v because static atom sets contain every value the atom can take, and F5_v(c₀, r) ∈ F̂5_v(c₀) by the definition of F̂5. ∎

**Corollary 5.1 (the trap).** The naive header rule is unsound as soon as one vertex with a non-empty Con_lift uses DUP or PUD, or has such a vertex as a descendant through which constraints are merged.

*Counterexample.* A policy set S with algorithm DUP, target `true`, and two rules with targets `role = a` and `role = b`; the request holds role = {c}. Then Con_lift(S) = {(role, {a, b})} is violated, both rules are NA, and ⟦S⟧ = φ_DUP(NA) = D. In naive mode the root header set is {NA} by (H2), so the checker accepts NotApplicable for a request the standard denies. On K-Market with the root's child n0 switched to DUP the naive checker accepts a wrong decision on 112 of 1,000 requests; both real engines return the standard decision on every one of them (experiment E1, part `trap`).

**Proposition 5.2 (repair (ii) refines repair (i)).** Identify the cuts of the two modes through the index vertices. For every cut C, V⁽ⁱⁱ⁾(C) ⊆ V⁽ⁱ⁾(C). Consequently every (i)-certificate is a (ii)-certificate, and the smallest certificate under (ii) is never larger.

*Proof.* The two modes produce the same slots, masks, own constraints and hasOb bits. A slot of mode (ii) may have a pair (lift, lm) where mode (i) has none: on a DUP or PUD vertex, and under an OOA parent. For such a slot the header set is lm instead of m in case (H2). Lemma 3 below gives lm ⊆ m. Folds, φ, T7 and γ are applied element-wise, so the header set of every ancestor can only shrink, and so does V. ∎

Measured on the switched policies with the offline prover CERT* (Section 8), k = 16: 4.164 pages under (ii) against 4.266 under (i) on K-Market[n0 → DUP], 1.570 against 1.670 on iTrust3[n0 → DUP], and equal or smaller in all twelve configurations of experiment E2 (six switched policies, k = 2 and k = 16). An online prover can still read more under (ii): constraint-first selection S1 reads the lifted key of the root first (2.057 against 1.673 pages on iTrust3[n0 → DUP]); the decision-first variant S1D removes the effect (1.603).

**Lemma 3 (header invariants).** In modes (i) and (ii): (a) the static mask m of a slot contains the contribution of its vertex on every request; (b) if `own` is non-empty then 1_p ∈ m; (c) if `lift` is non-empty then lm ⊆ m.

*Proof.* (a) By induction on height: static atom sets contain the value of the atom, set evaluation of a formula contains the value of the formula, the masks of the children contain their contributions by induction, so the fold over all products contains the true state, and the remaining steps are element-wise. (b) A constraint of Con_own(v) comes from a conjunct in which every disjunct holds an equality match; the static set of that match contains F, so the static set of the target contains F and the static value set contains NA. For a split slot every member has a constraint, each member's set contains the unit, and so does their fold. A member whose constraint comes from Con_lift is NA-strict with all children constrained, so its fold contains the unit state, its value set contains NA, and NA is contributed whatever the target. (c) When lift is non-empty every child has a constraint in cc, so the unit state belongs to the static fold of v by (b), and c₀ = φ(1) is one of the statically possible combined values. The static mask applies F̂5, T7 over τ̂_v and γ_p to all of them, the lifted mask to c₀ alone. ∎

Lemma 3 is checked on every header of eighteen policy sets (the thirteen XACML benchmarks and the five FACPL normal forms, k ∈ {2, 4, 8, 16}, repairs (i) and (ii)) and of the random policies (test T03).

---

## 3. Theorem 1: soundness for every fold

**Theorem 1.** Let the index be built in mode (i) or (ii) from families that satisfy (F1)–(F3). For every request r and every cut C for r:

    ⟦root⟧(r) ∈ E(C) ⊆ V(C).

In particular a certificate accepted by the checker carries the decision of the standard.

*Proof.* *The true evaluation is a world.* Take ρ = r and let σ(s) be the true contribution of the vertex of s. It belongs to the header set of s under r: in case (H1) by Lemma 2 for a rule or policy, and for a split slot because every member then has a violated constraint in cc and contributes the unit by Lemma 2 or Lemma 5(3); in case (H2) by Lemma 5(5); in case (H3) by Lemma 3(a). Evaluating the opened pages on r with these contributions is the standard semantics, by (F1) for the split pages. Hence ⟦root⟧(r) ∈ E(C).

*E(C) ⊆ V(C).* By the second description of E(C) it suffices to show V(C[ρ]) ⊆ V(C), that is, that reading keys only shrinks header sets. An atom that becomes known takes one value of its static set. A slot that enters case (H1) contributes {1_p}; before, it was in case (H3) with 1_p ∈ m by Lemma 3(b), or in case (H4), where the page target contained the false match of Lemma 2 and so already admitted F, hence NA, hence the unit. A slot that enters case (H2) moves from m to lm ⊆ m. The F5 step replaces {d, ψ(d)} by one of the two. Every other step is the element-wise image of smaller sets. ∎

**Proposition 8 (monotonicity and greedy minimality).** If C ⊆ C′ (more pages opened, more keys read) then V(C′) ⊆ V(C). Consequently one pass of greedy deletion over a certificate, pages from the deepest upwards, returns an inclusion-minimal certificate.

*Proof.* Reading a key shrinks V by the argument above. Opening the page of a sealed slot replaces m, or lm, by the set computed from the page with its slots at their header sets; this set is contained in m because m is the same computation with larger inputs, and in lm when (H2) applied, because a violated lifted constraint puts every slot of the page in case (H1) or (H2) with the unit as its only element (Lemma 5), so the page evaluates to a subset of the lifted mask. For the second claim, suppose the pass could not delete an element x from the current cut C₁, so V(C₁ − x) ≠ {d}. Every later cut C₂ is contained in C₁, hence V(C₂ − x) ⊇ V(C₁ − x) is not {d} either; x stays undeletable. A page with an opened child is never deleted, and its child was examined earlier in the pass. ∎

Proposition 8 concerns the decision test. The obligation test of Section 7 is sound but is not monotone in one corner (opening a split page can replace a decided "the walk ends here" by a question about one of its members), so a greedy pass with obligations in the loop returns a valid certificate that need not be inclusion-minimal.

---

## 4. Proposition 6: collapse

**Proposition 6 (Collapse).** For every sequence of child values,

    comb_DUP = κ_P ∘ comb_PO        and        comb_PUD = κ_D ∘ comb_DO,

where κ_P fixes P and sends the other five values to D, and κ_D fixes D and sends the other five to P. The identity has three consequences for certificates:

1. *(combined values)* for a vertex with given children and any cut, the abstract set of combined values under DUP is the κ_P-image of the one under PO. A cut that fixes the combined value under PO fixes it under DUP; the converse fails, because a cut that only excludes P decides DUP.
2. *(vertex values)* a cut that fixes the target value of a vertex and the state of its PO fold fixes the value of the DUP vertex with the same children, up to the F5 keys of the vertex's own expressions. A cut that certifies the PO vertex **without fixing its target** need not certify the DUP vertex.
3. *(totality)* a DUP or PUD vertex whose target is `true`, and whose own expressions cannot fail, takes only the values P and D; a root of this kind whose static mask is a singleton is certified by the manifest alone, with zero pages.

*Proof.* The PO fold has state P exactly when some child has value P, because P is the top of the order; C.6 returns Permit in that case and Deny otherwise, which is κ_P of the state. The PUD case is the mirror image. Item 1: DUP and PO share S, ⊕ and γ, so the sets of states coincide and only φ differs. Item 3: T7(T, c) = c and the image of κ is {P, D}. Item 2: the value of the DUP vertex is T7(t, F5(κ_P(s))), a function of the target value t, of the PO state s and of the outcome of the assignments of the vertex's own expressions of effect κ_P(s). ∎

*Counterexample for the second sentence of item 2.* A policy set whose target is a match on a `MustBePresent` designator of an unread key, with one child that is NA on the request. Under PO the abstract value set is {NA}, since T7(t, NA) = NA for every t: the target key is not needed. Under DUP the combined value is D and the value set is {D, ID, NA}: the target key must be read (test T04). The same happens with a PO state IP and a target in {T, U}: the PO value set is {IP}, the DUP value set {D, ID}.

**Corollary 6.1 (deny-by-default stores).** The decision procedures of AWS IAM for one account (an explicit Deny wins, otherwise an Allow permits, otherwise the request is implicitly denied) and of Cedar (a satisfied `forbid` wins, otherwise a satisfied `permit` allows, otherwise deny; a policy that errors is skipped) are the value of DUP[ DO[s_1, …, s_n] ] on statements valued in {NA, P, D}, errors contributing NA in Cedar.

*Proof.* The inner fold returns D if some statement denies, otherwise P if some statement permits, otherwise NA; κ_P sends NA to D and keeps the rest. ∎

Two consequences follow for a certified store of such policies. The outer vertex is not NA-strict, so Lemma 5 applies and the header rule must be repair (i) or (ii). A Deny has two different kinds of evidence, a statement that denies (one page) or the absence of any permitting statement (a cut that excludes P on every branch), and Proposition 6(1) says that the second kind is exactly a PO-style refutation. This is a statement about the documented evaluation logic of the two systems; no AWS or Cedar implementation was run.

---

## 5. Theorem 4: bag-free exactness

The abstract evaluator treats the occurrences of an unread key as independent. Theorem 4 says when this costs nothing.

**Definition 3 (occurrences).** Let C be a cut and k an unread key. The *occurrences* of k in C are: (a) every occurrence of an atom that reads k in the target or condition of an opened page, repetitions counted; (b) every assignment expression of an opened page that can fail on k (a `MustBePresent` designator, or a one-and-only); (c) every constraint on k in the `own` or `lift` set of a sealed slot. The own constraints of an opened slot are not occurrences: by Lemma 2 they are implied by the atoms of the opened page.

**Definition 4 (bag-free cut).** A cut is *bag-free* when every unread key k with at least one occurrence of kind (a) or (b) satisfies one of the following.

* (B1) *Pair.* The only occurrence of k is a two-key atom whose other key is different from k, is unread, and has no other occurrence.
* (B2) *Single.* k has exactly one occurrence of kind (a) or (b), a one-key atom or an assignment; if k also has occurrences of kind (c), that occurrence is an *existential* atom (`match`, `is_in` or `member` without `MustBePresent`).
* (B3) *Free.* The occurrences of kind (a) are pairwise distinct existential atoms α_1, …, α_n, n ≥ 2, there is no occurrence of kind (b), every α_i has a *private witness* (a value that satisfies the test of α_i and of no other α_j), and every constraint set S of kind (c) contains, for every i, a value that satisfies no test other than possibly that of α_i.

The condition of U0, *key-read-once* (every unread key has at most one occurrence), implies (B1) or (B2).

**Theorem 4 (bag-free exactness).** Under Assumption R, if C is bag-free then E(C) = V(C). In particular the abstract stopping test is exact on C: E(C) = {d} if and only if V(C) = {d}.

*Proof.* E(C) ⊆ V(C) is Theorem 1. For the converse, V(C) is the set of values obtained by choosing independently (1) a value in the static set of every atom occurrence on unread keys, (2) for every assignment of kind (b), whether it fails, and (3) an element of m for every sealed slot not in case (H1) or (H2) under the known keys, and then evaluating formulas, folds, F5, T7 and γ on these choices; this is how set evaluation proceeds, each occurrence being a separate leaf. It suffices to show that every such joint choice is produced by a world. Keys are treated one at a time, since the bags of different keys are chosen independently and, by (B1)–(B3), each occurrence belongs to one key or to the two keys of one pair.

*Keys with occurrences of kind (c) only.* Give k the empty bag. No constraint on k is violated, so each sealed slot keeps the set it has in V(C) as far as k is concerned.

*(B1).* A two-key atom without `MustBePresent` takes T on two bags that share a matching pair and F on two empty bags; with `MustBePresent` it takes U on an empty bag and F on two non-empty bags without a matching pair, which exist by R.

*(B2).* If k has no sealed constraint, R gives a bag for each static value of the atom: for an existential atom a singleton that passes the test and the empty bag (or, with `MustBePresent`, a singleton that fails it, and the empty bag for U); for `cmp1` and `bool1` a singleton that passes, one that fails, and the empty bag; for an assignment, a singleton (success) and the empty bag (failure). If k has sealed constraints (k, S_1), …, (k, S_q), the occurrence is an existential atom α. For α = F take the empty bag: nothing is violated. For α = T take a witness w of α together with one element of each S_j: α is true because w is in the bag, and no S_j is missed. In both cases every sealed slot is free to take any element of its mask.

*(B3).* Let (b_1, …, b_n) ∈ {T, F}ⁿ be the wanted values. If all are F take the empty bag. Otherwise fix i₀ with b_{i₀} = T and let the bag hold the private witness of every α_i with b_i = T and, for every sealed constraint set S, a value x_S ∈ S that satisfies no test other than possibly that of α_{i₀}. An atom with b_i = T is true through its witness. An atom with b_j = F is false: the witnesses in the bag are private to other atoms, and no x_S satisfies its test since j ≠ i₀. No sealed constraint is violated.

Combining the bags of all keys gives a completion ρ under which every atom occurrence and every assignment has the chosen status and every sealed slot is in case (H3); the choice (3) is then a legal σ. ∎

**Remarks.** (1) The condition is checked on the cut, in time polynomial in its size and in the number of candidate witness values. (2) The typical cut that is bag-free but not key-read-once has two rules that test the same unread attribute against different constants, for example `role = doctor` and `role = nurse`; every constant is a private witness. (3) On the constraint-first traces of the thirteen benchmark sets (1,240 requests, 4,125 intermediate and final cuts, k = 16), 3,085 cuts are key-read-once and 4,109 are bag-free; enumeration of the completions found no request on which an exact checker would stop earlier than the abstract one (experiment E2). On random cuts of random policies with E(C) enumerated (5,760 cuts, of which 3,419 are key-read-once and 3,953 bag-free), no bag-free cut had E(C) ≠ V(C) (test T06).

**The loss is unbounded in general.** Let the condition of a Permit rule be the conjunction of g_i ∨ ¬g_i for n atoms g_i over n distinct unread keys, followed by a Deny rule under FA. The condition is T on every completion, so E(C) = {P} once the policy page and the rule page are open. Set evaluation gives {T, F} for each conjunct as long as its key is unread, so the abstract checker needs all n support pages: n + 2 pages against 2 (experiment E3, family `linear_loss`, n = 4, 8, 12, 16).

---

## 6. Theorem 3: the complexity of stopping and of small certificates

Three decision problems are considered. An instance always contains the pages of the index, the manifest and a request; sizes are measured in bits.

* **EXACT-STOP.** Given a cut C and a value d, is E(C) = {d}?
* **MIN-CERT.** Given d = ⟦root⟧(r) and K, is there a cut with at most K pages (opened index pages plus read support pages) and V(C) = {d}? The index is fixed by the policy and the fan-out; the prover does not choose the layout.
* **SEMANTIC-MIN-CERT.** The same with E(C) = {d}.

**Lemma 4 (small worlds).** If a cut has a world of value v, it has one in which every bag has at most 2·n_k + 2 elements, n_k being the number of occurrences of the key.

*Proof.* Keep, in the bag of each key, one witness for every existential atom that is true, one matching pair element for every true two-key atom, one element of S for every constraint that is not violated, and two further elements if the bag had at least two (so that every one-and-only test keeps its status), one if it had exactly one. Atoms that were false stay false on a sub-bag, violated constraints stay violated on a non-empty sub-bag, and emptiness is preserved. ∎

**Theorem 3.**

**(a)** EXACT-STOP is coNP-complete. It is coNP-hard already for one first-applicable policy with two rules, and for condition-free trees of depth three in which every key occurs at most three times.

**(b)** MIN-CERT is NP-complete for every fixed fan-out k ≥ 2, already for one deny-overrides policy; it has no polynomial-time approximation scheme unless P = NP.

**(b\*)** SEMANTIC-MIN-CERT is Σ₂ᴾ-complete, already for one first-applicable policy with two rules.

**(c)** For a fixed set Q of read keys, the fewest index pages O with V(O, Q) = {d} are found in time linear in the number of pages. Hence MIN-CERT is solvable in time 2^f · poly, f being the number of support keys not in ξ, and in polynomial time when the request carries every attribute.

*Proof of (a).* *Membership.* E(C) is never empty, so E(C) ≠ {d} exactly when some world has a value different from d. By Lemma 4 such a world has polynomial size, and its value is computed in polynomial time. *Hardness.* Let φ be a CNF formula over x_1, …, x_n. Take keys k_1, …, k_n, read x_i as the atom "t ∈ bag(k_i)", and build the policy FA[ rule Permit with condition φ ; rule Deny ]. Let C open the three pages and read no key, and let d = D. A completion gives every x_i either truth value (the bag {t} or the empty bag), no atom can be U, and the value of the world is P when the completion satisfies φ and D otherwise. Hence E(C) = {D} if and only if φ is unsatisfiable. For the second form, replace the condition by a tree: a literal x_i is the policy FA[ rule Permit with target `k_i = t` ; rule Deny ], a literal ¬x_i the same with the two effects exchanged, a clause is the PO set of its literals and φ the DO set of its clauses. Every literal policy is P or D, a clause is P exactly when one of its literals is, and the root is D exactly when some clause is D. With the cut that opens every page and reads nothing, E(C) = {D} if and only if φ is unsatisfiable. SAT stays NP-complete when clauses have at most three literals and every variable occurs at most three times (Tovey, 1984), and the number of occurrences of k_i in the cut is the number of occurrences of x_i. ∎

With one occurrence per key the problem is polynomial by Theorem 4. The case of two occurrences per key is open; for policies of the clause shape above it is polynomial, since SAT with at most two occurrences per variable is.

*Proof of (b).* *Membership.* A cut is a certificate of polynomial size and V is computed in linear time. *Hardness.* Let G be a graph with vertices 1, …, n and edges e_1, …, e_m. Take one key per vertex, and the policy DO[ ρ_1, …, ρ_m, π ] where ρ_j is a Deny rule with condition "c ∈ bag(k_u) and c ∈ bag(k_v)" for e_j = {u, v}, and π is a Permit rule without target or condition. The request holds the bag {z} for every key, so every ρ_j is NA and the decision is P.

*Claim.* A cut has V(C) = {P} if and only if it opens the page of every ρ_j, with the pages above them, and the read keys form a vertex cover of G.

If ρ_j is sealed its header set is its static mask {NA, D} (its atoms sit in the condition, so it has no constraint), and the fold contains D. If ρ_j is open and neither key of e_j is read, both atoms have the set {T, F}, the condition has {T, F} and the rule contributes {NA, D}. If one key of e_j is read, its atom is F, the condition is F and the rule contributes {NA}. The slot of π has the static mask {P} and needs no page. This proves the claim.

Let N(m, k) be the number of index pages that hold or lead to ρ_1, …, ρ_m in the layout of fan-out k; it is computed from m and k in polynomial time. By the claim the smallest certificate has N(m, k) + τ(G) pages, τ(G) being the size of a smallest vertex cover, so G has a cover of size K′ if and only if the instance with K = N(m, k) + K′ is positive. *Approximation.* On cubic graphs τ(G) ≥ m/3 and N(m, k) ≤ 2m + 1, so a certificate within a factor 1 + ε of the optimum reads at most τ(G) + ε(N + τ(G)) ≤ (1 + 7ε + o(1))·τ(G) keys, and a polynomial-time approximation scheme for MIN-CERT would give one for VERTEX COVER on cubic graphs, which is APX-hard (Alimonti and Kann, 2000). ∎

The index pages are not the source of the hardness. Place the two tests of ρ_j in its target instead: the slot of ρ_j then carries the own constraints (k_u, {c}) and (k_v, {c}), a read key violates one of them, the slot is sealed to the unit by (H1), and no rule page is opened. In the flat layout (k > m) the optimum is 1 + τ(G): the policy page and a smallest vertex cover. With split pages the count of index pages depends on the cover, because a key shared by all members of a split page seals that page as a whole. Test T07 checks both forms against brute force.

*Proof of (b\*).* *Membership.* The problem asks for a cut of size at most K such that every world has value d; worlds have polynomial size by Lemma 4, so the problem is in Σ₂ᴾ. *Hardness.* Let Φ = ∃x_1 … x_n ∀y_1 … y_m ψ with ψ a disjunction of terms, each a conjunction of at most three literals. If every term contains a complementary pair of y-literals then Φ is false, and it is mapped to a fixed negative instance. Otherwise take keys p_i and n_i for every x_i and a key q_j for every y_j, and translate literals into atoms: x_i becomes "t ∈ bag(p_i)", ¬x_i becomes "t ∈ bag(n_i)", y_j becomes "t ∈ bag(q_j)" and ¬y_j its negation. Let

    G = ⋀_i ¬( c ∈ bag(p_i) ∧ c ∈ bag(n_i) )        (the guards)

and let Ψ be the translation of ψ. The policy is FA[ rule Permit with condition G ∧ Ψ ; rule Deny ]. The request holds p_i = n_i = {t} for every i and y-bags that satisfy the y-literals of one term without a complementary pair. On the request the guards are true and that term is true, so d = P. Let K = n + 2.

*If Φ is true*, let x\* be a witness. Open the policy page and the Permit rule, and read p_i when x\*_i is true and n_i otherwise: n + 2 pages. In every world the guards are true, because one atom of each guard is known to be F. For the assignment y^ρ that the world gives to the y-atoms, ψ(x\*, y^ρ) holds, so some term has all its literals true; its x-literals are true under x\*, so their atoms read keys of the cut and are known to be true; its y-literals are true in the world. Hence Ψ and the condition are T and the value is P: E(C) = {P}.

*If a cut with at most n + 2 pages has E(C) = {P}*, it opens the policy page, since the root mask {P, D} would otherwise be a set of worlds, and the Permit rule, since its slot would otherwise contribute NA in some world and the Deny rule would decide. For every i it reads p_i or n_i: if both were unread, the world that gives both the bag {c} would falsify the guard and produce D. The budget is then used up: the cut reads exactly one key of each pair and no key q_j. Define x\*_i as true when p_i is read. For an arbitrary assignment β of the y-variables, consider the world that gives the empty bag to every unread key of a pair and encodes β on the q_j. Its value is P, so Ψ is true in it: some term has all its atoms true. An x-atom can be true in this world only on a read key, so the x-literals of the term agree with x\*, and its y-literals are true under β. Hence ψ(x\*, β) holds for every β, and Φ is true. ∎

*Proof of (c).* For a slot s under the fold p let opt(s) be the map from attainable header sets of s to the fewest opened pages in the subtree of s that attain them. A sealed slot offers its header set at cost 0. An opened rule offers the set computed from its page at cost 1. For an opened inner page, the options of the slots are combined left to right by taking the element-wise ⊕ of the sets and adding the costs; the result passes through φ, F5, T7 and γ_p and costs one page more. An option is discarded when another one has a subset of its set at no larger cost; this is safe because every later step is monotone in the set, so the smaller set reaches a singleton whenever the larger one does. The number of different sets is at most 2^|S_p| ≤ 256, hence the work per page is bounded by a constant times its number of slots. The best singleton {d} at the root is the answer. The second claim enumerates the subsets of the free keys; with every attribute in the request no enumeration is needed. ∎

**Proposition 9 (a lower bound and its two parts).** Let lb_idx be the optimum of (c) when all keys are read and lb_sup the size of a smallest key set whose bags fix the decision over all completions of the other keys. Every certificate (O, Q) satisfies |O| ≥ lb_idx and |Q| ≥ lb_sup.

*Proof.* V(O, all keys) ⊆ V(O, Q) = {d} by Proposition 8, which gives the first inequality. E(O, Q) ⊆ V(O, Q) = {d} by Theorem 1, so the decision is the same on every completion of the keys outside Q, which gives the second. ∎

The difference between the optimum and lb_idx + lb_sup therefore splits into an index part and a support part; both are reported in experiment E2.

**What the three classes say.** Checking a certificate is linear. Stopping at the earliest moment at which the opened evidence fixes the decision is coNP-hard, and choosing the smallest evidence with that guarantee is one level higher. The abstract rule gives up exact stopping, which Theorem 4 shows to cost nothing on bag-free cuts, and in exchange the optimisation problem falls to NP and becomes polynomial once the key set is fixed.

---

## 7. Theorem 7: obligation-complete certificates

### 7.1 What the PDP must return

For a decision d ∈ {P, D}, Section 7.18 of the standard returns the obligations and advice of the rules, policies and policy sets "whose effect equals the PDP's decision", restricted to those that were evaluated. An unordered algorithm may stop at any child that settles its result, so the standard admits several answers. An *instance* of an expression on r is the triple (kind, identifier, sorted attribute assignments), a bag-valued designator giving one assignment per element.

**Definition 5 (witness semantics).** For a vertex v with ⟦v⟧(r) = d, the multiset W_μ(v) is the instances of the own expressions of v with effect d, together with W_μ(c) for the *witness children* c of v:

* **μ = first** (document order; the pseudo-code of Appendix C read literally): walk the children in order, take every child of value d, and stop after the first child whose contribution is absorbing (for FA, the first child that is not NA; for OOA, the applicable child).
* **μ = all**: at an ordered vertex as `first`; at an unordered vertex every child of value d.
* **μ = fc** (first carrier): as `first`, except at a vertex that combines *rules* by DO, PO, DUP or PUD, ordered variants included, when d is the overriding effect of the algorithm: the only witness is the first rule of value d that has an expression of effect d; if there is none, no child is a witness.

Under `first`, a vertex that returns its overriding effect has one witness child, the first child with that value, and a vertex that returns the other effect has all children of value d as witnesses. By F5 every vertex of value d has only succeeding assignments, so W_μ is well defined.

Balana 1.2.29 implements `first` up to the deviations of Section 9; AuthzForce 21.0.1 implements `fc`.

### 7.2 The certificate and its check

A certificate is (d, pages, support pages, μ, L). The manifest signed by the policy owner may pin μ; the checker then rejects a certificate without obligations or with another semantics. The checker computes V(C), requires V(C) = {d}, and runs the procedure Ob_μ(C, d) below; it accepts when the procedure returns a multiset and that multiset is L.

**Procedure Ob_μ(C, d)** on a slot s whose vertex is known to have value d in every world:

1. if ob_d(s) = 0, return the empty multiset;
2. if s is sealed, fail (the prover must open it);
3. collect the instances of the own expressions of the page for d; fail if a designator key is unread;
4. for a rule page stop here; otherwise walk the *units* of the page in document order, a unit being a slot, where an opened split page is replaced by its own units and a split slot in case (H1) is skipped. For a unit u with header set K_u, let *maybe* mean that u may have value d and holds an expression for d (ob_d(u) = 1 and γ(d) ∈ K_u; for a sealed split slot, ob_d(u) = 1 and K_u contains γ(d), or differs from {1} when γ(d) is not absorbing), and *sure* mean that u has value d in every world.
   * In the `fc` case, skip a unit with ob_d(u) = 0.
   * If u is not *maybe*: when a stop is possible at u (semantics with a stop, and some element of K_u absorbing), end the walk if every element of K_u is absorbing and fail otherwise; else continue.
   * If u is *maybe* but not *sure*, or is a sealed split slot, fail.
   * Otherwise add Ob_μ(u, d), and end the walk in the `fc` case or when γ(d) is absorbing.

A failure names the slot to open or the key to read, which is how the prover extends the cut.

**Theorem 7 (obligation-complete certificates).** Let C be a cut with V(C) = {d}, d ∈ {P, D}, on an index whose pages carry the expressions and whose headers carry the hasOb bits.

1. *(Soundness.)* If Ob_μ(C, d) returns L, then W_μ(root) = L on every request that agrees with r on the known keys, r included. An accepted certificate therefore carries exactly the instances that the semantics μ prescribes: none can be removed, added or exchanged.
2. *(Completeness.)* For every request with decision d ∈ {P, D} the cut can be extended until the procedure returns; the honest prover does so by following the failure hints.
3. *(Pruning.)* A subtree whose header has ob_d = 0 is never opened for the sake of obligations.
4. *(F5.)* With the F5 step in the abstract evaluation, V(C) = {d} implies that every own expression met by the procedure succeeds on every world; an assignment that can fail on an unread key keeps ψ(d) in the value set and forces the key to be read before the decision is certified.

*Proof.* (4) An expression of effect d on a page whose vertex may have value d adds ψ(d) to the abstract set while one of its fallible keys is unread, and replaces d by ψ(d) when the known bag fails. A vertex met by the procedure is *sure*, so neither happens.

(1) By induction on the recursion, with the invariant that the vertex of s has value d in every world; it holds at the root because V(C) = {d}, and at a recursive call because the unit is *sure*. Step 1 is correct because ob_d = 0 states that the subtree holds no expression of effect d, so W_μ contributes nothing from it whatever the witnesses are. Step 3 returns the instances of the vertex, which depend on the read bags only. In step 4 the walk visits the children of the vertex in document order: a split page is not a vertex and its members are children of the same vertex, and a split slot in case (H1) has only members of value NA, which are neither witnesses nor absorbing. Consider a unit u. By Theorem 1 its true contribution lies in K_u in every world. If u is not *maybe*, then either its value differs from d in every world (γ(d) ∉ K_u, and for a sealed split slot no member can have value d: a member of absorbing contribution γ(d) would make the state γ(d), and a member of value d makes the state different from the unit) or its subtree has no expression for d; in both cases it adds no instance. Whether the walk of Definition 5 stops at u is the same in every world when all elements of K_u are absorbing, or none is; the procedure fails in the mixed case. If u is *maybe* and *sure*, it is a witness child in every world and the recursive call returns its instances by induction; the walk then stops exactly when Definition 5 says so, since the contribution of u is γ(d). In the `fc` case the walk of Definition 5 ignores rules without an expression for d and ends at the first rule of value d among the others; the procedure skips the same units, passes over a carrier whose value is not d in any world, fails on a carrier whose value is undetermined, and ends at the first *sure* carrier.

(2) Each failure asks for a page or a key that is not yet in the cut. When all pages are open and all keys read, every header set is a singleton, every unit is either *sure* or not *maybe*, and no failure can occur.

(3) is step 1. ∎

### 7.3 The attack surface A5 (obligation suppression)

Three ways of dropping a duty without changing the decision exist, and each is closed by one part of the construction.

* **A5-a, decision-only certificates.** A certificate of Milestones 1–4 authenticates the decision alone, so a prover can strip the obligations of a Permit. In experiment E10 the decision-only format is accepted on 9,006 certificates, 6,777 of which have a non-empty duty set that nothing authenticates. With μ pinned in the manifest the 9,006 are rejected.
* **A5-b, choice of witness.** At an unordered vertex the standard admits several witness sets. On K-Market `first` and `all` differ on 94 of 721 Permit or Deny decisions. Pinning μ removes the choice: a certificate that claims another semantics is rejected (9,006 of 9,006).
* **A5-c, hidden witness.** A prover that keeps the page of the witness sealed and claims the empty set, or the set of another child, is rejected because the procedure fails on a *maybe* unit (5,645 + 5,645 attempts).

Over all forgeries of E10 (dropped, stripped, spurious, exchanged, hidden, other semantics), 52,180 of 52,180 are rejected and the 18,012 honest certificates are accepted.

### 7.4 Cost

With the hasOb bits the extra pages for obligations are bounded by what the witness walk needs. On the five FACPL e-health sets every Permit or Deny carries an obligation (87 of 87 on epSOS, 355 of 355 on the other four), and the mean extra cost under `first` at k = 16 is 1.00 to 1.04 pages with the bits and 2.00 to 2.97 without. On K-Market the duties are advice on 410 of 721 decisions, found on pages already open: 0.00 extra pages with the bits, 0.43 without. The semantics `all` costs more at unordered vertices (K-Market: 0.83 with bits, 1.27 without).

**What the bits reveal.** The two hasOb bits of a header are functions of the signed store alone. They are fixed for an epoch, they are the same for every request, and whoever may fetch the page that holds a header sees them together with the mask. They carry no information about a request. The bound of Theorem 2 (a certificate padded to the next power of two in pages, each page padded to B_max, reveals at most log₂ m bits through its length) depends on the number of size classes and not on what the pages hold, so it is unchanged; the pages that the witness walk adds are counted before the padding is applied.

---

## 8. Selection, fan-out and the distance to the optimum

The provers share the stopping test V(C) = {d}; Theorem 1 makes each of them sound whatever it selects.

* **S1** (constraint-first) reads an unread key that the header of a sealed slot constrains before it opens the slot.
* **S1D** (decision-first root) is S1 except that the root page is opened before any key of the root header is read.
* **S1H** uses one bit in the manifest to choose between the two per policy.
* **CERT\*** is the offline prover: the smaller of the greedy deletions of the S1 and S1D certificates. It runs in polynomial time and returns an inclusion-minimal certificate by Proposition 8.
* **OPT** is the optimum of Theorem 3(c) over all key subsets, **LB** the bound of Proposition 9.

Findings of experiment E2 (thirteen sets, k ∈ {2, 4, 8, 16}, mode (ii)):

1. *The iTrust3 gap of U0 is a root effect.* At k = 16, S1 needs 1.950 pages and the optimum 1.463 (+33.3%); S1D needs 1.497 (+2.3%). On iTrust3-5 the gap falls from 10.3% to 2.9%, on iTrust3-10 from 10.1% to 3.4%. S1D is not uniformly better: on Continue-A it needs 9.367 pages against 9.327. The manifest bit of S1H, calibrated on the first half of the requests, selects the better of the two on the second half in 51 of 52 configurations.
2. *The polynomial offline prover is optimal almost everywhere.* CERT\* equals OPT in 47 of 52 configurations and is within 0.64% in the other five (Fedora at k = 2 and 8, Continue-A at k = 2, 8, 16).
3. *The optimum is close to the lower bound.* At k = 16 the mean difference OPT − LB is 0.000 pages on five sets and at most 1.02 pages (GPMS); its index part is at most 0.30 pages.
4. *Fan-out trades pages for bytes.* From k = 2 to k = 16 the certificate shrinks in pages on every set whose certificate is not empty (K-Market 6.488 → 4.546, Fedora 8.286 → 3.626, Continue-A 14.620 → 9.127 for OPT), and round trips fall with it, but pages grow, and the padded size of Theorem 2 rises on some sets (K-Market 3,541 → 4,704 bytes, Continue-A 19,494 → 38,463) while it falls on others (Pluto 28,232 → 23,925, GPMS 82,728 → 40,558).
5. *Collapse at work.* On conference3 with the root switched to PUD the static root mask is {D}: the last child is an unconditional Deny, the fourteen other children have masks inside {P, IP, NA}, and the collapse κ_D leaves one value. Every request is certified by the manifest alone, with zero pages.
6. *Rule F5 has a price, and only where obligations compute.* GPMS is the one benchmark whose obligation expressions read attributes. With pages that carry these expressions every strategy pays 0.100 page per request more than the U0 figures (which were measured without them), and the exhaustive baseline B0 pays 0.400: the certificate has to show that no assignment of the decision fails. Recomputed without the expressions, the U0 figures come back to the third decimal on all 44 configurations (test T11).

---

## 9. Engine observations

Each observation was isolated with a minimal policy (generated by `src/u1_cases.py`, files under `work/cases/`), and is part of the engine profile against which experiment E1 compares the two engines.

**AZ-FC (AuthzForce 21.0.1, first carrier).** A policy that combines rules by DO, PO, DUP or PUD, ordered variants included, and returns its overriding effect d, returns the obligations of the first rule of value d *that has an expression for d*. With rules [R1: Permit, no obligation; R2: Permit, obligation B] under permit-overrides, AuthzForce returns {B} and Balana returns the empty set. The behaviour is absent at policy-combining vertices and under first-applicable; a rule that only holds an expression for the other effect is not a carrier, and a carrier whose assignment fails is IP or ID and is passed over.

**AZ-TYPE (AuthzForce 21.0.1, type of a nested Indeterminate).** An Indeterminate{P} or Indeterminate{D} that the combining algorithm of a Policy or PolicySet returns leaves that vertex as Indeterminate{DP}, provided the target of the vertex matches. A parent with permit-overrides over [a child of value Deny, a policy whose only rule is a Deny rule with an Indeterminate condition] returns Indeterminate where Appendix C.4 returns Deny; the mirror case under deny-overrides returns Indeterminate instead of Permit. The type is kept in three places: inside one policy (rule level); at a vertex whose own target is Indeterminate, where Table 7 is applied to the standard value of the children (so a policy with an Indeterminate target *and* an Indeterminate Deny rule is ID, not IDP); and when the Indeterminate comes from a failing obligation of the vertex itself (F5). The second exception was found by the differential fuzzer after the first version of the profile had passed 29,561 of 29,562 requests.

**D4-O (Balana 1.2.29, obligations lost under deny-overrides).** Under XACML 3.0 deny-overrides policy combining Balana returns Deny as soon as a child has an Indeterminate target (deviation D4 of Milestone 1). The Deny is created by the algorithm and carries no obligations. When a later child denies, the decision agrees with the standard but the obligations and advice of that child do not reach the enforcement point. A requester who withholds an attribute tested with `MustBePresent` in the target of an earlier sibling suppresses, for example, an audit obligation attached to the Deny.

**D13 (Balana 1.2.29, failing assignments).** An obligation whose assignment expression is Indeterminate is returned without that assignment, and the decision stays Permit or Deny, where Section 7.18 requires Indeterminate.

**D8 is one-sided (Balana 1.2.29; a correction to the Milestone 1 profile).** Under XACML 3.0 deny-overrides policy combining Balana returns Indeterminate{D} for the pairs (Indeterminate{D}, Permit) and (Indeterminate{D}, Indeterminate{P}), where Appendix C.2 returns Indeterminate{DP}: this is deviation D8 of Milestone 1. Milestone 1 assumed the mirror image under permit-overrides. The engine does not mirror it: on (Indeterminate{P}, Deny) and (Indeterminate{P}, Indeterminate{D}) Balana's permit-overrides returns Indeterminate{DP}, as C.4 does. The two predictions are in the same decision class, so the Milestone 1 parity counts (which compare decisions) stand; the difference is visible only in the extended status that Balana reports and in a parent that combines the result further.

**Fail-open under PUD.** By F5 a Deny rule with a failing obligation has value ID, and permit-unless-deny then returns Permit. AuthzForce follows the standard here and returns Permit; Balana returns Deny through D13. The mirror case under DUP turns a Permit into a Deny (fail-safe).

---

## 10. Condensed sketch of Theorem 3 for the manuscript

> **Theorem 3.** (a) Deciding whether the pages of a cut fix the decision on every completion of the unread attributes (EXACT-STOP) is coNP-complete. (b) Deciding whether a decision has an abstract certificate of at most K pages (MIN-CERT) is NP-complete for every fixed fan-out, and has no polynomial-time approximation scheme unless P = NP. (b\*) With exact instead of abstract evaluation the problem is Σ₂ᴾ-complete. (c) For a fixed set of read keys a smallest set of index pages is found by a tree programme in linear time.
>
> *Sketch.* (a) A world that yields another value is a polynomial witness against exact stopping, since a bag needs at most two elements per occurrence of its key. For hardness, read a variable x_i as "t ∈ bag(k_i)" and take the policy first-applicable[Permit if φ; Deny] with every page open and no key read: the cut is exactly decided to Deny if and only if the CNF φ is unsatisfiable. (b) Take one Deny rule per edge {u, v} of a graph, with condition "c ∈ bag(k_u) and c ∈ bag(k_v)", followed by a Permit rule under deny-overrides, on a request whose bags avoid c. A cut certifies Permit exactly when every Deny rule is open and the read keys cover every edge, so the optimum is a layout constant plus the vertex cover number; on cubic graphs the constant is linear in the cover number, which transfers APX-hardness. (b\*) For ∃x∀y ψ with ψ in 3-DNF, use two keys p_i, n_i per x_i, one key per y_j, and the condition ⋀_i ¬(c ∈ p_i ∧ c ∈ n_i) ∧ ψ′, where ψ′ reads x_i as "t ∈ p_i" and ¬x_i as "t ∈ n_i". With n + 2 pages a cut must open the policy and the rule and read one key of every pair, which is a choice of x; it is exactly decided if and only if ψ holds for every y. (c) Each slot offers a Pareto set of (contribution set, pages) pairs; there are at most 2⁸ sets, and the fold of the options of a page is monotone, so dominated options can be dropped. ∎
>
> The abstract test V(C) = {d} of Cert-Hier is therefore a deliberate choice: it is checked in linear time, it is exact on bag-free cuts (Theorem 4), and it places the search for small certificates in NP rather than in Σ₂ᴾ.

---

## 11. Verification map

Every statement of this file is exercised by `test_u1_all.py` (one command, 13 tests, 1,245,023 checks, all passing) or by an experiment whose output is stored under `results/`. A test checks a statement on finite instances; it does not replace the proofs above.

| Statement | Checked by | What is checked | Checks |
|---|---|---|---|
| Table 1, Lemma 1 (ten folds) | T01 | every fold against the pseudo-code of Appendix C on all sequences of at most four values (three for only-one-applicable, with targets); unit, associativity and absorption on the reachable states; Tables 4 and 7 | 17,513 |
| Lemma 2, Lemma 5, Corollary 5.1 | T02, E1 `trap` | own and lifted constraints on 160 random policies and five benchmarks; the trap policy (naive headers accept a wrong NotApplicable with zero pages, repairs (i) and (ii) reject it); the wrong-decision counts of U0 | 888,602 |
| Lemma 3 | T03 | unit ∈ m when own ≠ ∅, lm ⊆ m, lm ≠ ∅ on 28,038 slots | 50,288 |
| Proposition 6, Corollary 6.1 | T04 | both identities on all sequences of at most five values; the counterexample; IAM / Cedar on all sequences of at most six statements; the zero-page PUD root | 20,258 |
| Theorem 1, Proposition 8 | T05, E1 | standard value in E(C) ⊆ V(C) on random cuts; antitonicity; four provers; inclusion-minimal deletion; under naive headers the standard value falls outside V(C) on 75 of 5,760 cuts | 73,996 |
| Theorem 4 | T06, E2 | bag-free ⇒ E(C) = V(C); key-read-once ⇒ bag-free; the tautology family | 28,340 |
| Theorem 3 (a), (b), (b\*), (c) | T07, E3 | each reduction against brute force (CNF in both forms, VERTEX COVER in both forms and two fan-outs, ∃∀-DNF); the tree programme against enumeration of all parent-closed page sets | 1,191 |
| Proposition 9 | T08, E2 | both parts of the bound on optimal cuts; LB ≤ OPT ≤ CERT\* ≤ min(S1, S1D) in 52 configurations | 232 |
| Theorem 7, Section 7.3 | T09, E10 | fixed obligations on every completion for three semantics, with and without the bits; provers; 40,724 forged certificates, 0 accepted | 159,386 |
| Section 9 | T10, E1 | the Balana port against the sealed Milestone 1 function; both engines (live) on 63 fixed cases; E1: 33,585 AuthzForce and 35,547 Balana answers against the profiles | 2,456 |
| Section 8 (U0 figures) | T11 | 44 configurations of U0 | 227 |
| Result files, golden vectors | T12 | E1, E2, E3, E10 summaries; the golden vectors regenerated byte for byte; stored certificates verified from the file alone | 2,515 |
| Seal | T13 | bytecode switch in every script; no `__pycache__`; the 6,505 sealed files unchanged | 19 |

**Engine parity (experiment E1).** AuthzForce 21.0.1 agrees with its profile (standard + AZ-TYPE, obligations by `fc`) on 33,585 of 33,585 decisions and 15,408 of 15,408 obligation sets. Balana 1.2.29 agrees with its profile (D1–D13, D4-O, one-sided D8) on 35,547 of 35,547 decisions, extended Indeterminate type included, and 16,895 of 16,895 obligation sets. The profiles differ from the standard on 48 and 871 of these decisions. Cert-Hier returns the standard decision and the standard obligations on 54,000 of 54,000 runs, each with an accepted certificate.

**What is not checked by machine.** The membership proofs of Theorem 3 (Lemma 4), the transfer of APX-hardness, and the induction of Theorem 7 are paper proofs; the tests cover their statements on small instances only. Corollary 6.1 is a modelling statement about the documented evaluation rules of AWS IAM and Cedar. The Lean 4 development of milestone U5 is planned for Table 1, Lemma 5, Proposition 6 and the valuation form of Theorem 1; `results/u1_golden_vectors.json` holds the finite tables it has to reproduce.
