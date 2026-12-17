/-
  CertHier.Collapse — Proposition 6 (Collapse) and Corollary 6.1 (deny-by-default stores)
  (U1, Section 4).

      comb_DUP = κ_P ∘ comb_PO          comb_PUD = κ_D ∘ comb_DO

  with the three consequences for certificates, the counterexample that shows why item 2
  needs the target to be fixed, and the reading of AWS IAM and Cedar as DUP ∘ DO.
-/
import CertHier.Refine

namespace CertHier

/-! ## The two identities -/

/-- **Proposition 6, first identity**, for every sequence of children. -/
theorem collapse_DUP (xs : List ChildInput) : comb .DUP xs = kappaP (comb .PO xs) := by
  rw [comb_eq_combV .DUP (by decide), comb_eq_combV .PO (by decide), combV_DUP, combV_PO]
  rfl

/-- **Proposition 6, second identity**, for every sequence of children. -/
theorem collapse_PUD (xs : List ChildInput) : comb .PUD xs = kappaD (comb .DO xs) := by
  rw [comb_eq_combV .PUD (by decide), comb_eq_combV .DO (by decide), combV_PUD, combV_DO]
  rfl

/-- κ_P fixes P and sends the other five values to D; κ_D is the mirror image. -/
theorem kappa_tables :
    (∀ v, kappaP v = if v = .P then .P else .D) ∧ (∀ v, kappaD v = if v = .D then .D else .P) ∧
    (∀ v, kappaP v = .P ∨ kappaP v = .D) ∧ (∀ v, kappaD v = .P ∨ kappaD v = .D) := by decide

/-! ## Item 1: combined values -/

theorem op_DUP_eq_PO : op .DUP = op .PO := by funext x y; rfl
theorem op_PUD_eq_DO : op .PUD = op .DO := by funext x y; rfl

theorem foldSets_DUP (sets : List (List St)) : foldSets .DUP sets = foldSets .PO sets := by
  unfold foldSets; rw [op_DUP_eq_PO]; rfl

theorem foldSets_PUD (sets : List (List St)) : foldSets .PUD sets = foldSets .DO sets := by
  unfold foldSets; rw [op_PUD_eq_DO]; rfl

theorem final_DUP (s : St) : final .DUP s = kappaP (final .PO s) := rfl
theorem final_PUD (s : St) : final .PUD s = kappaD (final .DO s) := rfl

/-- **Proposition 6(1), combined values.**  For any slot sets (any children, any cut) the
abstract set of combined values under DUP is the κ_P-image of the one under PO, and
likewise for PUD and DO. -/
theorem proposition6_1 (sets : List (List St)) :
    SetEq (img (final .DUP) (foldSets .DUP sets)) (img kappaP (img (final .PO) (foldSets .PO sets))) ∧
    SetEq (img (final .PUD) (foldSets .PUD sets)) (img kappaD (img (final .DO) (foldSets .DO sets))) := by
  constructor
  · intro x
    rw [foldSets_DUP]
    simp only [mem_img]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
  · intro x
    rw [foldSets_PUD]
    simp only [mem_img]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩

/-- A cut that fixes the combined value under PO fixes it under DUP. -/
theorem proposition6_1_transfer (sets : List (List St)) (c : V6)
    (h : SetEq (img (final .PO) (foldSets .PO sets)) [c]) :
    SetEq (img (final .DUP) (foldSets .DUP sets)) [kappaP c] :=
  (proposition6_1 sets).1.trans (img_single h)

/-- The converse fails: a cut that only excludes P decides DUP but not PO. -/
theorem proposition6_1_converse_fails :
    ∃ sets : List (List St),
      SetEq (img (final .DUP) (foldSets .DUP sets)) [.D] ∧
      ¬ ∃ c, SetEq (img (final .PO) (foldSets .PO sets)) [c] := by
  refine ⟨[[.v .NA, .v .D]], ?_, ?_⟩
  · have : img (final .DUP) (foldSets .DUP [[.v .NA, .v .D]]) = [.D] := by decide
    rw [this]; exact SetEq.refl _
  · rintro ⟨c, hc⟩
    have h1 : V6.NA ∈ img (final .PO) (foldSets .PO [[.v .NA, .v .D]]) := by decide
    have h2 : V6.D ∈ img (final .PO) (foldSets .PO [[.v .NA, .v .D]]) := by decide
    have e1 := hc.mem_single h1
    have e2 := hc.mem_single h2
    rw [← e1] at e2; cases e2

/-! ## Item 2: vertex values -/

/-- **Proposition 6(2), vertex values.**  A cut that fixes the target value t of a vertex and
the state s of its PO fold fixes the value of the DUP vertex with the same children up to
the F5 keys of its own expressions: every abstract (target, value) pair is
(t, T7(t, c)) with c ∈ F̂5(κ_P(φ_PO(s))); without own expressions the pair is unique. -/
theorem proposition6_2 (K : Known) (obs : List ObExpr) (tvs : List T3) (states : List St) (t : T3)
    (s : St) (ht : SetEq tvs [t]) (hs : SetEq states [s]) :
    (∀ x ∈ pairsOf none tvs (policyVT K .DUP obs states),
        ∃ c ∈ f5Choices K obs (kappaP (final .PO s)), x = (t, table7 t c)) ∧
    (obs = [] → SetEq (pairsOf none tvs (policyVT K .DUP obs states))
        [(t, table7 t (kappaP (final .PO s)))]) := by
  have hvT : ∀ v ∈ policyVT K .DUP obs states, v ∈ f5Choices K obs (kappaP (final .PO s)) := by
    intro v hv
    unfold policyVT at hv
    rw [mem_f5Set] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [mem_img] at hw
    obtain ⟨s', hs', rfl⟩ := hw
    rw [hs.mem_single hs'] at hv
    exact hv
  constructor
  · intro x hx
    unfold pairsOf at hx
    rw [mem_prod2] at hx
    obtain ⟨t', ht', v, hv, rfl⟩ := hx
    rw [ht.mem_single ht', valGiven_policy]
    exact ⟨v, hvT v hv, rfl⟩
  · intro hobs
    subst hobs
    have h1 : SetEq (policyVT K .DUP [] states) [kappaP (final .PO s)] := by
      unfold policyVT
      intro v
      rw [mem_f5Set]
      simp only [mem_img, List.mem_singleton]
      constructor
      · rintro ⟨w, ⟨s', hs', rfl⟩, hv⟩
        rw [hs.mem_single hs'] at hv
        have : f5Choices K [] (final .DUP s) = [final .DUP s] := by
          cases final .DUP s <;> simp [f5Choices, f5KnownFail, f5Unread]
        rw [this] at hv
        simp only [List.mem_singleton] at hv
        rw [hv]; rfl
      · rintro rfl
        refine ⟨_, ⟨s, hs.single_mem, rfl⟩, ?_⟩
        have : f5Choices K [] (final .DUP s) = [final .DUP s] := by
          cases final .DUP s <;> simp [f5Choices, f5KnownFail, f5Unread]
        rw [this]; simp [final_DUP]
    have := prod2_single (f := fun t v => (t, valGiven none t v)) ht h1
    simpa [pairsOf, valGiven_policy] using this

namespace CollapseCex

/-- A match on key 1 with MustBePresent (the unread key of the counterexample). -/
def mbpMatch : Fm :=
  .atom { kind := .match, fn := .eq, consts := [.int 9], k0 := 1, k1 := 1,
          mbp0 := true, mbp1 := false, cf := false }

/-- A policy set of family `a` whose target is a MustBePresent match on key 1, over one
first-applicable policy with a Permit rule `key 0 = 5`. -/
def tree (a : Alg) : Page :=
  .policy 0 a false false mbpMatch []
    (.cons default (.policy 1 .FA true true .tt []
      (.cons default (.rule 2 .P (Trap.keyIs 0 5) none []) .nil)) .nil)

/-- The request holds key 0 = {7}; key 1 is absent. -/
def req : Req := fun k => if k = 0 then [.int 7] else []

/-- Every page open, key 0 read, the target key 1 unread. -/
def cut : Cfg :=
  { K := fun k => if k = 0 then some [.int 7] else none, o := fun _ => true, naive := false }

theorem agrees : Agrees cut.K req := by
  intro k b h
  simp only [cut] at h
  split at h
  · rename_i hk; subst hk; simpa [full, req] using h
  · cases h

/-- Under PO the cut certifies NotApplicable: T7(t, NA) = NA for every t, so the target key
is not needed. -/
theorem po_certified : (Index.build .ii (tree .PO)).V cut = [.v .NA] := by decide

/-- Under DUP the same cut is undecided: the value set is {D, ID, NA}. -/
theorem dup_undecided : (Index.build .ii (tree .DUP)).V cut = [.v .D, .v .NA, .v .ID] := by decide

theorem po_standard : (Index.build .ii (tree .PO)).value req = .NA := by decide
theorem dup_standard : (Index.build .ii (tree .DUP)).value req = .ID := by decide

end CollapseCex

/-- **Proposition 6(2), the restriction cannot be dropped.**  There is a cut that certifies
the PO vertex without fixing its target and does not certify the DUP vertex with the same
children. -/
theorem proposition6_2_counterexample :
    ∃ (mk : Alg → Page) (c : Cfg) (r : Req), Agrees c.K r ∧ c.naive = false ∧
      (Index.build .ii (mk .PO)).accepts c .NA ∧
      ¬ ∃ d, (Index.build .ii (mk .DUP)).accepts c d := by
  refine ⟨CollapseCex.tree, CollapseCex.cut, CollapseCex.req, CollapseCex.agrees, rfl, ?_, ?_⟩
  · show SetEq ((Index.build .ii (CollapseCex.tree .PO)).V CollapseCex.cut) _
    rw [CollapseCex.po_certified]; exact SetEq.refl _
  · rintro ⟨d, hd⟩
    have hd' : SetEq ((Index.build .ii (CollapseCex.tree .DUP)).V CollapseCex.cut) [.v d] := hd
    rw [CollapseCex.dup_undecided] at hd'
    have e1 := hd'.mem_single (by simp : St.v .D ∈ [St.v .D, .v .NA, .v .ID])
    have e2 := hd'.mem_single (by simp : St.v .NA ∈ [St.v .D, .v .NA, .v .ID])
    have e3 := e1.trans e2.symm
    cases e3

/-- The same happens with a PO state I{P} and a target in {T, U}: the PO value is I{P} in
both cases, the DUP values are D and I{D}. -/
theorem proposition6_2_IP :
    table7 .T (final .PO (.v .IP)) = .IP ∧ table7 .U (final .PO (.v .IP)) = .IP ∧
    table7 .T (final .DUP (.v .IP)) = .D ∧ table7 .U (final .DUP (.v .IP)) = .ID := by decide

/-! ## Item 3: totality and zero-page certificates -/

/-- **Proposition 6(3), totality.**  A DUP or PUD vertex whose target is `true` and whose
own expressions do not fail takes only the values P and D. -/
theorem proposition6_3 (ρ : Req) (pid : Nat) (a : Alg) (ord rc : Bool) (obs : List ObExpr)
    (slots : Slots) (ha : a = .DUP ∨ a = .PUD) (hP : f5Fail ρ obs .P = false)
    (hD : f5Fail ρ obs .D = false) :
    (Page.policy pid a ord rc .tt obs slots).value ρ = .P ∨
    (Page.policy pid a ord rc .tt obs slots).value ρ = .D := by
  simp only [Page.value, Page.tv, policyVal, Fm.eval, valGiven, f5On, hP, hD]
  rcases ha with rfl | rfl
  · rcases (kappa_tables.2.2.1 (foldSt .DUP (Slots.csts ρ .DUP slots)).toV) with h | h
    · left; show f5 false false (kappaP _) = .P; rw [h]; rfl
    · right; show f5 false false (kappaP _) = .D; rw [h]; rfl
  · rcases (kappa_tables.2.2.2 (foldSt .PUD (Slots.csts ρ .PUD slots)).toV) with h | h
    · left; show f5 false false (kappaD _) = .P; rw [h]; rfl
    · right; show f5 false false (kappaD _) = .D; rw [h]; rfl

/-- **Proposition 6(3), zero pages.**  A root whose static mask is a singleton {d} is
certified by the manifest alone: on every cut — the one with zero pages and no support key
included — V(C) = {d}, and d is the standard decision of every request. -/
theorem mask_singleton_certifies (ix : Index) (hv : ix.Valid) (d : V6)
    (hm : SetEq ix.rootHdr.mask [.v d]) (c : Cfg) (hn : c.naive = false) :
    ix.accepts c d ∧ ∀ r : Req, ix.value r = d := by
  have hstatic : ix.V staticCfg = ix.rootHdr.mask := by
    simp only [Index.V, slotSet, headerSet, staticCfg, not_violated_none]
    simp
  have hsub : ix.V c ⊆ ix.rootHdr.mask := by
    rw [← hstatic]; exact ix.V_mono hv (staticCfg_le c hn)
  have hval : ∀ r : Req, ix.value r = d := by
    intro r
    have := ix.value_mem_V hv staticCfg rfl r (Known.none_le _)
    rw [hstatic] at this
    exact St.v.inj (hm.mem_single this)
  refine ⟨?_, hval⟩
  unfold Index.accepts
  rw [setEq_singleton]
  have hmem := ix.value_mem_V hv c hn c.K.completion c.K.agrees_completion
  rw [hval] at hmem
  exact ⟨hmem, fun x hx => hm.mem_single (hsub hx)⟩

/-! ## Corollary 6.1: deny-by-default stores -/

/-- AWS IAM for one account: an explicit Deny wins, otherwise an Allow permits, otherwise
the request is implicitly denied. -/
def iamDecide (stmts : List V6) : V6 :=
  if .D ∈ stmts then .D else if .P ∈ stmts then .P else .D

/-- What a Cedar policy does on a request. -/
inductive CedarOutcome | permit | forbid | notSatisfied | error
  deriving DecidableEq, Repr

/-- A policy that errors is skipped: it contributes NA. -/
def CedarOutcome.toV : CedarOutcome → V6
  | .permit => .P | .forbid => .D | .notSatisfied => .NA | .error => .NA

/-- Cedar: a satisfied `forbid` wins, otherwise a satisfied `permit` allows, otherwise
deny. -/
def cedarDecide (ps : List CedarOutcome) : V6 :=
  if .forbid ∈ ps then .D else if .permit ∈ ps then .P else .D

theorem foldl_joinDO_3 (stmts : List V6) (h : ∀ s ∈ stmts, s = .NA ∨ s = .P ∨ s = .D) :
    ∀ acc, (acc = .NA ∨ acc = .P ∨ acc = .D) →
      stmts.foldl joinDO acc =
        if acc = .D ∨ .D ∈ stmts then .D else if acc = .P ∨ .P ∈ stmts then .P else .NA := by
  induction stmts with
  | nil => intro acc hacc; rcases hacc with rfl | rfl | rfl <;> simp
  | cons s rest ih =>
    intro acc hacc
    have hs := h s (by simp)
    have hrest : ∀ s ∈ rest, s = .NA ∨ s = .P ∨ s = .D := fun x hx => h x (by simp [hx])
    simp only [List.foldl_cons]
    have hj : joinDO acc s = .NA ∨ joinDO acc s = .P ∨ joinDO acc s = .D := by
      rcases hacc with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> simp [joinDO]
    rw [ih hrest _ hj]
    rcases hacc with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> simp [joinDO]

theorem comb_DO_statements (stmts : List V6) (h : ∀ s ∈ stmts, s = .NA ∨ s = .P ∨ s = .D) :
    comb .DO (stmts.map fun s => (T3.T, s)) =
      if .D ∈ stmts then .D else if .P ∈ stmts then .P else .NA := by
  rw [comb_eq_combV .DO (by decide), combV_DO]
  have : (stmts.map fun s => (T3.T, s)).map (·.2) = stmts := by
    induction stmts with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons]; rw [ih (fun x hx => h x (by simp [hx]))]
  rw [this]
  show stmts.foldl joinDO .NA = _
  rw [foldl_joinDO_3 stmts h .NA (Or.inl rfl)]
  simp

theorem comb_DUP_single : ∀ x : V6, comb .DUP [(.T, x)] = kappaP x := by decide

/-- **Corollary 6.1 (AWS IAM).**  The decision of AWS IAM for one account is the value of
DUP[ DO[s₁, …, sₙ] ] on statements valued in {NA, P, D}, for every number of statements. -/
theorem corollary6_1_iam (stmts : List V6) (h : ∀ s ∈ stmts, s = .NA ∨ s = .P ∨ s = .D) :
    comb .DUP [(.T, comb .DO (stmts.map fun s => (T3.T, s)))] = iamDecide stmts := by
  rw [comb_DUP_single, comb_DO_statements stmts h]
  unfold iamDecide
  by_cases hD : V6.D ∈ stmts
  · simp [hD, kappaP]
  · by_cases hP : V6.P ∈ stmts
    · simp [hD, hP, kappaP]
    · simp [hD, hP, kappaP]

/-- **Corollary 6.1 (Cedar).**  The decision of Cedar is DUP[ DO[…] ] with an erroring
policy contributing NA. -/
theorem corollary6_1_cedar (ps : List CedarOutcome) :
    comb .DUP [(.T, comb .DO (ps.map fun p => (T3.T, p.toV)))] = cedarDecide ps := by
  have h := corollary6_1_iam (ps.map CedarOutcome.toV) (by
    intro s hs
    rw [List.mem_map] at hs
    obtain ⟨p, _, rfl⟩ := hs
    cases p <;> simp [CedarOutcome.toV])
  have e : (ps.map CedarOutcome.toV).map (fun s => (T3.T, s)) = ps.map fun p => (T3.T, p.toV) := by
    simp
  rw [e] at h
  rw [h]
  unfold iamDecide cedarDecide
  have hD : V6.D ∈ ps.map CedarOutcome.toV ↔ CedarOutcome.forbid ∈ ps := by
    rw [List.mem_map]
    constructor
    · rintro ⟨p, hp, he⟩; cases p <;> simp [CedarOutcome.toV] at he; exact hp
    · intro hp; exact ⟨_, hp, rfl⟩
  have hP : V6.P ∈ ps.map CedarOutcome.toV ↔ CedarOutcome.permit ∈ ps := by
    rw [List.mem_map]
    constructor
    · rintro ⟨p, hp, he⟩; cases p <;> simp [CedarOutcome.toV] at he; exact hp
    · intro hp; exact ⟨_, hp, rfl⟩
  simp only [hD, hP]

/-- The outer vertex of such a store is not NA-strict, so Lemma 5 applies to it: the header
rule must be repair (i) or (ii). -/
theorem deny_by_default_not_strict : naStrict .DUP = false ∧ naStrict .DO = true := by decide

end CertHier
