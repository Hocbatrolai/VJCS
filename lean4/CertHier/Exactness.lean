/-
  CertHier.Exactness — Theorem 4 (bag-free exactness): when does the abstract stopping
  test lose nothing, E(C) = V(C)?  (U1, Section 5.)

  The abstract evaluator treats the occurrences of the unread keys as independent.  The
  proof has two halves, and they are kept apart here.

  Part 1 (structural, this block).  Every abstract value x ∈ V(C) comes with a list of
  *demands* — a value for some atom occurrences on unread keys, the success or failure of
  some fallible assignments, and sealed constraints that must stay unviolated — such that x
  is a value of every world that meets the demands (`Index.extract`).  The demands are
  drawn from the occurrences of the cut (Definition 3), each occurrence at most once.

  Part 2 (realisability).  If every such demand list is met by some completion of the cut
  (`JR`), then E(C) = V(C) (`theorem4_core`).  The three conditions of Definition 4 give
  `JR`: (B2) Single and (B3) Free key by key, (B1) Pair for the two keys of a two-key atom
  together (`jr_of_keys_pairs`) — provided every test has its static values attainable
  (`Rich1`, `Rich2`), a condition the paper's Assumption R does not state (see
  `theorem4_needs_satisfiable_tests`).  The lemmas `rich1_*` and `rich2_any_of_any` say
  when the syntax of an atom gives that condition.
-/
import CertHier.Refine

namespace CertHier

/-! ## Occurrences and demands -/

/-- An occurrence of an unread key in a cut (Definition 3): (a) an atom of an opened page,
(b) a fallible assignment of an opened page, (c) a constraint of a sealed slot. -/
inductive Occ
  | atom (a : Atom)
  | asg (x : Assign)
  | con (c : Con)
  deriving DecidableEq, Repr

/-- A demand on a completion of the cut. -/
inductive Dem
  | atom (a : Atom) (t : T3)
  | asg (x : Assign) (fail : Bool)
  | con (c : Con)
  deriving DecidableEq, Repr

/-- The occurrence a demand is about. -/
def Dem.occ : Dem → Occ
  | .atom a _ => .atom a
  | .asg x _ => .asg x
  | .con c => .con c

/-- A request meets a demand. -/
def Dem.sat (ρ : Req) : Dem → Prop
  | .atom a t => a.eval ρ = t
  | .asg x fail => x.failsOn (ρ x.key) = fail
  | .con c => c.violatedBy (ρ c.key) = false

/-- The demanded value of an atom is one of its static values. -/
def Dem.ok : Dem → Prop
  | .atom a t => t ∈ a.static
  | _ => True

/-- A demand list for an occurrence list: every occurrence is used at most once, in order. -/
def DemFor (D : List Dem) (occs : List Occ) : Prop :=
  List.Sublist (D.map Dem.occ) occs ∧ ∀ dm ∈ D, dm.ok

theorem DemFor.nil (occs : List Occ) : DemFor [] occs := ⟨List.nil_sublist _, fun _ h => by cases h⟩

theorem DemFor.append {D₁ D₂ : List Dem} {o₁ o₂ : List Occ} (h₁ : DemFor D₁ o₁) (h₂ : DemFor D₂ o₂) :
    DemFor (D₁ ++ D₂) (o₁ ++ o₂) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_append]; exact List.Sublist.append h₁.1 h₂.1
  · intro dm hdm
    rw [List.mem_append] at hdm
    rcases hdm with h | h
    · exact h₁.2 dm h
    · exact h₂.2 dm h

theorem DemFor.left {D : List Dem} {o₁ : List Occ} (o₂ : List Occ) (h : DemFor D o₁) :
    DemFor D (o₁ ++ o₂) := ⟨h.1.trans (List.sublist_append_left _ _), h.2⟩

theorem DemFor.right {D : List Dem} {o₂ : List Occ} (o₁ : List Occ) (h : DemFor D o₂) :
    DemFor D (o₁ ++ o₂) := ⟨h.1.trans (List.sublist_append_right _ _), h.2⟩

theorem sat_append {ρ : Req} {D₁ D₂ : List Dem} (h : ∀ dm ∈ D₁ ++ D₂, dm.sat ρ) :
    (∀ dm ∈ D₁, dm.sat ρ) ∧ (∀ dm ∈ D₂, dm.sat ρ) :=
  ⟨fun dm hdm => h dm (List.mem_append.2 (Or.inl hdm)), fun dm hdm => h dm (List.mem_append.2 (Or.inr hdm))⟩

/-! ### Formulas -/

/-- The atom occurrences of a formula on unread keys, repetitions kept. -/
def Fm.occs (K : Known) (f : Fm) : List Occ := (f.atoms.filter fun a => !a.known K).map Occ.atom

theorem Fm.occs_and (K : Known) (f g : Fm) : (Fm.and f g).occs K = f.occs K ++ g.occs K := by
  simp [Fm.occs, Fm.atoms]

theorem Fm.occs_or (K : Known) (f g : Fm) : (Fm.or f g).occs K = f.occs K ++ g.occs K := by
  simp [Fm.occs, Fm.atoms]

/-- Every abstract value of a formula is its value on the worlds that give the demanded
value to each occurrence of an unread atom. -/
theorem Fm.extract (K : Known) (f : Fm) : ∀ t ∈ f.aset K,
    ∃ D, DemFor D (f.occs K) ∧ ∀ ρ, Agrees K ρ → (∀ dm ∈ D, dm.sat ρ) → f.eval ρ = t := by
  induction f with
  | tt => intro t ht; simp [Fm.aset] at ht; subst ht; exact ⟨[], DemFor.nil _, fun _ _ _ => rfl⟩
  | ff => intro t ht; simp [Fm.aset] at ht; subst ht; exact ⟨[], DemFor.nil _, fun _ _ _ => rfl⟩
  | atom a =>
    intro t ht
    simp only [Fm.aset, Atom.aset] at ht
    by_cases hk : a.known K = true
    · simp only [hk, ite_true, List.mem_singleton] at ht
      refine ⟨[], DemFor.nil _, fun ρ hag _ => ?_⟩
      simp only [Fm.eval]
      rw [ht, ← Atom.eval_of_known a hag hk]
      apply Atom.eval_congr
      intro k _; simp [Known.completion, full]
    · simp only [hk, Bool.false_eq_true, ite_false] at ht
      refine ⟨[.atom a t], ⟨?_, ?_⟩, fun ρ _ hs => hs (.atom a t) (by simp)⟩
      · simp [Fm.occs, Fm.atoms, hk, Dem.occ]
      · intro dm hdm; simp at hdm; subst hdm; exact ht
  | not f ih =>
    intro t ht
    simp only [Fm.aset, mem_img] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨D, hD, hρ⟩ := ih s hs
    exact ⟨D, hD, fun ρ hag hsat => by simp only [Fm.eval]; rw [hρ ρ hag hsat]⟩
  | and f g ihf ihg =>
    intro t ht
    simp only [Fm.aset, mem_prod2] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨D₁, hD₁, h₁⟩ := ihf x hx
    obtain ⟨D₂, hD₂, h₂⟩ := ihg y hy
    refine ⟨D₁ ++ D₂, by rw [Fm.occs_and]; exact hD₁.append hD₂, fun ρ hag hsat => ?_⟩
    obtain ⟨s₁, s₂⟩ := sat_append hsat
    simp only [Fm.eval]; rw [h₁ ρ hag s₁, h₂ ρ hag s₂]
  | or f g ihf ihg =>
    intro t ht
    simp only [Fm.aset, mem_prod2] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨D₁, hD₁, h₁⟩ := ihf x hx
    obtain ⟨D₂, hD₂, h₂⟩ := ihg y hy
    refine ⟨D₁ ++ D₂, by rw [Fm.occs_or]; exact hD₁.append hD₂, fun ρ hag hsat => ?_⟩
    obtain ⟨s₁, s₂⟩ := sat_append hsat
    simp only [Fm.eval]; rw [h₁ ρ hag s₁, h₂ ρ hag s₂]

/-! ### Rule F5 -/

/-- The fallible assignments of effect d that read an unread key. -/
def unreadAsg (K : Known) (obs : List ObExpr) (d : Eff) : List Assign :=
  (obs.filter (·.eff == d)).flatMap fun o => o.assigns.filter fun x => x.fallible && (K x.key).isNone

/-- Occurrences of kind (b) of a page. -/
def obsOccs (K : Known) (obs : List ObExpr) : List Occ :=
  (unreadAsg K obs .P ++ unreadAsg K obs .D).map Occ.asg

theorem mem_unreadAsg {K : Known} {obs : List ObExpr} {d : Eff} {x : Assign} :
    x ∈ unreadAsg K obs d ↔ ∃ o ∈ obs, o.eff = d ∧ x ∈ o.assigns ∧ x.fallible = true ∧ K x.key = none := by
  unfold unreadAsg
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨o, ⟨ho, he⟩, hx, hf, hk⟩; exact ⟨o, ho, he, hx, hf, hk⟩
  · rintro ⟨o, ho, he, hx, hf, hk⟩; exact ⟨o, ⟨ho, he⟩, hx, hf, hk⟩

theorem f5Fail_iff {ρ : Req} {obs : List ObExpr} {d : Eff} :
    f5Fail ρ obs d = true ↔
      ∃ o ∈ obs, o.eff = d ∧ ∃ x ∈ o.assigns, x.fallible = true ∧ x.failsOn (ρ x.key) = true := by
  unfold f5Fail
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- If no failure is known and every unread fallible assignment of effect d succeeds on ρ,
no expression of effect d fails on ρ. -/
theorem f5Fail_false_of_dem {K : Known} {ρ : Req} (hag : Agrees K ρ) {obs : List ObExpr} {d : Eff}
    (hk : f5KnownFail K obs d = false) (h : ∀ x ∈ unreadAsg K obs d, x.failsOn (ρ x.key) = false) :
    f5Fail ρ obs d = false := by
  cases hf : f5Fail ρ obs d with
  | false => rfl
  | true =>
    exfalso
    rw [f5Fail_iff] at hf
    obtain ⟨o, ho, he, x, hx, hfal, hfails⟩ := hf
    cases hkx : K x.key with
    | none =>
      have := h x (mem_unreadAsg.2 ⟨o, ho, he, hx, hfal, hkx⟩)
      rw [hfails] at this; cases this
    | some b =>
      have : f5KnownFail K obs d = true :=
        f5KnownFail_iff.2 ⟨o, ho, he, x, hx, hfal, b, hkx, by rw [← hag.eq hkx]; exact hfails⟩
      rw [hk] at this; cases this

theorem f5Fail_true_of_dem {ρ : Req} {K : Known} {obs : List ObExpr} {d : Eff} {x : Assign}
    (hx : x ∈ unreadAsg K obs d) (h : x.failsOn (ρ x.key) = true) : f5Fail ρ obs d = true := by
  obtain ⟨o, ho, he, hxo, hfal, _⟩ := mem_unreadAsg.1 hx
  exact f5Fail_iff.2 ⟨o, ho, he, x, hxo, hfal, h⟩

theorem unreadAsg_nonempty {K : Known} {obs : List ObExpr} {d : Eff} (h : f5Unread K obs d = true) :
    ∃ x, x ∈ unreadAsg K obs d := by
  rw [f5Unread_iff] at h
  obtain ⟨o, ho, he, x, hx, hfal, hk⟩ := h
  exact ⟨x, mem_unreadAsg.2 ⟨o, ho, he, hx, hfal, hk⟩⟩

theorem f5_extract_eff (K : Known) (obs : List ObExpr) (d : Eff) (v : V6)
    (h : v ∈ f5Choices K obs d.toV) :
    ∃ D, DemFor D ((unreadAsg K obs d).map Occ.asg) ∧
      ∀ ρ, Agrees K ρ → (∀ dm ∈ D, dm.sat ρ) → f5On ρ obs d.toV = v := by
  have key : ∀ ρ, f5On ρ obs d.toV = if f5Fail ρ obs d then psi d.toV else d.toV := by
    intro ρ; cases d <;> simp only [f5On, f5, Eff.toV, psi] <;> split <;> simp_all
  have hch : f5Choices K obs d.toV =
      if f5KnownFail K obs d then [psi d.toV]
      else if f5Unread K obs d then [d.toV, psi d.toV] else [d.toV] := by
    cases d <;> simp only [f5Choices, Eff.toV, psi]
  rw [hch] at h
  by_cases hk : f5KnownFail K obs d = true
  · simp only [hk, ite_true, List.mem_singleton] at h
    refine ⟨[], DemFor.nil _, fun ρ hag _ => ?_⟩
    rw [key, f5Fail_of_known hag hk, h]; rfl
  · have hk' : f5KnownFail K obs d = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false] at h
    by_cases hu : f5Unread K obs d = true
    · simp only [hu, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · -- every unread fallible assignment succeeds
        refine ⟨(unreadAsg K obs d).map fun x => Dem.asg x false, ⟨?_, fun _ _ => ?_⟩, fun ρ hag hs => ?_⟩
        · rw [List.map_map]
          exact List.Sublist.refl _
        · rename_i dm hdm
          rw [List.mem_map] at hdm
          obtain ⟨x, _, rfl⟩ := hdm
          trivial
        · rw [key, f5Fail_false_of_dem hag hk' (fun x hx => hs (.asg x false) (List.mem_map.2 ⟨x, hx, rfl⟩)), h]
          rfl
      · -- one unread fallible assignment fails
        obtain ⟨x₀, hx₀⟩ := unreadAsg_nonempty hu
        refine ⟨[.asg x₀ true], ⟨?_, fun dm hdm => ?_⟩, fun ρ _ hs => ?_⟩
        · simp only [List.map_cons, List.map_nil, Dem.occ]
          exact List.singleton_sublist.2 (List.mem_map.2 ⟨x₀, hx₀, rfl⟩)
        · simp at hdm; subst hdm; trivial
        · rw [key, f5Fail_true_of_dem hx₀ (hs (.asg x₀ true) (by simp)), h]; rfl
    · have hu' : f5Unread K obs d = false := by simpa using hu
      simp only [hu', Bool.false_eq_true, ite_false, List.mem_singleton] at h
      refine ⟨[], DemFor.nil _, fun ρ hag _ => ?_⟩
      rw [key, f5Fail_false_of_known hag hk' hu', h]; rfl

/-- Every abstract outcome of rule F5 is the outcome on the worlds that meet a demand list
drawn from the fallible assignments on unread keys. -/
theorem f5_extract (K : Known) (obs : List ObExpr) (w v : V6) (h : v ∈ f5Choices K obs w) :
    ∃ D, DemFor D (obsOccs K obs) ∧ ∀ ρ, Agrees K ρ → (∀ dm ∈ D, dm.sat ρ) → f5On ρ obs w = v := by
  have hother : ∀ x : V6, x ≠ .P → x ≠ .D → v ∈ f5Choices K obs x → 
      ∃ D, DemFor D (obsOccs K obs) ∧ ∀ ρ, Agrees K ρ → (∀ dm ∈ D, dm.sat ρ) → f5On ρ obs x = v := by
    intro x h1 h2 hx
    refine ⟨[], DemFor.nil _, fun ρ _ _ => ?_⟩
    cases x <;> simp_all [f5Choices, f5On, f5]
  cases w with
  | P =>
    obtain ⟨D, hD, hρ⟩ := f5_extract_eff K obs .P v h
    refine ⟨D, ?_, hρ⟩
    unfold obsOccs; rw [List.map_append]; exact hD.left _
  | D =>
    obtain ⟨D, hD, hρ⟩ := f5_extract_eff K obs .D v h
    refine ⟨D, ?_, hρ⟩
    unfold obsOccs; rw [List.map_append]; exact hD.right _
  | NA => exact hother _ (by decide) (by decide) h
  | IP => exact hother _ (by decide) (by decide) h
  | ID => exact hother _ (by decide) (by decide) h
  | IDP => exact hother _ (by decide) (by decide) h

/-! ## The occurrences of a cut -/

/-- Occurrences of kind (c): the constraints of a sealed slot on unread keys. -/
def conOccs (K : Known) (cons : List Con) : List Occ :=
  (cons.filter fun c => (K c.key).isNone).map Occ.con

/-- The constraints of a sealed slot that must stay unviolated for its header set to stay
what it is: the own ones in case (H2), the own and the lifted ones in case (H3). -/
def sealedCons (c : Cfg) (h : Hdr) : List Con :=
  if !h.lift.isEmpty && violated c.K h.lift then h.own else h.own ++ h.lift

mutual
/-- **Definition 3.**  The occurrences of the unread keys in the part of a cut below a
page: atoms of targets and conditions and fallible assignments of the opened pages,
constraints of the sealed slots.  A slot in case (H1) contributes none, and the own
constraints of an opened slot are not occurrences. -/
def Page.occs (c : Cfg) : Page → List Occ
  | .rule _ _ tg cond obs =>
      tg.occs c.K ++ (match cond with
        | none => []
        | some f => f.occs c.K) ++ obsOccs c.K obs
  | .policy _ _ _ _ tg obs slots => tg.occs c.K ++ obsOccs c.K obs ++ Slots.occs c slots
  | .split _ _ slots => Slots.occs c slots
def Slots.occs (c : Cfg) : Slots → List Occ
  | .nil => []
  | .cons h ch rest =>
      (if violated c.K h.own then []
       else if c.o ch.pid then Page.occs c ch
       else conOccs c.K (sealedCons c h)) ++ Slots.occs c rest
end

/-- The occurrences below one slot. -/
def slotOccs (c : Cfg) (h : Hdr) (ch : Page) : List Occ :=
  if violated c.K h.own then []
  else if c.o ch.pid then Page.occs c ch
  else conOccs c.K (sealedCons c h)

/-- The occurrences of a cut. -/
def Index.occs (ix : Index) (c : Cfg) : List Occ := slotOccs c ix.rootHdr ix.root

/-- A property of worlds that some demand list for `occs` enforces. -/
def Realised (c : Cfg) (occs : List Occ) (P : Req → Prop) : Prop :=
  ∃ D, DemFor D occs ∧ ∀ ρ, Agrees c.K ρ → (∀ dm ∈ D, dm.sat ρ) → P ρ

/-- Keeping the constraints on unread keys unviolated keeps the whole list unviolated. -/
theorem keep_sound (K : Known) (ρ : Req) (hag : Agrees K ρ) (cons : List Con)
    (hnv : violated K cons = false)
    (hs : ∀ dm ∈ (cons.filter fun c => (K c.key).isNone).map Dem.con, dm.sat ρ) :
    violated (full ρ) cons = false := by
  cases hv : violated (full ρ) cons with
  | false => rfl
  | true =>
    exfalso
    rw [violated_iff] at hv
    obtain ⟨c, hc, b, hb, hviol⟩ := hv
    have hbρ : ρ c.key = b := by simpa [full] using hb
    cases hk : K c.key with
    | some b' =>
      have : violated K cons = true :=
        violated_iff.2 ⟨c, hc, b', hk, by rw [← hag.eq hk, hbρ]; exact hviol⟩
      rw [hnv] at this; cases this
    | none =>
      have := hs (.con c) (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [hk]⟩, rfl⟩)
      simp only [Dem.sat] at this
      rw [hbρ, hviol] at this; cases this

theorem demFor_keep (K : Known) (cons : List Con) :
    DemFor ((cons.filter fun c => (K c.key).isNone).map Dem.con) (conOccs K cons) := by
  refine ⟨?_, fun dm hdm => ?_⟩
  · unfold conOccs
    rw [List.map_map]
    exact List.Sublist.refl _
  · rw [List.mem_map] at hdm
    obtain ⟨c, _, rfl⟩ := hdm
    trivial

theorem violated_append_false {K : Known} {A B : List Con} (hA : violated K A = false)
    (hB : violated K B = false) : violated K (A ++ B) = false := by
  cases h : violated K (A ++ B) with
  | false => rfl
  | true =>
    rcases violated_append h with h' | h'
    · rw [hA] at h'; cases h'
    · rw [hB] at h'; cases h'

theorem violated_of_append_false {K : Known} {A B : List Con} (h : violated K (A ++ B) = false) :
    violated K A = false ∧ violated K B = false := by
  constructor
  · cases hA : violated K A with
    | false => rfl
    | true =>
      have := violated_subset (B := A ++ B) (fun x hx => List.mem_append.2 (Or.inl hx)) hA
      rw [h] at this; cases this
  · cases hB : violated K B with
    | false => rfl
    | true =>
      have := violated_subset (B := A ++ B) (fun x hx => List.mem_append.2 (Or.inr hx)) hB
      rw [h] at this; cases this

/-! ### Choices in an abstract fold -/

/-- One element chosen from each set of a list. -/
inductive Pick : List St → List (List St) → Prop
  | nil : Pick [] []
  | cons {x : St} {S : List St} {xs : List St} {sets : List (List St)} :
      x ∈ S → Pick xs sets → Pick (x :: xs) (S :: sets)

theorem mem_foldl_prod (a : Alg) : ∀ (sets : List (List St)) (X : List St) (s : St),
    s ∈ sets.foldl (prod2 (op a)) X →
    ∃ x0 ∈ X, ∃ xs, Pick xs sets ∧ xs.foldl (op a) x0 = s
  | [], X, s, h => ⟨s, h, [], .nil, rfl⟩
  | S :: rest, X, s, h => by
      simp only [List.foldl_cons] at h
      obtain ⟨y, hy, xs, hxs, rfl⟩ := mem_foldl_prod a rest _ s h
      rw [mem_prod2] at hy
      obtain ⟨x0, hx0, x1, hx1, rfl⟩ := hy
      exact ⟨x0, hx0, x1 :: xs, .cons hx1 hxs, rfl⟩

theorem foldl_mem_prod (a : Alg) : ∀ (sets : List (List St)) (xs : List St) (X : List St) (x0 : St),
    x0 ∈ X → Pick xs sets →
    xs.foldl (op a) x0 ∈ sets.foldl (prod2 (op a)) X
  | [], _, X, x0, hx0, h => by cases h; exact hx0
  | S :: rest, _, X, x0, hx0, h => by
      cases h with
      | cons hx1 hrest =>
        simp only [List.foldl_cons]
        exact foldl_mem_prod a rest _ _ _ (mem_prod2.2 ⟨x0, hx0, _, hx1, rfl⟩) hrest

/-- Every element of an abstract fold is the fold of one choice per slot set. -/
theorem mem_foldSets {a : Alg} {sets : List (List St)} {s : St} :
    s ∈ foldSets a sets ↔ ∃ xs, Pick xs sets ∧ foldSt a xs = s := by
  unfold foldSets foldSt
  constructor
  · intro h
    obtain ⟨x0, hx0, xs, hxs, rfl⟩ := mem_foldl_prod a sets _ s h
    simp only [List.mem_singleton] at hx0
    subst hx0
    exact ⟨xs, hxs, rfl⟩
  · rintro ⟨xs, hxs, rfl⟩
    exact foldl_mem_prod a sets xs _ _ (by simp) hxs

/-! ### Header sets under one more reading -/

theorem slotSet_own (c : Cfg) (p : Option Alg) (h : Hdr) (ch : Page)
    (hv : violated c.K h.own = true) : slotSet c p h ch = [unitP p] := by
  unfold slotSet headerSet; simp [hv]

theorem slotSet_open (c : Cfg) (p : Option Alg) (h : Hdr) (ch : Page) (hn : c.naive = false)
    (ho : violated c.K h.own = false) (hop : c.o ch.pid = true) :
    slotSet c p h ch = Page.contrib c p ch := by
  unfold slotSet headerSet; simp [ho, hop, hn]

theorem slotSet_lift (c : Cfg) (p : Option Alg) (h : Hdr) (ch : Page)
    (ho : violated c.K h.own = false) (hop : c.o ch.pid = false) (hne : h.lift ≠ [])
    (hl : violated c.K h.lift = true) : slotSet c p h ch = h.lmask := by
  unfold slotSet headerSet; simp [ho, hop, hne, hl]

theorem slotSet_mask (c : Cfg) (p : Option Alg) (h : Hdr) (ch : Page)
    (ho : violated c.K h.own = false) (hop : c.o ch.pid = false)
    (hl : violated c.K h.lift = false) : slotSet c p h ch = h.mask := by
  unfold slotSet headerSet; simp [ho, hop, hl]

/-- In a canonical index, a violated own constraint leaves the opened page no value but the
unit, on every cut (Lemma 2 for rules and policies, Lemma 5 for split pages). -/
theorem contrib_unit_of_own {m : Mode} (hm : m ≠ .naive) (p : Option Alg) (h : Hdr) (ch : Page)
    (hh : HdrCanon m p h ch) (hsp : ∀ pid a sl, ch = .split pid a sl → p = some a)
    (hcan : ch.Canon m) (c : Cfg) (hn : c.naive = false) (hviol : violated c.K h.own = true) :
    ∀ x ∈ Page.contrib c p ch, x = unitP p := by
  rw [hh.own] at hviol
  cases ch with
  | rule pid e tg cond obs =>
    intro x hx
    have hF := conOwn_sound c.K tg hviol
    simp only [Page.contrib] at hx
    rw [mem_contribOf] at hx
    obtain ⟨t, ht, v, _, rfl⟩ := hx
    rw [hF.mem_single ht]; exact gammaP_F_NA p
  | policy pid a ord rc tg obs slots =>
    intro x hx
    have hF := conOwn_sound c.K tg hviol
    simp only [Page.contrib] at hx
    rw [mem_contribOf] at hx
    obtain ⟨t, ht, v, _, rfl⟩ := hx
    rw [hF.mem_single ht]; exact gammaP_F_NA p
  | split pid a slots =>
    have hp := hsp pid a slots rfl
    subst hp
    intro x hx
    have hcan' : Slots.Canon m a slots := hcan
    have hval' : Slots.Valid a slots := Page.canon_valid hm _ hcan
    have := foldSets_unit a _ (Slots.sets_unit hm a c hn slots hcan' hval' (mergeCons_violated hviol))
    simp only [Page.contrib] at hx
    exact this.mem_single hx

/-- One slot: every element of its header set is realised by the demands of the page below
(when opened) or by keeping its sealed constraints unviolated. -/
theorem slot_extract {m : Mode} (hm : m ≠ .naive) (c : Cfg) (hn : c.naive = false) (p : Option Alg)
    (h : Hdr) (ch : Page) (hh : HdrCanon m p h ch)
    (hsp : ∀ pid a sl, ch = .split pid a sl → p = some a) (hcan : ch.Canon m)
    (ihp : ∀ x ∈ Page.contrib c p ch,
      Realised c (Page.occs c ch) (fun ρ => x ∈ Page.contrib (c.withReq ρ) p ch)) :
    ∀ x ∈ slotSet c p h ch, Realised c (slotOccs c h ch) (fun ρ => x ∈ slotSet (c.withReq ρ) p h ch) := by
  intro x hx
  have hnρ : ∀ ρ, (c.withReq ρ).naive = false := fun _ => hn
  unfold slotSet at hx
  rcases headerSet_cases c hn p h (c.o ch.pid) (fun _ => Page.contrib c p ch) with
    ⟨ho, e⟩ | ⟨ho, hop, hne, hl, e⟩ | ⟨ho, hop, hnl, e⟩ | ⟨ho, hop, e⟩
  · -- (H1)
    rw [e] at hx
    refine ⟨[], DemFor.nil _, fun ρ hag _ => ?_⟩
    show x ∈ slotSet (c.withReq ρ) p h ch
    rw [slotSet_own (c.withReq ρ) p h ch (violated_mono hag ho)]; exact hx
  · -- (H2): keep the own constraints
    rw [e] at hx
    have hocc : slotOccs c h ch = conOccs c.K h.own := by
      unfold slotOccs sealedCons
      simp [ho, hop, hne, hl]
    refine ⟨_, by rw [hocc]; exact demFor_keep c.K h.own, fun ρ hag hs => ?_⟩
    show x ∈ slotSet (c.withReq ρ) p h ch
    rw [slotSet_lift (c.withReq ρ) p h ch (keep_sound c.K ρ hag h.own ho hs) hop hne (violated_mono hag hl)]
    exact hx
  · -- (H3): keep the own and the lifted constraints
    rw [e] at hx
    have hl' : violated c.K h.lift = false := by
      cases hv : violated c.K h.lift with
      | false => rfl
      | true => exact absurd ⟨violated_ne_nil hv, hv⟩ hnl
    have hocc : slotOccs c h ch = conOccs c.K (h.own ++ h.lift) := by
      unfold slotOccs sealedCons
      simp [ho, hop, hl']
    refine ⟨_, by rw [hocc]; exact demFor_keep c.K (h.own ++ h.lift), fun ρ hag hs => ?_⟩
    show x ∈ slotSet (c.withReq ρ) p h ch
    obtain ⟨k1, k2⟩ := violated_of_append_false
      (keep_sound c.K ρ hag (h.own ++ h.lift) (violated_append_false ho hl') hs)
    rw [slotSet_mask (c.withReq ρ) p h ch k1 hop k2]
    exact hx
  · -- (H4): the demands of the opened page
    rw [e] at hx
    obtain ⟨D, hD, hρ⟩ := ihp x hx
    have hocc : slotOccs c h ch = Page.occs c ch := by
      unfold slotOccs; simp [ho, hop]
    refine ⟨D, by rw [hocc]; exact hD, fun ρ hag hs => ?_⟩
    show x ∈ slotSet (c.withReq ρ) p h ch
    have hmem : x ∈ Page.contrib (c.withReq ρ) p ch := hρ ρ hag hs
    by_cases hov : violated (c.withReq ρ).K h.own = true
    · rw [slotSet_own (c.withReq ρ) p h ch hov]
      rw [contrib_unit_of_own hm p h ch hh hsp hcan (c.withReq ρ) (hnρ ρ) hov x hmem]
      simp
    · rw [slotSet_open (c.withReq ρ) p h ch (hnρ ρ) (by simpa using hov) hop]
      exact hmem

mutual
/-- **Theorem 4, structural half.**  In an index built in mode (i) or (ii), every element
of the abstract contribution set of a page is a contribution of every world that meets a
demand list drawn from the occurrences below the page — each occurrence used at most once.
This is the statement "set evaluation chooses independently at every occurrence". -/
theorem Page.extract {m : Mode} (hm : m ≠ .naive) (c : Cfg) (hn : c.naive = false) (p : Option Alg) :
    (pg : Page) → pg.Canon m → ∀ x ∈ Page.contrib c p pg,
      Realised c (Page.occs c pg) (fun ρ => x ∈ Page.contrib (c.withReq ρ) p pg)
  | .rule pid e tg cond obs, _, x, hx => by
      simp only [Page.contrib] at hx
      rw [mem_contribOf] at hx
      obtain ⟨t, ht, v, hv, rfl⟩ := hx
      unfold ruleVT at hv
      rw [mem_f5Set] at hv
      obtain ⟨w, hw, hv⟩ := hv
      obtain ⟨D₁, hD₁, h₁⟩ := Fm.extract c.K tg t ht
      obtain ⟨D₃, hD₃, h₃⟩ := f5_extract c.K obs w v hv
      cases cond with
      | none =>
        simp only [List.mem_singleton] at hw
        subst hw
        refine ⟨D₁ ++ D₃, by simp only [Page.occs, List.append_nil]; exact hD₁.append hD₃,
          fun ρ hag hs => ?_⟩
        obtain ⟨s₁, s₃⟩ := sat_append hs
        simp only [Page.contrib]
        rw [mem_contribOf]
        refine ⟨t, ?_, v, ?_, rfl⟩
        · rw [← h₁ ρ hag s₁]; exact Fm.eval_mem_aset tg (agrees_full ρ)
        · unfold ruleVT
          rw [mem_f5Set]
          refine ⟨e.toV, by simp, ?_⟩
          show v ∈ f5Choices (full ρ) obs e.toV
          rw [f5Choices_full, h₃ ρ hag s₃]; simp
      | some f =>
        rw [mem_img] at hw
        obtain ⟨cv, hcv, rfl⟩ := hw
        obtain ⟨D₂, hD₂, h₂⟩ := Fm.extract c.K f cv hcv
        refine ⟨D₁ ++ D₂ ++ D₃, by simp only [Page.occs]; exact (hD₁.append hD₂).append hD₃,
          fun ρ hag hs => ?_⟩
        obtain ⟨s₁₂, s₃⟩ := sat_append hs
        obtain ⟨s₁, s₂⟩ := sat_append s₁₂
        simp only [Page.contrib]
        rw [mem_contribOf]
        refine ⟨t, ?_, v, ?_, rfl⟩
        · rw [← h₁ ρ hag s₁]; exact Fm.eval_mem_aset tg (agrees_full ρ)
        · unfold ruleVT
          rw [mem_f5Set]
          refine ⟨ruleValue .T (some cv) e, ?_, ?_⟩
          · rw [mem_img]
            exact ⟨cv, by rw [← h₂ ρ hag s₂]; exact Fm.eval_mem_aset f (agrees_full ρ), rfl⟩
          · show v ∈ f5Choices (full ρ) obs _
            rw [f5Choices_full, h₃ ρ hag s₃]; simp
  | .policy pid a ord rc tg obs slots, hc, x, hx => by
      have hc' : Slots.Canon m a slots := hc
      simp only [Page.contrib] at hx
      rw [mem_contribOf] at hx
      obtain ⟨t, ht, v, hv, rfl⟩ := hx
      unfold policyVT at hv
      rw [mem_f5Set] at hv
      obtain ⟨w, hw, hv⟩ := hv
      rw [mem_img] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      obtain ⟨xs, hxs, rfl⟩ := mem_foldSets.1 hs
      obtain ⟨D₁, hD₁, h₁⟩ := Fm.extract c.K tg t ht
      obtain ⟨D₂, hD₂, h₂⟩ := f5_extract c.K obs _ v hv
      obtain ⟨D₃, hD₃, h₃⟩ := Slots.extract hm c hn a slots hc' xs hxs
      refine ⟨D₁ ++ D₂ ++ D₃, by simp only [Page.occs]; exact (hD₁.append hD₂).append hD₃,
        fun ρ hag hsat => ?_⟩
      obtain ⟨s₁₂, s₃⟩ := sat_append hsat
      obtain ⟨s₁, s₂⟩ := sat_append s₁₂
      simp only [Page.contrib]
      rw [mem_contribOf]
      refine ⟨t, ?_, v, ?_, rfl⟩
      · rw [← h₁ ρ hag s₁]; exact Fm.eval_mem_aset tg (agrees_full ρ)
      · unfold policyVT
        rw [mem_f5Set]
        refine ⟨final a (foldSt a xs), ?_, ?_⟩
        · rw [mem_img]
          exact ⟨foldSt a xs, mem_foldSets.2 ⟨xs, h₃ ρ hag s₃, rfl⟩, rfl⟩
        · show v ∈ f5Choices (full ρ) obs _
          rw [f5Choices_full, h₂ ρ hag s₂]; simp
  | .split pid a slots, hc, x, hx => by
      have hc' : Slots.Canon m a slots := hc
      simp only [Page.contrib] at hx
      obtain ⟨xs, hxs, rfl⟩ := mem_foldSets.1 hx
      obtain ⟨D, hD, hρ⟩ := Slots.extract hm c hn a slots hc' xs hxs
      refine ⟨D, by simp only [Page.occs]; exact hD, fun ρ hag hsat => ?_⟩
      simp only [Page.contrib]
      exact mem_foldSets.2 ⟨xs, hρ ρ hag hsat, rfl⟩
theorem Slots.extract {m : Mode} (hm : m ≠ .naive) (c : Cfg) (hn : c.naive = false) (a : Alg) :
    (ss : Slots) → ss.Canon m a → ∀ xs, Pick xs (Slots.sets c a ss) →
      Realised c (Slots.occs c ss)
        (fun ρ => Pick xs (Slots.sets (c.withReq ρ) a ss))
  | .nil, _, xs, hxs => by
      simp only [Slots.sets] at hxs
      cases hxs
      exact ⟨[], DemFor.nil _, fun _ _ _ => by simp only [Slots.sets]; exact .nil⟩
  | .cons h ch rest, hc, xs, hxs => by
      have hc' : HdrCanon m (some a) h ch ∧ Page.splitOk a ch ∧ Page.Canon m ch ∧ Slots.Canon m a rest := hc
      rw [Slots.sets_cons] at hxs
      cases hxs with
      | cons hx hrest =>
        have hsp : ∀ pid a' sl, ch = .split pid a' sl → some a = some a' := by
          intro pid a' sl he
          have := hc'.2.1
          rw [he] at this
          simp only [Page.splitOk] at this
          rw [this]
        obtain ⟨D₁, hD₁, h₁⟩ := slot_extract hm c hn (some a) h ch hc'.1 hsp hc'.2.2.1
          (Page.extract hm c hn (some a) ch hc'.2.2.1) _ hx
        obtain ⟨D₂, hD₂, h₂⟩ := Slots.extract hm c hn a rest hc'.2.2.2 _ hrest
        refine ⟨D₁ ++ D₂, by simp only [Slots.occs]; exact hD₁.append hD₂, fun ρ hag hs => ?_⟩
        obtain ⟨s₁, s₂⟩ := sat_append hs
        show Pick _ (Slots.sets (c.withReq ρ) a (.cons h ch rest))
        rw [Slots.sets_cons]
        exact .cons (h₁ ρ hag s₁) (h₂ ρ hag s₂)
end

/-- The structural half of Theorem 4 at the root. -/
theorem Index.extract {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) :
    ∀ x ∈ ix.V c, Realised c (ix.occs c) (fun ρ => x ∈ ix.V (c.withReq ρ)) := by
  have hsp : ∀ pid a sl, ix.root = .split pid a sl → (none : Option Alg) = some a := by
    intro pid a sl he
    have := hc.root
    rw [he] at this
    simp [Page.isSplit] at this
  exact slot_extract hm c hn none ix.rootHdr ix.root hc.slot hsp hc.pages
    (Page.extract hm c hn none ix.root hc.pages)

/-! ## Theorem 4, core form -/

/-- **Joint realisability.**  Every demand list drawn from the occurrences of the cut — a
static value for some atom occurrences, success or failure for some fallible assignments,
and some sealed constraints to keep — is met by a request that agrees with the known keys. -/
def JR (c : Cfg) (occs : List Occ) : Prop :=
  ∀ D, DemFor D occs → ∃ ρ, Agrees c.K ρ ∧ ∀ dm ∈ D, dm.sat ρ

/-- **Theorem 4 (bag-free exactness), core form.**  On an index built in mode (i) or (ii),
if the occurrences of the cut are jointly realisable then E(C) = V(C). -/
theorem theorem4_core {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (hjr : JR c (ix.occs c)) : ∀ x, ix.E c x ↔ x ∈ ix.V c := by
  have hv := Index.canon_valid hm ix hc
  intro x
  constructor
  · intro hE
    exact (theorem1 ix hv c hn c.K.completion c.K.agrees_completion).2 x hE
  · intro hx
    obtain ⟨D, hD, hρ⟩ := Index.extract hm ix hc c hn x hx
    obtain ⟨ρ, hag, hsat⟩ := hjr D hD
    exact ⟨ρ, hag, hρ ρ hag hsat⟩

/-- **Theorem 4, the stopping test.**  Under joint realisability the abstract stopping test
is exact: E(C) = {d} if and only if V(C) = {d}. -/
theorem theorem4_stop {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (hjr : JR c (ix.occs c)) (d : V6) :
    ((ix.E c (.v d)) ∧ ∀ x, ix.E c x → x = .v d) ↔ ix.accepts c d := by
  have h4 := theorem4_core hm ix hc c hn hjr
  unfold Index.accepts
  rw [setEq_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h4 _).1 h1, fun x hx => h2 x ((h4 x).2 hx)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h4 _).2 h1, fun x hx => h2 x ((h4 x).1 hx)⟩

/-! ## Joint realisability key by key -/

/-- The key of a one-key occurrence. -/
def Occ.key : Occ → Key
  | .atom a => a.k0
  | .asg x => x.key
  | .con c => c.key

/-- The occurrence reads one key (every occurrence but a two-key atom). -/
def Occ.oneKey : Occ → Bool
  | .atom a => !a.two
  | _ => true

/-- A bag for the key of a demand meets the demand. -/
def Dem.satBag (b : Bag) : Dem → Prop
  | .atom a t => a.evalB b b = t
  | .asg x fail => x.failsOn b = fail
  | .con c => c.violatedBy b = false

theorem Dem.sat_of_satBag (ρ : Req) (dm : Dem) (h1 : dm.occ.oneKey = true)
    (h : dm.satBag (ρ dm.occ.key)) : dm.sat ρ := by
  cases dm with
  | atom a t =>
    simp only [Dem.occ, Occ.oneKey, Bool.not_eq_true'] at h1
    simp only [Dem.sat, Atom.eval]
    rw [Atom.evalB_one_key a h1 _ _ (ρ a.k0)]
    exact h
  | asg x fail => exact h
  | con c => exact h

/-- **Per-key realisability.**  Every demand list drawn from the occurrences of one key is
met by one bag for that key. -/
def KeyJR (occsK : List Occ) : Prop := ∀ D, DemFor D occsK → ∃ b : Bag, ∀ dm ∈ D, dm.satBag b

/-- Keys are independent: if every occurrence reads one unread key and each key is
realisable on its own, the cut is jointly realisable. -/
theorem jr_of_keys (c : Cfg) (occs : List Occ) (h1 : ∀ o ∈ occs, o.oneKey = true)
    (hun : ∀ o ∈ occs, c.K o.key = none)
    (hk : ∀ k, KeyJR (occs.filter fun o => o.key == k)) : JR c occs := by
  intro D hD
  have hDk : ∀ k, DemFor (D.filter fun dm => dm.occ.key == k) (occs.filter fun o => o.key == k) := by
    intro k
    refine ⟨?_, fun dm hdm => hD.2 dm (List.mem_filter.1 hdm).1⟩
    have : (D.filter fun dm => dm.occ.key == k).map Dem.occ = (D.map Dem.occ).filter fun o => o.key == k := by
      rw [List.filter_map]; rfl
    rw [this]
    exact hD.1.filter _
  let bagOf : Key → Bag := fun k => Classical.choose (hk k _ (hDk k))
  have hbag : ∀ k, ∀ dm ∈ D.filter (fun dm => dm.occ.key == k), dm.satBag (bagOf k) :=
    fun k => Classical.choose_spec (hk k _ (hDk k))
  refine ⟨fun k => match c.K k with
    | some b => b
    | none => bagOf k, ?_, ?_⟩
  · intro k b hkb
    simp [full, hkb]
  · intro dm hdm
    have hocc : dm.occ ∈ occs := hD.1.subset (List.mem_map.2 ⟨dm, hdm, rfl⟩)
    apply Dem.sat_of_satBag _ dm (h1 _ hocc)
    simp only [hun _ hocc]
    exact hbag dm.occ.key dm (List.mem_filter.2 ⟨hdm, by simp⟩)

/-! ### Occurrences are on unread keys -/

theorem Fm.occs_unread (K : Known) (f : Fm) : ∀ o ∈ f.occs K, o.oneKey = true → K o.key = none := by
  intro o ho h1
  unfold Fm.occs at ho
  rw [List.mem_map] at ho
  obtain ⟨a, ha, rfl⟩ := ho
  rw [List.mem_filter] at ha
  simp only [Occ.oneKey, Bool.not_eq_true'] at h1
  have hk : a.known K = false := by simpa using ha.2
  unfold Atom.known Atom.keys at hk
  simp only [h1, Bool.false_eq_true, ite_false, List.all_cons, List.all_nil, Bool.and_true] at hk
  simpa [Occ.key] using hk

theorem obsOccs_unread (K : Known) (obs : List ObExpr) : ∀ o ∈ obsOccs K obs, K o.key = none := by
  intro o ho
  unfold obsOccs at ho
  rw [List.mem_map] at ho
  obtain ⟨x, hx, rfl⟩ := ho
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact (mem_unreadAsg.1 hx).choose_spec.2.2.2.2
  · exact (mem_unreadAsg.1 hx).choose_spec.2.2.2.2

theorem conOccs_unread (K : Known) (cons : List Con) : ∀ o ∈ conOccs K cons, K o.key = none := by
  intro o ho
  unfold conOccs at ho
  rw [List.mem_map] at ho
  obtain ⟨c, hc, rfl⟩ := ho
  rw [List.mem_filter] at hc
  simpa [Occ.key] using hc.2

mutual
theorem Page.occs_unread (c : Cfg) : (pg : Page) → ∀ o ∈ Page.occs c pg, o.oneKey = true → c.K o.key = none
  | .rule _ _ tg cond obs, o, ho, h1 => by
      simp only [Page.occs, List.mem_append] at ho
      rcases ho with (ho | ho) | ho
      · exact Fm.occs_unread c.K tg o ho h1
      · cases cond with
        | none => simp at ho
        | some f => exact Fm.occs_unread c.K f o ho h1
      · exact obsOccs_unread c.K obs o ho
  | .policy _ _ _ _ tg obs slots, o, ho, h1 => by
      simp only [Page.occs, List.mem_append] at ho
      rcases ho with (ho | ho) | ho
      · exact Fm.occs_unread c.K tg o ho h1
      · exact obsOccs_unread c.K obs o ho
      · exact Slots.occs_unread c slots o ho h1
  | .split _ _ slots, o, ho, h1 => by
      simp only [Page.occs] at ho
      exact Slots.occs_unread c slots o ho h1
theorem Slots.occs_unread (c : Cfg) : (ss : Slots) → ∀ o ∈ Slots.occs c ss, o.oneKey = true → c.K o.key = none
  | .nil, o, ho, _ => by simp [Slots.occs] at ho
  | .cons h ch rest, o, ho, h1 => by
      simp only [Slots.occs, List.mem_append] at ho
      rcases ho with ho | ho
      · by_cases hv : violated c.K h.own = true
        · simp [hv] at ho
        · simp only [hv, Bool.false_eq_true, ite_false] at ho
          by_cases hop : c.o ch.pid = true
          · simp only [hop, ite_true] at ho
            exact Page.occs_unread c ch o ho h1
          · simp only [hop, Bool.false_eq_true, ite_false] at ho
            exact conOccs_unread c.K _ o ho
      · exact Slots.occs_unread c rest o ho h1
end

theorem Index.occs_unread (ix : Index) (c : Cfg) :
    ∀ o ∈ ix.occs c, o.oneKey = true → c.K o.key = none := by
  intro o ho h1
  unfold Index.occs slotOccs at ho
  by_cases hv : violated c.K ix.rootHdr.own = true
  · simp [hv] at ho
  · simp only [hv, Bool.false_eq_true, ite_false] at ho
    by_cases hop : c.o ix.root.pid = true
    · simp only [hop, ite_true] at ho
      exact Page.occs_unread c ix.root o ho h1
    · simp only [hop, Bool.false_eq_true, ite_false] at ho
      exact conOccs_unread c.K _ o ho

/-! ## The conditions (B2) and (B3) of Definition 4 -/

/-- An existential atom: `match`, `is_in` or `member` without MustBePresent. -/
def Atom.existential (a : Atom) : Bool :=
  (a.kind == .match || a.kind == .isIn || a.kind == .member) && !a.mbp0

/-- The test of an existential atom on one value: the atom is true iff some element of the
bag passes. -/
def Atom.passes (a : Atom) (x : Val) : Bool :=
  match a.kind with
  | .match => (match a.consts.head? with
      | some c => a.fn.app c x
      | none => false)
  | .isIn => (match a.consts.head? with
      | some c => Val.eqv c x
      | none => false)
  | .member => a.consts.any fun c => Val.eqv c x
  | _ => false

theorem Atom.evalB_existential (a : Atom) (h : a.existential = true) (b b1 : Bag) :
    a.evalB b b1 = if b.any a.passes then .T else .F := by
  unfold Atom.existential at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨hk, hm⟩ := h
  unfold Atom.evalB Atom.passes
  rcases hk with (hk | hk) | hk
  · simp only [hk, hm]
    cases b with
    | nil => simp
    | cons x xs => cases a.consts.head? <;> simp
  · simp only [hk, hm]
    cases b with
    | nil => simp
    | cons x xs => cases a.consts.head? <;> simp
  · simp only [hk, hm]
    cases b with
    | nil => simp
    | cons x xs => simp

theorem Val.eqv_refl : ∀ v : Val, Val.eqv v v = true := by
  intro v; cases v <;> simp [Val.eqv, Val.num?]

theorem not_violated_of_mem {c : Con} {b : Bag} {x : Val} (hb : x ∈ b) (hc : x ∈ c.vals) :
    c.violatedBy b = false := by
  cases h : c.violatedBy b with
  | false => rfl
  | true =>
    rw [Con.violatedBy_iff] at h
    have := h.2 x hb x hc
    rw [Val.eqv_refl] at this; cases this

theorem not_violated_nil (c : Con) : c.violatedBy [] = false := by simp [Con.violatedBy]

/-- The atom of an atom occurrence. -/
def Occ.atom? : Occ → Option Atom
  | .atom a => some a
  | _ => none

/-- **(B3) Free**, and with it (B2) Single for an existential atom and the case of sealed
constraints only: the occurrences of kind (a) on the key are pairwise distinct existential
one-key atoms, there is no occurrence of kind (b), every atom has a *private witness* (a
value that passes its test and no other), and every sealed constraint set holds, for every
atom α, a value that passes no test other than possibly that of α. -/
structure Free (occsK : List Occ) : Prop where
  noAsg : ∀ x, Occ.asg x ∉ occsK
  exist : ∀ a, Occ.atom a ∈ occsK → a.existential = true
  nodup : (occsK.filterMap Occ.atom?).Nodup
  priv : ∀ a, Occ.atom a ∈ occsK →
    ∃ w, a.passes w = true ∧ ∀ a', Occ.atom a' ∈ occsK → a' ≠ a → a'.passes w = false
  tol : ∀ c, Occ.con c ∈ occsK → ∀ a, Occ.atom a ∈ occsK →
    ∃ x ∈ c.vals, ∀ a', Occ.atom a' ∈ occsK → a' ≠ a → a'.passes x = false
  conNe : ∀ c, Occ.con c ∈ occsK → c.vals ≠ []

/-- Two members of a list with the same image under g are equal when the images are
pairwise distinct. -/
theorem nodup_filterMap_inj {α β : Type} (g : α → Option β) :
    ∀ (l : List α), (l.filterMap g).Nodup → ∀ x ∈ l, ∀ y ∈ l, ∀ z, g x = some z → g y = some z → x = y
  | [], _, x, hx, _, _, _, _, _ => by cases hx
  | h :: t, hnd, x, hx, y, hy, z, gx, gy => by
    rw [List.mem_cons] at hx hy
    have htail : (t.filterMap g).Nodup := by
      cases hg : g h with
      | none => simpa [List.filterMap_cons, hg] using hnd
      | some b =>
        rw [List.filterMap_cons, hg] at hnd
        exact (List.nodup_cons.1 hnd).2
    have hnot : ∀ w ∈ t, g h = some z → g w = some z → False := by
      intro w hw gh gw
      rw [List.filterMap_cons, gh] at hnd
      exact (List.nodup_cons.1 hnd).1 (List.mem_filterMap.2 ⟨w, hw, gw⟩)
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact (hnot y hy gx gy).elim
    · exact (hnot x hx gy gx).elim
    · exact nodup_filterMap_inj g t htail x hx y hy z gx gy

theorem existential_static (a : Atom) (h : a.existential = true) : a.static = [.T, .F] := by
  unfold Atom.existential at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨hk, hm⟩ := h
  unfold Atom.static Atom.canU Atom.two
  rcases hk with (hk | hk) | hk <;> simp [hk, hm]

theorem Free.nil : Free [] where
  noAsg := fun _ h => List.not_mem_nil h
  exist := fun _ h => absurd h List.not_mem_nil
  nodup := List.nodup_nil
  priv := fun _ h => absurd h List.not_mem_nil
  tol := fun _ h => absurd h List.not_mem_nil
  conNe := fun _ h => absurd h List.not_mem_nil

/-- **(B3) ⇒ per-key realisability.**  The bag holds the private witness of every atom
demanded true and, for every sealed constraint to keep, a value of its set that passes no
test but possibly that of one atom demanded true; with no atom demanded true the bag is
empty. -/
theorem keyJR_free (occsK : List Occ) (hf : Free occsK) : KeyJR occsK := by
  intro D hD
  have hocc : ∀ dm ∈ D, dm.occ ∈ occsK := fun dm hdm => hD.1.subset (List.mem_map.2 ⟨dm, hdm, rfl⟩)
  have hnd : (D.filterMap fun dm => dm.occ.atom?).Nodup := by
    have e : (D.filterMap fun dm => dm.occ.atom?) = (D.map Dem.occ).filterMap Occ.atom? := by
      rw [List.filterMap_map]; rfl
    rw [e]
    exact List.Nodup.sublist (hD.1.filterMap _) hf.nodup
  have hfun : ∀ a t t', Dem.atom a t ∈ D → Dem.atom a t' ∈ D → t = t' := by
    intro a t t' h1 h2
    have := nodup_filterMap_inj (fun dm : Dem => dm.occ.atom?) D hnd _ h1 _ h2 a rfl rfl
    cases this; rfl
  have hnoU : ∀ a, Dem.atom a .U ∈ D → False := by
    intro a hdm
    have hok := hD.2 _ hdm
    simp only [Dem.ok] at hok
    rw [existential_static a (hf.exist a (hocc _ hdm))] at hok
    simp at hok
  have hwit : ∃ wit : Atom → Val, ∀ a, Occ.atom a ∈ occsK →
      a.passes (wit a) = true ∧ ∀ a', Occ.atom a' ∈ occsK → a' ≠ a → a'.passes (wit a) = false :=
    ⟨fun a => if h : Occ.atom a ∈ occsK then Classical.choose (hf.priv a h) else default,
     fun a ha => by simp only [ha, ↓reduceDIte]; exact Classical.choose_spec (hf.priv a ha)⟩
  obtain ⟨wit, hwit⟩ := hwit
  by_cases hT : ∃ a₀, Dem.atom a₀ .T ∈ D
  · obtain ⟨a₀, ha₀⟩ := hT
    have ha₀occ : Occ.atom a₀ ∈ occsK := hocc _ ha₀
    have htol : ∃ tolv : Con → Val, ∀ c, Occ.con c ∈ occsK →
        tolv c ∈ c.vals ∧ ∀ a', Occ.atom a' ∈ occsK → a' ≠ a₀ → a'.passes (tolv c) = false :=
      ⟨fun c => if h : Occ.con c ∈ occsK then Classical.choose (hf.tol c h a₀ ha₀occ) else default,
       fun c hc => by simp only [hc, ↓reduceDIte]; exact Classical.choose_spec (hf.tol c hc a₀ ha₀occ)⟩
    obtain ⟨tolv, htol⟩ := htol
    refine ⟨D.filterMap fun dm => match dm with
      | .atom a .T => some (wit a)
      | .con c => some (tolv c)
      | _ => none, ?_⟩
    intro dm hdm
    cases dm with
    | asg x fail => exact absurd (hocc _ hdm) (hf.noAsg x)
    | con c =>
      have hc : Occ.con c ∈ occsK := hocc _ hdm
      exact not_violated_of_mem (List.mem_filterMap.2 ⟨.con c, hdm, rfl⟩) (htol c hc).1
    | atom a t =>
      have ha : Occ.atom a ∈ occsK := hocc _ hdm
      simp only [Dem.satBag]
      rw [Atom.evalB_existential a (hf.exist a ha)]
      cases t with
      | U => exact (hnoU a hdm).elim
      | T =>
        have : (D.filterMap fun dm => match dm with
            | .atom a .T => some (wit a)
            | .con c => some (tolv c)
            | _ => none).any a.passes = true :=
          List.any_eq_true.2 ⟨wit a, List.mem_filterMap.2 ⟨.atom a .T, hdm, rfl⟩, (hwit a ha).1⟩
        rw [this]; rfl
      | F =>
        have : (D.filterMap fun dm => match dm with
            | .atom a .T => some (wit a)
            | .con c => some (tolv c)
            | _ => none).any a.passes = false := by
          rw [List.any_eq_false]
          intro x hx
          rw [List.mem_filterMap] at hx
          obtain ⟨dm', hdm', hsome⟩ := hx
          cases dm' with
          | asg x' f' => simp at hsome
          | con c =>
            simp only [Option.some.injEq] at hsome
            subst hsome
            have hne : a ≠ a₀ := by
              intro he; subst he
              have := hfun a .F .T hdm ha₀
              cases this
            simp [(htol c (hocc _ hdm')).2 a ha hne]
          | atom a' t' =>
            cases t' with
            | F => simp at hsome
            | U => simp at hsome
            | T =>
              simp only [Option.some.injEq] at hsome
              subst hsome
              have hne : a ≠ a' := by
                intro he; subst he
                have := hfun a .F .T hdm hdm'
                cases this
              simp [(hwit a' (hocc _ hdm')).2 a ha hne]
        rw [this]; rfl
  · refine ⟨[], ?_⟩
    intro dm hdm
    cases dm with
    | asg x fail => exact absurd (hocc _ hdm) (hf.noAsg x)
    | con c => exact not_violated_nil c
    | atom a t =>
      simp only [Dem.satBag]
      rw [Atom.evalB_existential a (hf.exist a (hocc _ hdm))]
      cases t with
      | U => exact (hnoU a hdm).elim
      | T => exact absurd ⟨a, hdm⟩ hT
      | F => rfl

/-- A demand list for a single occurrence is empty or one demand on it. -/
theorem demFor_singleton {D : List Dem} {o : Occ} (h : DemFor D [o]) :
    D = [] ∨ ∃ dm, D = [dm] ∧ dm.occ = o ∧ dm.ok := by
  cases D with
  | nil => exact Or.inl rfl
  | cons dm rest =>
    right
    have hlen := h.1.length_le
    simp only [List.map_cons, List.length_cons, List.length_map, List.length_nil] at hlen
    have hr : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hr
    refine ⟨dm, rfl, ?_, h.2 dm (by simp)⟩
    have := h.1.subset (List.mem_map.2 ⟨dm, by simp, rfl⟩)
    simpa using this

/-- Every static value of the atom is taken on some bag: the test has a passing value
and, where the static set asks for it, a failing one.  This is what the proof of Theorem 4
uses of the value domain; Assumption R of the paper provides the failing value only. -/
def Rich1 (a : Atom) : Prop := ∀ t ∈ a.static, ∃ b : Bag, a.evalB b b = t

/-- **(B2), one atom of any kind** (no sealed constraint on the key). -/
theorem keyJR_single_atom (a : Atom) (hr : Rich1 a) : KeyJR [Occ.atom a] := by
  intro D hD
  rcases demFor_singleton hD with rfl | ⟨dm, rfl, hocc, hok⟩
  · exact ⟨[], fun _ h => by cases h⟩
  · cases dm with
    | atom a' t =>
      simp only [Dem.occ, Occ.atom.injEq] at hocc
      subst hocc
      obtain ⟨b, hb⟩ := hr t hok
      exact ⟨b, fun dm hdm => by simp at hdm; subst hdm; exact hb⟩
    | asg x f => simp [Dem.occ] at hocc
    | con c => simp [Dem.occ] at hocc

/-- **(B2), one fallible assignment** (no sealed constraint on the key): the empty bag makes
it fail, a singleton makes it succeed. -/
theorem keyJR_single_asg (x : Assign) (hf : x.fallible = true) : KeyJR [Occ.asg x] := by
  intro D hD
  rcases demFor_singleton hD with rfl | ⟨dm, rfl, hocc, _⟩
  · exact ⟨[], fun _ h => by cases h⟩
  · cases dm with
    | asg x' f =>
      simp only [Dem.occ, Occ.asg.injEq] at hocc
      subst hocc
      unfold Assign.fallible at hf
      cases f with
      | true =>
        refine ⟨[], fun dm hdm => ?_⟩
        simp only [List.mem_singleton] at hdm; subst hdm
        simp only [Dem.satBag, Assign.failsOn]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
        rcases hf with h | ⟨h1, h2⟩
        · simp [h]
        · simp [h1, h2]
      | false =>
        refine ⟨[default], fun dm hdm => ?_⟩
        simp only [List.mem_singleton] at hdm; subst hdm
        simp [Dem.satBag, Assign.failsOn]
    | atom a t => simp [Dem.occ] at hocc
    | con c => simp [Dem.occ] at hocc

/-- **The per-key condition of Definition 4** (mechanised part): the occurrences of the key
are free in the sense of (B3) — which covers (B2) with an existential atom and the case of
sealed constraints only — or they are one atom whose static values are all attainable, or
one fallible assignment. -/
inductive KeyBagFree (occsK : List Occ) : Prop
  | free : Free occsK → KeyBagFree occsK
  | single (a : Atom) : occsK = [Occ.atom a] → Rich1 a → KeyBagFree occsK
  | assign (x : Assign) : occsK = [Occ.asg x] → x.fallible = true → KeyBagFree occsK

theorem keyJR_of_bagFree {occsK : List Occ} (h : KeyBagFree occsK) : KeyJR occsK := by
  cases h with
  | free hf => exact keyJR_free occsK hf
  | single a he hr => rw [he]; exact keyJR_single_atom a hr
  | assign x he hf => rw [he]; exact keyJR_single_asg x hf

/-! ## (B1) Pair: a two-key atom on two unread keys of its own -/

/-- The keys an occurrence reads. -/
def Occ.keys : Occ → List Key
  | .atom a => a.keys
  | .asg x => [x.key]
  | .con c => [c.key]

/-- The occurrence reads the key k. -/
def Occ.touches (o : Occ) (k : Key) : Bool := decide (k ∈ o.keys)

theorem Occ.touches_key {o : Occ} (h : o.oneKey = true) : o.touches o.key = true := by
  cases o with
  | atom a =>
    simp only [Occ.oneKey, Bool.not_eq_true'] at h
    simp [Occ.touches, Occ.keys, Atom.keys, h, Occ.key]
  | asg x => simp [Occ.touches, Occ.keys, Occ.key]
  | con c => simp [Occ.touches, Occ.keys, Occ.key]

theorem Occ.touches_two {a : Atom} (h : a.two = true) (k : Key) :
    (Occ.atom a).touches k = true ↔ (a.k0 = k ∨ a.k1 = k) := by
  unfold Occ.touches Occ.keys Atom.keys
  simp only [h, ite_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (e | e)
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  · rintro (e | e)
    · exact Or.inl e.symm
    · exact Or.inr e.symm

/-- Every static value of a two-key atom is taken on some pair of bags.  This is what the
proof of case (B1) uses of the value domain. -/
def Rich2 (a : Atom) : Prop := ∀ t ∈ a.static, ∃ b0 b1 : Bag, a.evalB b0 b1 = t

/-- **(B1) Pair.**  The two keys of the atom are different and unread, the atom is the only
occurrence of either key in the cut (no other atom, no fallible assignment, no sealed
constraint reads one of them, and the atom itself occurs once), and its static values are
all attainable. -/
structure PairOK (c : Cfg) (occs : List Occ) (a : Atom) : Prop where
  ne : a.k0 ≠ a.k1
  un0 : c.K a.k0 = none
  un1 : c.K a.k1 = none
  alone : occs.filter (fun o => o.touches a.k0 || o.touches a.k1) = [Occ.atom a]
  rich : Rich2 a

theorem eq_of_length_le_one {α : Type} : ∀ {l : List α}, l.length ≤ 1 → ∀ {x y : α}, x ∈ l → y ∈ l → x = y
  | [], _, _, _, hx, _ => by cases hx
  | [z], _, x, y, hx, hy => by
      simp only [List.mem_singleton] at hx hy
      rw [hx, hy]
  | _ :: _ :: _, h, _, _, _, _ => by simp at h

/-- An occurrence of the cut that reads a key of the pair is the pair atom. -/
theorem PairOK.occ_eq {c : Cfg} {occs : List Occ} {a : Atom} (hp : PairOK c occs a) {o : Occ}
    (ho : o ∈ occs) (ht : (o.touches a.k0 || o.touches a.k1) = true) : o = Occ.atom a := by
  have : o ∈ occs.filter (fun o => o.touches a.k0 || o.touches a.k1) := List.mem_filter.2 ⟨ho, ht⟩
  rw [hp.alone] at this
  simpa using this

/-- A demand list holds at most one demand on the keys of a pair. -/
theorem PairOK.unique {c : Cfg} {occs : List Occ} {a : Atom} (hp : PairOK c occs a) {D : List Dem}
    (hD : DemFor D occs) {dm dm' : Dem} (h1 : dm ∈ D) (h2 : dm' ∈ D)
    (t1 : (dm.occ.touches a.k0 || dm.occ.touches a.k1) = true)
    (t2 : (dm'.occ.touches a.k0 || dm'.occ.touches a.k1) = true) : dm = dm' := by
  have hsub : ((D.filter fun dm => dm.occ.touches a.k0 || dm.occ.touches a.k1).map Dem.occ).Sublist
      [Occ.atom a] := by
    have e : (D.filter fun dm => dm.occ.touches a.k0 || dm.occ.touches a.k1).map Dem.occ =
        (D.map Dem.occ).filter fun o => o.touches a.k0 || o.touches a.k1 := by
      rw [List.filter_map]; rfl
    rw [e, ← hp.alone]
    exact hD.1.filter _
  have hlen : (D.filter fun dm => dm.occ.touches a.k0 || dm.occ.touches a.k1).length ≤ 1 := by
    have := hsub.length_le
    simpa using this
  exact eq_of_length_le_one hlen (List.mem_filter.2 ⟨h1, t1⟩) (List.mem_filter.2 ⟨h2, t2⟩)

/-- A demand on a two-key atom that reads the key k. -/
def pairDem (D : List Dem) (p : Atom × T3) (k : Key) : Prop :=
  Dem.atom p.1 p.2 ∈ D ∧ p.1.two = true ∧ (p.1.k0 = k ∨ p.1.k1 = k)

/-- The bag a pair demand gives to the key k: the first bag of the witness pair for the
first key of the atom, the second bag for the other key. -/
def pairSel (W : Atom → T3 → Bag × Bag) (p : Atom × T3) (k : Key) : Bag :=
  if p.1.k0 = k then (W p.1 p.2).1 else (W p.1 p.2).2

open Classical in
/-- **Keys and pairs are independent.**  If every two-key atom of the cut is a pair in the
sense of (B1) and the one-key occurrences of every key are realisable on their own, the cut
is jointly realisable: the bags of a pair are chosen for the demanded value of its atom, the
bag of every other key for the demands on that key. -/
theorem jr_of_keys_pairs (c : Cfg) (occs : List Occ)
    (hun : ∀ o ∈ occs, o.oneKey = true → c.K o.key = none)
    (hp : ∀ a, Occ.atom a ∈ occs → a.two = true → PairOK c occs a)
    (hk : ∀ k, KeyJR (occs.filter fun o => o.oneKey && o.key == k)) : JR c occs := by
  intro D hD
  have hocc : ∀ dm ∈ D, dm.occ ∈ occs := fun dm hdm => hD.1.subset (List.mem_map.2 ⟨dm, hdm, rfl⟩)
  have hDk : ∀ k, DemFor (D.filter fun dm => dm.occ.oneKey && dm.occ.key == k)
      (occs.filter fun o => o.oneKey && o.key == k) := by
    intro k
    refine ⟨?_, fun dm hdm => hD.2 dm (List.mem_filter.1 hdm).1⟩
    have : (D.filter fun dm => dm.occ.oneKey && dm.occ.key == k).map Dem.occ =
        (D.map Dem.occ).filter fun o => o.oneKey && o.key == k := by
      rw [List.filter_map]; rfl
    rw [this]
    exact hD.1.filter _
  let bagOf : Key → Bag := fun k => Classical.choose (hk k _ (hDk k))
  have hbag : ∀ k, ∀ dm ∈ D.filter (fun dm => dm.occ.oneKey && dm.occ.key == k), dm.satBag (bagOf k) :=
    fun k => Classical.choose_spec (hk k _ (hDk k))
  obtain ⟨W, hW⟩ : ∃ W : Atom → T3 → Bag × Bag,
      ∀ (a : Atom) (t : T3), (∃ p : Bag × Bag, a.evalB p.1 p.2 = t) → a.evalB (W a t).1 (W a t).2 = t :=
    ⟨fun a t => if h : ∃ p : Bag × Bag, a.evalB p.1 p.2 = t then Classical.choose h else ([], []),
     fun a t h => by simp only [h, ↓reduceDIte]; exact Classical.choose_spec h⟩
  obtain ⟨pb, hpb1, hpb2⟩ : ∃ pb : Key → Bag,
      (∀ k p, pairDem D p k → (∀ p', pairDem D p' k → p' = p) → pb k = pairSel W p k) ∧
      (∀ k, (¬ ∃ p, pairDem D p k) → pb k = bagOf k) := by
    refine ⟨fun k => if h : ∃ p, pairDem D p k then pairSel W (Classical.choose h) k else bagOf k, ?_, ?_⟩
    · intro k p hq hu
      have h : ∃ p, pairDem D p k := ⟨p, hq⟩
      have e := hu _ (Classical.choose_spec h)
      simp only [h, ↓reduceDIte, e]
    · intro k h
      simp only [h, ↓reduceDIte]
  refine ⟨fun k => match c.K k with
    | some b => b
    | none => pb k, ?_, ?_⟩
  · intro k b hkb
    simp [full, hkb]
  · intro dm hdm
    have ho := hocc dm hdm
    by_cases h1 : dm.occ.oneKey = true
    · -- an occurrence on one key: no pair reads that key
      apply Dem.sat_of_satBag _ dm h1
      simp only [hun _ ho h1]
      have hnp : ¬ ∃ p, pairDem D p dm.occ.key := by
        rintro ⟨p, hq1, hq2, hq3⟩
        have hpa := hp p.1 (hocc _ hq1) hq2
        have ht : (dm.occ.touches p.1.k0 || dm.occ.touches p.1.k1) = true := by
          have hkey := Occ.touches_key h1
          rcases hq3 with e | e
          · rw [e, hkey]; rfl
          · rw [e, hkey]; simp
        have he := hpa.occ_eq ho ht
        rw [he] at h1
        simp [Occ.oneKey, hq2] at h1
      rw [hpb2 _ hnp]
      exact hbag dm.occ.key dm (List.mem_filter.2 ⟨hdm, by simp [h1]⟩)
    · -- a two-key atom: its two bags are the witness pair of the demanded value
      cases dm with
      | asg x f => simp [Dem.occ, Occ.oneKey] at h1
      | con c' => simp [Dem.occ, Occ.oneKey] at h1
      | atom a t =>
        have h2 : a.two = true := by simpa [Dem.occ, Occ.oneKey] using h1
        have hpa := hp a ho h2
        have ta : ((Dem.atom a t).occ.touches a.k0 || (Dem.atom a t).occ.touches a.k1) = true := by
          have := (Occ.touches_two h2 a.k0).2 (Or.inl rfl)
          simp [Dem.occ, this]
        have huniq : ∀ k, (a.k0 = k ∨ a.k1 = k) → ∀ p', pairDem D p' k → p' = (a, t) := by
          intro k hkk p' hq
          obtain ⟨q1, q2, q3⟩ := hq
          have tp : ((Dem.atom p'.1 p'.2).occ.touches a.k0 || (Dem.atom p'.1 p'.2).occ.touches a.k1) = true := by
            rcases hkk with e | e
            · have := (Occ.touches_two q2 a.k0).2 (by rw [e]; exact q3)
              simp [Dem.occ, this]
            · have := (Occ.touches_two q2 a.k1).2 (by rw [e]; exact q3)
              simp [Dem.occ, this]
          have hEq := hpa.unique hD q1 hdm tp ta
          cases p' with
          | mk a' t' =>
            simp only [Dem.atom.injEq] at hEq
            rw [hEq.1, hEq.2]
        have e0 := hpb1 a.k0 (a, t) ⟨hdm, h2, Or.inl rfl⟩ (huniq a.k0 (Or.inl rfl))
        have e1 := hpb1 a.k1 (a, t) ⟨hdm, h2, Or.inr rfl⟩ (huniq a.k1 (Or.inr rfl))
        have s0 : pairSel W (a, t) a.k0 = (W a t).1 := by simp [pairSel]
        have s1 : pairSel W (a, t) a.k1 = (W a t).2 := by simp [pairSel, hpa.ne]
        simp only [Dem.sat, Atom.eval, hpa.un0, hpa.un1, e0, e1, s0, s1]
        obtain ⟨b0, b1, hb⟩ := hpa.rich t (hD.2 _ hdm)
        exact hW a t ⟨(b0, b1), hb⟩

/-- **Bag-free cut** (Definition 4, conditions (B1), (B2) and (B3)): every two-key atom of
the cut is a pair in the sense of (B1), and the one-key occurrences of every key satisfy
(B2) or (B3). -/
def BagFreeCut (ix : Index) (c : Cfg) : Prop :=
  (∀ a, Occ.atom a ∈ ix.occs c → a.two = true → PairOK c (ix.occs c) a) ∧
  ∀ k, KeyBagFree ((ix.occs c).filter fun o => o.oneKey && o.key == k)

/-- The form of U5 (no two-key atom in the cut) is the special case without pairs. -/
theorem bagFreeCut_of_oneKey (ix : Index) (c : Cfg) (h1 : ∀ o ∈ ix.occs c, o.oneKey = true)
    (hk : ∀ k, KeyBagFree ((ix.occs c).filter fun o => o.key == k)) : BagFreeCut ix c := by
  refine ⟨fun a ha h2 => ?_, fun k => ?_⟩
  · have := h1 _ ha
    simp [Occ.oneKey, h2] at this
  · have e : ((ix.occs c).filter fun o => o.oneKey && o.key == k) =
        (ix.occs c).filter fun o => o.key == k := by
      apply List.filter_congr
      intro o ho
      simp [h1 o ho]
    rw [e]
    exact hk k

/-- A bag-free cut is jointly realisable. -/
theorem jr_of_bagFree (ix : Index) (c : Cfg) (hbf : BagFreeCut ix c) : JR c (ix.occs c) :=
  jr_of_keys_pairs c _ (fun o ho h1 => ix.occs_unread c o ho h1) hbf.1
    (fun k => keyJR_of_bagFree (hbf.2 k))

/-- **Theorem 4 (bag-free exactness).**  On an index built in mode (i) or (ii), if the cut
C is bag-free — conditions (B1) Pair, (B2) Single and (B3) Free of Definition 4, every test
having its static values attainable — then E(C) = V(C). -/
theorem theorem4 {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (hbf : BagFreeCut ix c) : ∀ x, ix.E c x ↔ x ∈ ix.V c :=
  theorem4_core hm ix hc c hn (jr_of_bagFree ix c hbf)

/-- **Theorem 4, the stopping test.**  On a bag-free cut the abstract stopping test is
exact: E(C) = {d} if and only if V(C) = {d}. -/
theorem theorem4_exact_stop {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (hbf : BagFreeCut ix c) (d : V6) :
    ((ix.E c (.v d)) ∧ ∀ x, ix.E c x → x = .v d) ↔ ix.accepts c d :=
  theorem4_stop hm ix hc c hn (jr_of_bagFree ix c hbf) d

/-- **Assumption R gives richness for equality matches.**  For an equality match against a
constant — the atom of an XACML target — every static value is attained: the constant
itself passes, the empty bag gives F (or U under MustBePresent), and a value outside {c},
which exists by Assumption R, gives F on a non-empty bag. -/
theorem rich_eq_match (a : Atom) (cst : Val) (hk : a.kind = .match) (hfn : a.fn = .eq)
    (hc : a.consts.head? = some cst) : Rich1 a := by
  intro t ht
  unfold Atom.static Atom.canU Atom.two at ht
  simp only [hk] at ht
  cases t with
  | T =>
    refine ⟨[cst], ?_⟩
    simp [Atom.evalB, hk, hc, hfn, Fn.app, Val.eqv_refl]
  | F =>
    refine ⟨[freshVal [cst]], ?_⟩
    have := freshVal_spec [cst] cst (by simp)
    simp [Atom.evalB, hk, hc, hfn, Fn.app, this]
  | U =>
    refine ⟨[], ?_⟩
    have hm : a.mbp0 = true := by
      cases hmb : a.mbp0 with
      | true => rfl
      | false => simp [hmb] at ht
    simp [Atom.evalB, hk, hm]

/-! ## Syntactic conditions for `Rich1` and `Rich2`

`Rich1` asks for a passing and a failing value of the test.  The lemmas below say when the
syntax of the atom gives both: always for integers (ℤ has no least and no greatest element),
for `is_in`, for `bool1`, for a membership test in a non-empty set, and for the string
order exactly when the constant is not the least string. -/

/-- A one-and-only comparison with a passing value x and a failing value y. -/
theorem rich1_cmp1 (a : Atom) (hk : a.kind = .cmp1) (cst : Val) (hc : a.consts.head? = some cst)
    (x y : Val) (hx : (if a.cf then a.fn.app cst x else a.fn.app x cst) = true)
    (hy : (if a.cf then a.fn.app cst y else a.fn.app y cst) = false) : Rich1 a := by
  intro t _
  cases t with
  | T =>
    refine ⟨[x], ?_⟩
    unfold Atom.evalB
    simp only [hk, hc]
    rw [hx]; rfl
  | F =>
    refine ⟨[y], ?_⟩
    unfold Atom.evalB
    simp only [hk, hc]
    rw [hy]; rfl
  | U =>
    refine ⟨[], ?_⟩
    unfold Atom.evalB
    simp only [hk]

/-- A match against a constant with a passing value x and a failing value y. -/
theorem rich1_match (a : Atom) (hk : a.kind = .match) (cst : Val) (hc : a.consts.head? = some cst)
    (x y : Val) (hx : a.fn.app cst x = true) (hy : a.fn.app cst y = false) : Rich1 a := by
  intro t ht
  unfold Atom.static Atom.canU Atom.two at ht
  simp only [hk] at ht
  cases t with
  | T => exact ⟨[x], by simp [Atom.evalB, hk, hc, hx]⟩
  | F => exact ⟨[y], by simp [Atom.evalB, hk, hc, hy]⟩
  | U =>
    refine ⟨[], ?_⟩
    have hm : a.mbp0 = true := by
      cases hmb : a.mbp0 with
      | true => rfl
      | false => simp [hmb] at ht
    simp [Atom.evalB, hk, hm]

/-- `is_in` against a constant: the constant passes, a fresh value fails. -/
theorem rich1_isIn (a : Atom) (hk : a.kind = .isIn) (cst : Val) (hc : a.consts.head? = some cst) :
    Rich1 a := by
  intro t ht
  unfold Atom.static Atom.canU Atom.two at ht
  simp only [hk] at ht
  cases t with
  | T => exact ⟨[cst], by simp [Atom.evalB, hk, hc, Val.eqv_refl]⟩
  | F =>
    have := freshVal_spec [cst] cst (by simp)
    exact ⟨[freshVal [cst]], by simp [Atom.evalB, hk, hc, this]⟩
  | U =>
    refine ⟨[], ?_⟩
    have hm : a.mbp0 = true := by
      cases hmb : a.mbp0 with
      | true => rfl
      | false => simp [hmb] at ht
    simp [Atom.evalB, hk, hm]

/-- `boolean-one-and-only`: true passes, false fails, the empty bag is Indeterminate. -/
theorem rich1_bool1 (a : Atom) (hk : a.kind = .bool1) : Rich1 a := by
  intro t _
  cases t with
  | T => exact ⟨[.bool true], by simp [Atom.evalB, hk]⟩
  | F => exact ⟨[.bool false], by simp [Atom.evalB, hk]⟩
  | U => exact ⟨[], by simp [Atom.evalB, hk]⟩

/-- A membership test in a non-empty set: a member passes, a fresh value fails. -/
theorem rich1_member (a : Atom) (hk : a.kind = .member) (hne : a.consts ≠ []) : Rich1 a := by
  intro t ht
  unfold Atom.static Atom.canU Atom.two at ht
  simp only [hk] at ht
  cases hcs : a.consts with
  | nil => exact absurd hcs hne
  | cons c0 rest =>
    cases t with
    | T => exact ⟨[c0], by simp [Atom.evalB, hk, hcs, Val.eqv_refl]⟩
    | F =>
      refine ⟨[freshVal a.consts], ?_⟩
      have hall : (a.consts.any fun c => Val.eqv c (freshVal a.consts)) = false := by
        rw [List.any_eq_false]
        intro c hcm
        simp [freshVal_spec a.consts c hcm]
      simp [Atom.evalB, hk, hall]
    | U =>
      refine ⟨[], ?_⟩
      have hm : a.mbp0 = true := by
        cases hmb : a.mbp0 with
        | true => rfl
        | false => simp [hmb] at ht
      simp [Atom.evalB, hk, hm]

theorem static_has_T (a : Atom) : T3.T ∈ a.static := by
  unfold Atom.static
  split <;> simp

/-- **The exact boundary for membership tests.**  A membership test is rich if and only if
its set of constants is not empty (`ExactCex.atomNever` is the empty case). -/
theorem rich1_member_iff (a : Atom) (hk : a.kind = .member) : Rich1 a ↔ a.consts ≠ [] := by
  constructor
  · intro hr hnil
    obtain ⟨b, hb⟩ := hr .T (static_has_T a)
    unfold Atom.evalB at hb
    simp only [hk, hnil] at hb
    cases b with
    | nil => cases hm : a.mbp0 <;> simp [hm] at hb
    | cons x xs => simp at hb
  · exact rich1_member a hk

theorem Val.lt_int (i j : Int) : Val.lt (.int i) (.int j) = decide (i < j) := rfl

theorem Val.eqv_int (i j : Int) : Val.eqv (.int i) (.int j) = (i == j) := rfl

/-- Every comparison with an integer constant has a passing and a failing integer, on
either side: c − 1, c and c + 1 suffice. -/
theorem int_cmp_witness (f : Fn) (c : Int) :
    (∃ x : Int, f.app (.int c) (.int x) = true) ∧ (∃ y : Int, f.app (.int c) (.int y) = false) ∧
    (∃ x : Int, f.app (.int x) (.int c) = true) ∧ (∃ y : Int, f.app (.int y) (.int c) = false) := by
  cases f
  · exact ⟨⟨c, by simp [Fn.app, Val.eqv_int] <;> omega⟩, ⟨c + 1, by simp [Fn.app, Val.eqv_int] <;> omega⟩,
      ⟨c, by simp [Fn.app, Val.eqv_int] <;> omega⟩, ⟨c + 1, by simp [Fn.app, Val.eqv_int] <;> omega⟩⟩
  · exact ⟨⟨c + 1, by simp [Fn.app, Val.lt_int] <;> omega⟩, ⟨c, by simp [Fn.app, Val.lt_int] <;> omega⟩,
      ⟨c - 1, by simp [Fn.app, Val.lt_int] <;> omega⟩, ⟨c, by simp [Fn.app, Val.lt_int] <;> omega⟩⟩
  · exact ⟨⟨c - 1, by simp [Fn.app, Val.lt_int] <;> omega⟩, ⟨c, by simp [Fn.app, Val.lt_int] <;> omega⟩,
      ⟨c + 1, by simp [Fn.app, Val.lt_int] <;> omega⟩, ⟨c, by simp [Fn.app, Val.lt_int] <;> omega⟩⟩
  · exact ⟨⟨c, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩, ⟨c - 1, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩,
      ⟨c, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩, ⟨c + 1, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩⟩
  · exact ⟨⟨c, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩, ⟨c + 1, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩,
      ⟨c, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩, ⟨c - 1, by simp [Fn.app, Val.lt_int, Val.eqv_int] <;> omega⟩⟩

/-- **Order tests on integers are always rich.**  A one-key atom of kind `match`, `cmp1` or
`member` whose constant is an integer has all its static values attainable, for each of the
five comparison functions and on either side of the comparison. -/
theorem rich1_int_cmp (a : Atom) (c : Int) (hc : a.consts.head? = some (.int c))
    (hk : a.kind = .match ∨ a.kind = .cmp1 ∨ a.kind = .member) : Rich1 a := by
  obtain ⟨⟨x1, h1⟩, ⟨y1, h2⟩, ⟨x2, h3⟩, ⟨y2, h4⟩⟩ := int_cmp_witness a.fn c
  rcases hk with hk | hk | hk
  · exact rich1_match a hk _ hc _ _ h1 h2
  · cases hcf : a.cf with
    | true => exact rich1_cmp1 a hk _ hc (.int x1) (.int y1) (by simp [hcf, h1]) (by simp [hcf, h2])
    | false => exact rich1_cmp1 a hk _ hc (.int x2) (.int y2) (by simp [hcf, h3]) (by simp [hcf, h4])
  · exact rich1_member a hk (by intro e; rw [e] at hc; simp at hc)

theorem String.empty_lt {s : String} (h : s ≠ "") : "" < s := by
  apply String.toList_lt_toList_iff.1
  have hne : s.toList ≠ [] := fun e => h (String.toList_eq_nil_iff.1 e)
  cases hs : s.toList with
  | nil => exact absurd hs hne
  | cons c cs => rw [String.toList_empty]; exact List.nil_lt_cons c cs

theorem String.not_lt_empty (s : String) : ¬ s < "" := by
  intro h
  have := String.toList_lt_toList_iff.2 h
  rw [String.toList_empty] at this
  exact List.not_lt_nil _ this

/-- No value is below the least string. -/
theorem Val.lt_empty (x : Val) : Val.lt x (.str "") = false := by
  cases x with
  | str s => simp [Val.lt, String.not_lt_empty]
  | int i => simp [Val.lt, Val.num?]
  | bool b => simp [Val.lt, Val.num?]
  | date s => simp [Val.lt, Val.num?]

/-- **`string-less-than(x, s)` with s ≠ "" is rich**: the empty string passes, s itself
fails, the empty bag is Indeterminate. -/
theorem rich1_str_lt_nonempty (a : Atom) (s : String) (hk : a.kind = .cmp1) (hfn : a.fn = .lt)
    (hcf : a.cf = false) (hc : a.consts.head? = some (.str s)) (hs : s ≠ "") : Rich1 a := by
  refine rich1_cmp1 a hk _ hc (.str "") (.str s) ?_ ?_
  · simp only [hcf, hfn, Fn.app, Val.lt, Bool.false_eq_true, ite_false]
    exact decide_eq_true (String.empty_lt hs)
  · simp only [hcf, hfn, Fn.app, Val.lt, Bool.false_eq_true, ite_false]
    exact decide_eq_false (Std.lt_irrefl)

/-- **`string-less-than(x, "")` is not rich**: no value is below the least string, so the
static value T is never taken.  This is the test of the counterexample to Theorem 4 under
Assumption R alone (`results/u5_probe_findings.json`, probe B). -/
theorem not_rich1_str_lt_empty (a : Atom) (hk : a.kind = .cmp1) (hfn : a.fn = .lt)
    (hcf : a.cf = false) (hc : a.consts.head? = some (.str "")) : ¬ Rich1 a := by
  intro hr
  obtain ⟨b, hb⟩ := hr .T (static_has_T a)
  unfold Atom.evalB at hb
  simp only [hk, hc, hcf, hfn, Fn.app, Bool.false_eq_true, ite_false] at hb
  cases b with
  | nil => simp at hb
  | cons x xs =>
    cases xs with
    | nil => simp [Val.lt_empty] at hb
    | cons y ys => simp at hb

/-- **The exact boundary for the string order.**  The test `string-less-than(x, s)` is rich
if and only if s is not the least string. -/
theorem rich1_str_lt_iff (a : Atom) (s : String) (hk : a.kind = .cmp1) (hfn : a.fn = .lt)
    (hcf : a.cf = false) (hc : a.consts.head? = some (.str s)) : Rich1 a ↔ s ≠ "" := by
  constructor
  · intro hr hs
    subst hs
    exact not_rich1_str_lt_empty a hk hfn hcf hc hr
  · exact rich1_str_lt_nonempty a s hk hfn hcf hc

theorem Atom.evalB_two (a : Atom) (hk : a.kind = .anyOfAny) (b b1 : Bag) :
    a.evalB b b1 =
      if (b.isEmpty && a.mbp0) || (b1.isEmpty && a.mbp1) then .U
      else if b.any (fun x => b1.any (fun y => a.fn.app x y)) then .T else .F := by
  unfold Atom.evalB
  simp only [hk]

/-- Two comparable distinct values u < v give every comparison function a passing and a
failing pair drawn from {u, v}. -/
theorem fn_pass_fail (f : Fn) (u v : Val) (h1 : Val.lt u v = true) (h2 : Val.lt v u = false)
    (h3 : Val.eqv u v = false) (h4 : Val.eqv v u = false) :
    (∃ x y, (x = u ∨ x = v) ∧ (y = u ∨ y = v) ∧ f.app x y = true) ∧
    (∃ x y, (x = u ∨ x = v) ∧ (y = u ∨ y = v) ∧ f.app x y = false) := by
  cases f
  · exact ⟨⟨u, u, Or.inl rfl, Or.inl rfl, by simp [Fn.app, Val.eqv_refl]⟩,
      ⟨u, v, Or.inl rfl, Or.inr rfl, by simp [Fn.app, h3]⟩⟩
  · exact ⟨⟨u, v, Or.inl rfl, Or.inr rfl, by simp [Fn.app, h1]⟩,
      ⟨v, u, Or.inr rfl, Or.inl rfl, by simp [Fn.app, h2]⟩⟩
  · exact ⟨⟨v, u, Or.inr rfl, Or.inl rfl, by simp [Fn.app, h1]⟩,
      ⟨u, v, Or.inl rfl, Or.inr rfl, by simp [Fn.app, h2]⟩⟩
  · exact ⟨⟨u, u, Or.inl rfl, Or.inl rfl, by simp [Fn.app, Val.eqv_refl]⟩,
      ⟨v, u, Or.inr rfl, Or.inl rfl, by simp [Fn.app, h2, h4]⟩⟩
  · exact ⟨⟨u, u, Or.inl rfl, Or.inl rfl, by simp [Fn.app, Val.eqv_refl]⟩,
      ⟨u, v, Or.inl rfl, Or.inr rfl, by simp [Fn.app, h2, h3]⟩⟩

/-- **A two-key atom is rich on any domain with two comparable distinct values u < v**, the
witness bags being drawn from {u, v}: a matching pair gives T, a pair that does not match
gives F (whatever the MustBePresent flags), and an empty bag under MustBePresent gives U. -/
theorem rich2_any_of_any_on (a : Atom) (hk : a.kind = .anyOfAny) (u v : Val)
    (h1 : Val.lt u v = true) (h2 : Val.lt v u = false) (h3 : Val.eqv u v = false)
    (h4 : Val.eqv v u = false) :
    ∀ t ∈ a.static, ∃ b0 b1 : Bag, (∀ z, z ∈ b0 ∨ z ∈ b1 → z = u ∨ z = v) ∧ a.evalB b0 b1 = t := by
  obtain ⟨⟨x, y, hx, hy, hT⟩, ⟨x', y', hx', hy', hF⟩⟩ := fn_pass_fail a.fn u v h1 h2 h3 h4
  intro t ht
  cases t with
  | T =>
    refine ⟨[x], [y], ?_, ?_⟩
    · intro z hz
      simp only [List.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · rw [Atom.evalB_two a hk]; simp [hT]
  | F =>
    refine ⟨[x'], [y'], ?_, ?_⟩
    · intro z hz
      simp only [List.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx'
      · exact hy'
    · rw [Atom.evalB_two a hk]; simp [hF]
  | U =>
    unfold Atom.static Atom.canU Atom.two at ht
    simp only [hk] at ht
    cases hm0 : a.mbp0 with
    | true =>
      refine ⟨[], [u], ?_, ?_⟩
      · intro z hz; simp only [List.not_mem_nil, List.mem_singleton, false_or] at hz; exact Or.inl hz
      · rw [Atom.evalB_two a hk]; simp [hm0]
    | false =>
      cases hm1 : a.mbp1 with
      | true =>
        refine ⟨[u], [], ?_, ?_⟩
        · intro z hz; simp only [List.not_mem_nil, List.mem_singleton, or_false] at hz; exact Or.inl hz
        · rw [Atom.evalB_two a hk]; simp [hm1]
      | false => simp [hm0, hm1] at ht

/-- **(B1), the syntactic condition.**  Every two-key atom (`any_of_any`) is rich: the
integers 0 < 1 are two comparable distinct values. -/
theorem rich2_any_of_any (a : Atom) (hk : a.kind = .anyOfAny) : Rich2 a := by
  intro t ht
  obtain ⟨b0, b1, _, h⟩ := rich2_any_of_any_on a hk (.int 0) (.int 1) (by decide) (by decide)
    (by decide) (by decide) t ht
  exact ⟨b0, b1, h⟩

/-! ## Assumption R alone is not enough

`ExactCex` is a first-applicable policy with a Permit rule whose condition is a membership
test in the empty set, followed by a Deny rule.  With every page open and the key unread,
the key has a single occurrence — a one-key atom, condition (B2) of Definition 4 read
literally, and even the key-read-once condition of U0 — yet E(C) = {D} while
V(C) = {P, D}: the test has no passing value.  The same happens in the Python reference
with the XACML test `string-less-than(x, "")` (`results/u5_probe_findings.json`). -/

mutual
theorem Page.canonize_cst (m : Mode) (ρ : Req) (p : Option Alg) :
    (pg : Page) → (pg.canonize m).cst ρ p = pg.cst ρ p
  | .rule .. => rfl
  | .policy _ a _ _ _ _ slots => by
      simp only [Page.canonize, Page.cst]; rw [Slots.canonize_csts m ρ a slots]
  | .split _ a slots => by
      simp only [Page.canonize, Page.cst]; rw [Slots.canonize_csts m ρ a slots]
theorem Slots.canonize_csts (m : Mode) (ρ : Req) (a : Alg) :
    (ss : Slots) → Slots.csts ρ a (ss.canonize m a) = Slots.csts ρ a ss
  | .nil => rfl
  | .cons _ ch rest => by
      simp only [Slots.canonize, Slots.csts]
      rw [Page.canonize_cst m ρ (some a) ch, Slots.canonize_csts m ρ a rest]
end

/-- The compiler's headers do not change the standard value. -/
theorem Index.build_value (m : Mode) (root : Page) (ρ : Req) :
    (Index.build m root).value ρ = root.value ρ := by
  cases root with
  | rule => rfl
  | split => rfl
  | policy pid a ord rc tg obs slots =>
    simp only [Index.build, Index.value, Page.value, Page.canonize, Page.tv]
    rw [Slots.canonize_csts m ρ a slots]

namespace ExactCex

/-- A membership test in the empty set: never true. -/
def atomNever : Atom :=
  { kind := .member, fn := .eq, consts := [], k0 := 0, k1 := 0, mbp0 := false, mbp1 := false, cf := false }

/-- first-applicable[ Permit if key 0 ∈ ∅ ; Deny ]. -/
def tree : Page :=
  .policy 0 .FA true true .tt []
    (.cons default (.rule 1 .P .tt (some (.atom atomNever)) [])
    (.cons default (.rule 2 .D .tt none []) .nil))

/-- Every page open, no key known. -/
def cut : Cfg := { K := noKnowledge, o := fun _ => true, naive := false }

theorem skel : tree.Skel := ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- The key has one occurrence: the atom. -/
theorem occs : (Index.build .ii tree).occs cut = [Occ.atom atomNever] := by decide

/-- The abstract value set keeps Permit. -/
theorem V : (Index.build .ii tree).V cut = [.v .P, .v .D] := by decide

theorem never (b b1 : Bag) : atomNever.evalB b b1 = .F := by
  unfold Atom.evalB
  cases b <;> simp [atomNever]

/-- On every request the decision is Deny. -/
theorem value (ρ : Req) : (Index.build .ii tree).value ρ = .D := by
  rw [Index.build_value]
  simp only [tree, Page.value, Page.tv, policyVal, Slots.csts, Page.cst, ruleVal, Fm.eval, Atom.eval,
    never]
  rfl

/-- Permit is not a value of any world of the cut. -/
theorem notE : ¬ (Index.build .ii tree).E cut (.v .P) := by
  rintro ⟨ρ, _, hx⟩
  have hv := Index.canon_valid (m := .ii) (by decide) _ (Index.build_canon .ii tree skel rfl)
  have hfull := slotSet_full ρ hv.slot (Page.contrib_full ρ none _ hv.pages)
  have hx' : St.v .P ∈ slotSet (Cfg.fullOpen ρ) none (Index.build .ii tree).rootHdr
      (Index.build .ii tree).root := hx
  have h := hfull.mem_single hx'
  rw [Index.cst_root _ hv ρ, value ρ] at h
  cases h

/-- The atom is not rich: T is a static value that no bag attains. -/
theorem notRich : ¬ Rich1 atomNever := by
  intro h
  obtain ⟨b, hb⟩ := h .T (by decide)
  rw [never] at hb; cases hb

end ExactCex

/-- **Theorem 4 needs satisfiable tests.**  There is a cut of a compiled index in which the
only occurrence of the only unread key is a one-key atom — condition (B2) of Definition 4,
and the key-read-once condition of U0 — and yet E(C) ≠ V(C).  Assumption R (a value outside
every finite set) does not rule it out; the condition `Rich1` (every static value of the
atom is attained) does. -/
theorem theorem4_needs_satisfiable_tests :
    ∃ (root : Page) (c : Cfg) (a : Atom), root.Skel ∧ root.isSplit = false ∧ c.naive = false ∧
      (Index.build .ii root).occs c = [Occ.atom a] ∧ a.two = false ∧ ¬ Rich1 a ∧
      ¬ (∀ x, x ∈ (Index.build .ii root).V c → (Index.build .ii root).E c x) := by
  refine ⟨ExactCex.tree, ExactCex.cut, ExactCex.atomNever, ExactCex.skel, rfl, rfl, ExactCex.occs, rfl,
    ExactCex.notRich, ?_⟩
  intro h
  exact ExactCex.notE (h _ (by rw [ExactCex.V]; simp))

end CertHier
