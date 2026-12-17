/-
  CertHier.ObligationsProof — proofs of Theorem 7 and Theorem 7′.

  Part 1: facts about values and contributions, and about the reference walk of
  Definition 5 (`Slots.walk`): a stopped walk collects nothing, a subtree without an
  expression for d adds nothing, the stop flag of a document-order walk is "some member is
  walk-absorbing", and a run of members that all contribute the unit is skipped.
-/
import CertHier.Obligations
import CertHier.Refine

namespace CertHier

/-! ## Values, targets and contributions -/

theorem valGiven_eff {r : Option Eff} {t : T3} {w : V6} {d : Eff} (h : valGiven r t w = d.toV) :
    t = .T ∧ w = d.toV := by
  cases t <;> cases d <;> cases w <;> (try cases r) <;> (try rename_i e; cases e) <;>
    simp [valGiven, psi, Eff.toV] at h ⊢

theorem f5_eq_eff : ∀ (fp fd : Bool) (x : V6) (d : Eff), f5 fp fd x = d.toV → x = d.toV := by
  decide

/-- A rule or policy page has the value form (t, valGiven r t w). -/
theorem Page.tv_valGiven (ρ : Req) (pg : Page) (h : pg.isSplit = false) :
    ∃ r w, (pg.tv ρ).2 = valGiven r (pg.tv ρ).1 w := by
  cases pg with
  | rule pid e tg cond obs => exact ⟨some e, _, rfl⟩
  | policy pid a ord rc tg obs slots => exact ⟨none, _, rfl⟩
  | split => simp [Page.isSplit] at h

/-- A vertex of value d has a true target and contributes γ(d). -/
theorem Page.cst_of_value (ρ : Req) (a : Alg) (pg : Page) (hs : pg.isSplit = false) (d : Eff)
    (hv : (pg.tv ρ).2 = d.toV) : pg.cst ρ (some a) = cdOf a d := by
  obtain ⟨r, w, hw⟩ := Page.tv_valGiven ρ pg hs
  rw [hv] at hw
  have ht := (valGiven_eff hw.symm).1
  rw [Page.cst_eq ρ (some a) pg hs, ht, hv]
  rfl

theorem gamma_unit_cases : ∀ (a : Alg) (t : T3) (v : V6), gamma a t v = unit a →
    (a = .OOA → t = .F) ∧ (a ≠ .OOA → v = .NA) := by decide

/-- A vertex that contributes the unit has the value NA. -/
theorem Page.value_of_unit (ρ : Req) (a : Alg) (pg : Page) (hs : pg.isSplit = false)
    (hu : pg.cst ρ (some a) = unit a) : (pg.tv ρ).2 = .NA := by
  rw [Page.cst_eq ρ (some a) pg hs] at hu
  have hc := gamma_unit_cases a _ _ hu
  by_cases ha : a = .OOA
  · obtain ⟨r, w, hw⟩ := Page.tv_valGiven ρ pg hs
    rw [hw, hc.1 ha]; rfl
  · exact hc.2 ha

theorem Page.cst_carrier (ρ : Req) (a : Alg) (pg : Page) (h : pg.splitOk a) :
    carrier a (pg.cst ρ (some a)) = true := by
  cases pg with
  | rule => simp only [Page.cst]; exact carrier_gamma a _ _
  | policy => simp only [Page.cst]; exact carrier_gamma a _ _
  | split pid a' slots =>
    simp only [Page.splitOk] at h
    subst h
    simp only [Page.cst]; exact foldSt_carrier _ _

theorem eff_ne_NA (d : Eff) : d.toV ≠ .NA := by cases d <;> simp [Eff.toV]

/-! ## The own expressions of a page -/

/-- The own obligation and advice expressions of a rule or policy page. -/
def Page.ownObs : Page → List ObExpr
  | .rule _ _ _ _ obs => obs
  | .policy _ _ _ _ _ obs _ => obs
  | .split .. => []

theorem ownInst_nil (ρ : Req) (obs : List ObExpr) (d : Eff) (h : obsHas d obs = false) :
    ownInst ρ obs d = [] := by
  unfold ownInst obsHas at *
  rw [List.any_eq_false] at h
  have : obs.filter (·.eff == d) = [] := by
    rw [List.filter_eq_nil_iff]
    intro o ho; exact h o ho
  rw [this]; rfl

theorem stepOf_nil (k : WalkKind) (a : Alg) (d : Eff) (st : Bool) (v : V6) (s : St) (cr : Bool) :
    (stepOf k a d st v s cr []).1 = [] := by
  unfold stepOf
  cases st <;> cases k <;> simp <;> split <;> rfl

theorem stepOf_ne (k : WalkKind) (a : Alg) (d : Eff) (st : Bool) (v : V6) (s : St) (cr : Bool)
    (w : List Inst) (hv : v ≠ d.toV) :
    (stepOf k a d st v s cr w).1 = [] ∧ (k = .fc → (stepOf k a d st v s cr w).2 = st) := by
  unfold stepOf
  cases st <;> cases k <;> simp [hv]

/-- The step of a rule or policy child in the walk. -/
theorem Page.walkStep_member (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) (pg : Page)
    (hs : pg.isSplit = false) (st : Bool) :
    Page.walkStep ρ μ d a k pg st =
      stepOf k a d st (pg.tv ρ).2 (pg.cst ρ (some a)) (obsHas d pg.ownObs) (pg.W ρ μ d) := by
  cases pg with
  | rule => simp only [Page.walkStep, Page.W, Page.ownObs]
  | policy => simp only [Page.walkStep, Page.W, Page.ownObs]
  | split => simp [Page.isSplit] at hs

/-! ## The reference walk -/

mutual
/-- A walk that has ended collects nothing more. -/
theorem Page.walkStep_stopped (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (pg : Page) → Page.walkStep ρ μ d a k pg true = ([], true)
  | .rule .. => by simp only [Page.walkStep, stepOf, ite_true]
  | .policy .. => by simp only [Page.walkStep, stepOf, ite_true]
  | .split _ _ inner => by simp only [Page.walkStep]; exact Slots.walk_stopped ρ μ d a k inner
theorem Slots.walk_stopped (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (ss : Slots) → Slots.walk ρ μ d a k ss true = ([], true)
  | .nil => rfl
  | .cons _ ch rest => by
      simp only [Slots.walk]
      rw [Page.walkStep_stopped ρ μ d a k ch, Slots.walk_stopped ρ μ d a k rest]
      rfl
end

mutual
/-- A subtree without an expression of effect d adds no instance (Theorem 7, item 3). -/
theorem Page.walkStep_noInst (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (pg : Page) → pg.hasOb d = false → ∀ st, (Page.walkStep ρ μ d a k pg st).1 = []
  | .rule pid e tg cond obs, h, st => by
      simp only [Page.walkStep]
      rw [ownInst_nil ρ obs d (by simpa [Page.hasOb] using h)]
      exact stepOf_nil ..
  | .policy pid a' ord rc tg obs slots, h, st => by
      simp only [Page.walkStep]
      have h' : obsHas d obs = false ∧ Slots.hasOb d slots = false := by
        simpa [Page.hasOb] using h
      rw [ownInst_nil ρ obs d h'.1, Slots.walk_noInst ρ μ d a' _ slots h'.2 false]
      exact stepOf_nil ..
  | .split _ _ inner, h, st => by
      simp only [Page.walkStep]
      exact Slots.walk_noInst ρ μ d a k inner (by simpa [Page.hasOb] using h) st
theorem Slots.walk_noInst (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (ss : Slots) → ss.hasOb d = false → ∀ st, (Slots.walk ρ μ d a k ss st).1 = []
  | .nil, _, _ => rfl
  | .cons _ ch rest, h, st => by
      have h' : Page.hasOb d ch = false ∧ Slots.hasOb d rest = false := by
        simpa [Slots.hasOb] using h
      simp only [Slots.walk]
      rw [Page.walkStep_noInst ρ μ d a k ch h'.1 st, Slots.walk_noInst ρ μ d a k rest h'.2]
      rfl
end

/-- W_μ of a subtree without an expression for d is empty. -/
theorem Page.W_nil (ρ : Req) (μ : ObMode) (d : Eff) (pg : Page) (h : pg.hasOb d = false) :
    pg.W ρ μ d = [] := by
  cases pg with
  | rule pid e tg cond obs =>
    simp only [Page.W]; exact ownInst_nil ρ obs d (by simpa [Page.hasOb] using h)
  | policy pid a ord rc tg obs slots =>
    have h' : obsHas d obs = false ∧ Slots.hasOb d slots = false := by simpa [Page.hasOb] using h
    simp only [Page.W]
    rw [ownInst_nil ρ obs d h'.1, Slots.walk_noInst ρ μ d a _ slots h'.2 false]; rfl
  | split => rfl

mutual
/-- In a first-carrier walk a subtree without an expression for d is passed over. -/
theorem Page.walkStep_fcSkip (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) :
    (pg : Page) → pg.hasOb d = false → ∀ st, Page.walkStep ρ μ d a .fc pg st = ([], st)
  | .rule pid e tg cond obs, h, st => by
      have h' : obsHas d obs = false := by simpa [Page.hasOb] using h
      simp only [Page.walkStep, stepOf, h']
      cases st <;> simp
  | .policy pid a' ord rc tg obs slots, h, st => by
      have h' : obsHas d obs = false ∧ Slots.hasOb d slots = false := by simpa [Page.hasOb] using h
      simp only [Page.walkStep, stepOf, h'.1]
      cases st <;> simp
  | .split _ _ inner, h, st => by
      simp only [Page.walkStep]
      exact Slots.walk_fcSkip ρ μ d a inner (by simpa [Page.hasOb] using h) st
theorem Slots.walk_fcSkip (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) :
    (ss : Slots) → ss.hasOb d = false → ∀ st, Slots.walk ρ μ d a .fc ss st = ([], st)
  | .nil, _, _ => rfl
  | .cons _ ch rest, h, st => by
      have h' : Page.hasOb d ch = false ∧ Slots.hasOb d rest = false := by
        simpa [Slots.hasOb] using h
      simp only [Slots.walk]
      rw [Page.walkStep_fcSkip ρ μ d a ch h'.1 st, Slots.walk_fcSkip ρ μ d a rest h'.2 st]
      rfl
end

mutual
/-- An `all` walk never ends early. -/
theorem Page.walkStep_flag_all (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) :
    (pg : Page) → ∀ st, (Page.walkStep ρ μ d a .all pg st).2 = st
  | .rule .., st => by simp only [Page.walkStep, stepOf]; cases st <;> simp
  | .policy .., st => by simp only [Page.walkStep, stepOf]; cases st <;> simp
  | .split _ _ inner, st => by simp only [Page.walkStep]; exact Slots.walk_flag_all ρ μ d a inner st
theorem Slots.walk_flag_all (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) :
    (ss : Slots) → ∀ st, (Slots.walk ρ μ d a .all ss st).2 = st
  | .nil, _ => rfl
  | .cons _ ch rest, st => by
      simp only [Slots.walk]
      rw [Slots.walk_flag_all ρ μ d a rest, Page.walkStep_flag_all ρ μ d a ch]
end

theorem walkAbs_op : ∀ (a : Alg) (x y : St), carrier a x = true → carrier a y = true →
    walkAbs a (op a x y) = (walkAbs a x || walkAbs a y) := by decide +kernel

theorem walkAbs_unit : ∀ a : Alg, walkAbs a (unit a) = false := by decide

mutual
/-- **The stop flag of a document-order walk.**  A `first` walk over a run of children has
ended exactly when it had ended before or the fold of the run is walk-absorbing: some
member is absorbing iff the partial fold is. -/
theorem Page.walkStep_flag_first (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) :
    (pg : Page) → pg.splitOk a → pg.Valid → ∀ st,
      (Page.walkStep ρ μ d a .first pg st).2 = (st || walkAbs a (pg.cst ρ (some a)))
  | .rule .., _, _, st => by simp only [Page.walkStep, stepOf]; cases st <;> simp
  | .policy .., _, _, st => by simp only [Page.walkStep, stepOf]; cases st <;> simp
  | .split _ a' inner, hs, hv, st => by
      simp only [Page.splitOk] at hs
      subst hs
      simp only [Page.walkStep, Page.cst]
      exact Slots.walk_flag_first ρ μ d a' inner hv st
theorem Slots.walk_flag_first (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) :
    (ss : Slots) → ss.Valid a → ∀ st,
      (Slots.walk ρ μ d a .first ss st).2 = (st || walkAbs a (foldSt a (Slots.csts ρ a ss)))
  | .nil, _, st => by
      simp only [Slots.walk, Slots.csts, foldSt_nil, walkAbs_unit, Bool.or_false]
  | .cons h ch rest, hv, st => by
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      simp only [Slots.walk, Slots.csts]
      rw [Slots.walk_flag_first ρ μ d a rest hv'.2.2.2, Page.walkStep_flag_first ρ μ d a ch hv'.2.1 hv'.2.2.1,
        foldSt_cons a _ _ (Page.cst_carrier ρ a ch hv'.2.1),
        walkAbs_op a _ _ (Page.cst_carrier ρ a ch hv'.2.1) (foldSt_carrier a _), Bool.or_assoc]
end

theorem op_eq_unit : ∀ (a : Alg) (x y : St), carrier a x = true → carrier a y = true →
    op a x y = unit a → x = unit a ∧ y = unit a := by decide +kernel

mutual
/-- A run of children that all contribute the unit is skipped by every walk: none has
value d and none ends the walk. -/
theorem Page.walkStep_noop (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (pg : Page) → pg.splitOk a → pg.Valid → pg.cst ρ (some a) = unit a →
      ∀ st, Page.walkStep ρ μ d a k pg st = ([], st)
  | .rule pid e tg cond obs, _, _, hu, st => by
      have hv := Page.value_of_unit ρ a (.rule pid e tg cond obs) rfl hu
      rw [Page.walkStep_member ρ μ d a k _ rfl, hu, hv]
      have hne : V6.NA ≠ d.toV := fun h => eff_ne_NA d h.symm
      unfold stepOf
      cases st <;> cases k <;> simp [hne, walkAbs_unit]
  | .policy pid a' ord rc tg obs slots, _, _, hu, st => by
      have hv := Page.value_of_unit ρ a (.policy pid a' ord rc tg obs slots) rfl hu
      rw [Page.walkStep_member ρ μ d a k _ rfl, hu, hv]
      have hne : V6.NA ≠ d.toV := fun h => eff_ne_NA d h.symm
      unfold stepOf
      cases st <;> cases k <;> simp [hne, walkAbs_unit]
  | .split _ a' inner, hs, hv, hu, st => by
      simp only [Page.splitOk] at hs
      subst hs
      simp only [Page.walkStep]
      exact Slots.walk_noop ρ μ d a' k inner hv (by simpa [Page.cst] using hu) st
theorem Slots.walk_noop (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (ss : Slots) → ss.Valid a → foldSt a (Slots.csts ρ a ss) = unit a →
      ∀ st, Slots.walk ρ μ d a k ss st = ([], st)
  | .nil, _, _, _ => rfl
  | .cons h ch rest, hv, hu, st => by
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      simp only [Slots.csts] at hu
      rw [foldSt_cons a _ _ (Page.cst_carrier ρ a ch hv'.2.1)] at hu
      obtain ⟨h1, h2⟩ := op_eq_unit a _ _ (Page.cst_carrier ρ a ch hv'.2.1) (foldSt_carrier a _) hu
      simp only [Slots.walk]
      rw [Page.walkStep_noop ρ μ d a k ch hv'.2.1 hv'.2.2.1 h1 st,
        Slots.walk_noop ρ μ d a k rest hv'.2.2.2 h2 st]
      rfl
end

/-! ## Part 2: runs of children that hold no child of value d -/

/-- States of a run that betray a child of value d: the contribution γ(d) itself, and under
only-one-applicable the error state (two applicable children). -/
def bad (a : Alg) (d : Eff) (s : St) : Bool := s == cdOf a d || (a == .OOA && s == .e)

theorem bad_op : ∀ (a : Alg) (d : Eff) (x y : St), a ≠ .FA → walkAbs a (cdOf a d) = true →
    carrier a x = true → carrier a y = true → bad a d (op a x y) = false →
    bad a d x = false ∧ bad a d y = false := by decide +kernel

theorem bad_cd (a : Alg) (d : Eff) : bad a d (cdOf a d) = true := by simp [bad]

mutual
/-- For a commutative family whose γ(d) is walk-absorbing: if the fold of a run is neither
γ(d) nor (under OOA) the error state, no child of the run has value d, so no walk takes
anything from it and a first-carrier walk passes over it. -/
theorem Page.walkStep_noTake (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind)
    (ha : a ≠ .FA) (hcd : walkAbs a (cdOf a d) = true) :
    (pg : Page) → pg.splitOk a → pg.Valid → bad a d (pg.cst ρ (some a)) = false → ∀ st,
      (Page.walkStep ρ μ d a k pg st).1 = [] ∧ (k = .fc → (Page.walkStep ρ μ d a k pg st).2 = st)
  | .rule pid e tg cond obs, _, _, hb, st => by
      have hv : ((Page.rule pid e tg cond obs).tv ρ).2 ≠ d.toV := by
        intro h
        rw [Page.cst_of_value ρ a _ rfl d h, bad_cd] at hb
        cases hb
      rw [Page.walkStep_member ρ μ d a k _ rfl]
      exact stepOf_ne k a d st _ _ _ _ hv
  | .policy pid a' ord rc tg obs slots, _, _, hb, st => by
      have hv : ((Page.policy pid a' ord rc tg obs slots).tv ρ).2 ≠ d.toV := by
        intro h
        rw [Page.cst_of_value ρ a _ rfl d h, bad_cd] at hb
        cases hb
      rw [Page.walkStep_member ρ μ d a k _ rfl]
      exact stepOf_ne k a d st _ _ _ _ hv
  | .split _ a' inner, hs, hv, hb, st => by
      simp only [Page.splitOk] at hs
      subst hs
      simp only [Page.walkStep]
      exact Slots.walk_noTake ρ μ d a' k ha hcd inner hv (by simpa [Page.cst] using hb) st
theorem Slots.walk_noTake (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind)
    (ha : a ≠ .FA) (hcd : walkAbs a (cdOf a d) = true) :
    (ss : Slots) → ss.Valid a → bad a d (foldSt a (Slots.csts ρ a ss)) = false → ∀ st,
      (Slots.walk ρ μ d a k ss st).1 = [] ∧ (k = .fc → (Slots.walk ρ μ d a k ss st).2 = st)
  | .nil, _, _, _ => ⟨rfl, fun _ => rfl⟩
  | .cons h ch rest, hv, hb, st => by
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      simp only [Slots.csts] at hb
      rw [foldSt_cons a _ _ (Page.cst_carrier ρ a ch hv'.2.1)] at hb
      obtain ⟨b1, b2⟩ := bad_op a d _ _ ha hcd (Page.cst_carrier ρ a ch hv'.2.1) (foldSt_carrier a _) hb
      obtain ⟨p1, p2⟩ := Page.walkStep_noTake ρ μ d a k ha hcd ch hv'.2.1 hv'.2.2.1 b1 st
      obtain ⟨q1, q2⟩ := Slots.walk_noTake ρ μ d a k ha hcd rest hv'.2.2.2 b2
        (Page.walkStep ρ μ d a k ch st).2
      simp only [Slots.walk]
      exact ⟨by rw [p1, q1]; rfl, fun hk => by rw [q2 hk, p2 hk]⟩
end

theorem fa_facts :
    (∀ x y : St, carrier .FA x = true → walkAbs .FA x = true → op .FA x y = x) ∧
    (∀ x : St, carrier .FA x = true → walkAbs .FA x = false → x = unit .FA) := by decide +kernel

theorem cdOf_FA_ne_unit (d : Eff) : cdOf .FA d ≠ unit .FA := by cases d <;> decide

mutual
/-- First-applicable in a document-order walk: if the fold of a run is not γ(d), the first
child that is not NA has another value and the walk ends there with nothing taken. -/
theorem Page.walkStep_noTake_FA (ρ : Req) (μ : ObMode) (d : Eff) :
    (pg : Page) → pg.splitOk .FA → pg.Valid → pg.cst ρ (some .FA) ≠ cdOf .FA d → ∀ st,
      (Page.walkStep ρ μ d .FA .first pg st).1 = []
  | .rule pid e tg cond obs, _, _, hne, st => by
      have hv : ((Page.rule pid e tg cond obs).tv ρ).2 ≠ d.toV :=
        fun h => hne (Page.cst_of_value ρ .FA _ rfl d h)
      rw [Page.walkStep_member ρ μ d .FA .first _ rfl]
      exact (stepOf_ne .first .FA d st _ _ _ _ hv).1
  | .policy pid a' ord rc tg obs slots, _, _, hne, st => by
      have hv : ((Page.policy pid a' ord rc tg obs slots).tv ρ).2 ≠ d.toV :=
        fun h => hne (Page.cst_of_value ρ .FA _ rfl d h)
      rw [Page.walkStep_member ρ μ d .FA .first _ rfl]
      exact (stepOf_ne .first .FA d st _ _ _ _ hv).1
  | .split _ a' inner, hs, hv, hne, st => by
      simp only [Page.splitOk] at hs
      subst hs
      simp only [Page.walkStep]
      exact Slots.walk_noTake_FA ρ μ d inner hv (by simpa [Page.cst] using hne) st
theorem Slots.walk_noTake_FA (ρ : Req) (μ : ObMode) (d : Eff) :
    (ss : Slots) → ss.Valid .FA → foldSt .FA (Slots.csts ρ .FA ss) ≠ cdOf .FA d → ∀ st,
      (Slots.walk ρ μ d .FA .first ss st).1 = []
  | .nil, _, _, _ => rfl
  | .cons h ch rest, hv, hne, st => by
      have hv' : SlotValid (some .FA) h ch ∧ Page.splitOk .FA ch ∧ Page.Valid ch ∧ Slots.Valid .FA rest := hv
      have hcar := Page.cst_carrier ρ .FA ch hv'.2.1
      simp only [Slots.csts] at hne
      rw [foldSt_cons .FA _ _ hcar] at hne
      simp only [Slots.walk]
      by_cases hw : walkAbs .FA (ch.cst ρ (some .FA)) = true
      · have hx : ch.cst ρ (some .FA) ≠ cdOf .FA d := by
          rw [fa_facts.1 _ _ hcar hw] at hne; exact hne
        rw [Page.walkStep_noTake_FA ρ μ d ch hv'.2.1 hv'.2.2.1 hx st,
          Page.walkStep_flag_first ρ μ d .FA ch hv'.2.1 hv'.2.2.1 st, hw, Bool.or_true,
          Slots.walk_stopped]
        rfl
      · have hxu : ch.cst ρ (some .FA) = unit .FA := fa_facts.2 _ hcar (by simpa using hw)
        have hx : ch.cst ρ (some .FA) ≠ cdOf .FA d := by
          rw [hxu]; exact fun h => cdOf_FA_ne_unit d h.symm
        rw [hxu, op_unit_left .FA _ (foldSt_carrier .FA _)] at hne
        rw [Page.walkStep_noTake_FA ρ μ d ch hv'.2.1 hv'.2.2.1 hx st,
          Slots.walk_noTake_FA ρ μ d rest hv'.2.2.2 hne]
        rfl
end

/-! ## Part 3: the walk over the units of a cut -/

/-- The reference walk over a list of units: every unit is one child or, for a sealed split
page, the run of the children below it. -/
def unitsWalk (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    List (Hdr × Page) → Bool → List Inst × Bool
  | [], st => ([], st)
  | u :: us, st =>
      ((Page.walkStep ρ μ d a k u.2 st).1 ++ (unitsWalk ρ μ d a k us (Page.walkStep ρ μ d a k u.2 st).2).1,
        (unitsWalk ρ μ d a k us (Page.walkStep ρ μ d a k u.2 st).2).2)

theorem unitsWalk_append (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind)
    (xs ys : List (Hdr × Page)) (st : Bool) :
    unitsWalk ρ μ d a k (xs ++ ys) st =
      ((unitsWalk ρ μ d a k xs st).1 ++ (unitsWalk ρ μ d a k ys (unitsWalk ρ μ d a k xs st).2).1,
        (unitsWalk ρ μ d a k ys (unitsWalk ρ μ d a k xs st).2).2) := by
  induction xs generalizing st with
  | nil => simp [unitsWalk]
  | cons x xs ih => simp only [List.cons_append, unitsWalk, ih, List.append_assoc]

theorem unitsWalk_stopped (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind)
    (us : List (Hdr × Page)) : unitsWalk ρ μ d a k us true = ([], true) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [unitsWalk, Page.walkStep_stopped, ih]; rfl

theorem unitsWalk_single (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind)
    (u : Hdr × Page) (st : Bool) : unitsWalk ρ μ d a k [u] st = Page.walkStep ρ μ d a k u.2 st := by
  simp [unitsWalk]

/-- Under a violated own constraint the page contributes the unit on every request that
agrees with the known keys (Lemma 2 for rules and policies, Lemma 5 for split pages). -/
theorem cst_unit_of_own (c : Cfg) (ρ : Req) (hag : Agrees c.K ρ) {p : Option Alg} {h : Hdr}
    {ch : Page} (hs : SlotValid p h ch) (hv : ch.Valid) (hviol : violated c.K h.own = true) :
    ch.cst ρ p = unitP p :=
  ((Page.contrib_full ρ p ch hv).mem_single
    (hs.own (Cfg.fullOpen ρ) rfl (violated_mono hag hviol))).symm

mutual
/-- **The units of a cut carry the walk of Definition 5.**  Walking the slots of a page
through its split pages is walking its units: an opened split page is replaced by its own
units, and a split slot in case (H1) holds only children of value NA. -/
theorem Page.walkStep_units (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) (c : Cfg)
    (hag : Agrees c.K ρ) :
    (h : Hdr) → (pg : Page) → SlotValid (some a) h pg → pg.splitOk a → pg.Valid → ∀ st,
      Page.walkStep ρ μ d a k pg st = unitsWalk ρ μ d a k (Page.unitsOf c h pg) st
  | h, .rule pid e tg cond obs, _, _, _, st => by
      simp only [Page.unitsOf]; rw [unitsWalk_single]
  | h, .policy pid a' ord rc tg obs slots, _, _, _, st => by
      simp only [Page.unitsOf]; rw [unitsWalk_single]
  | h, .split pid a' inner, hsv, hs, hv, st => by
      simp only [Page.splitOk] at hs
      subst hs
      simp only [Page.unitsOf]
      by_cases hviol : violated c.K h.own = true
      · simp only [hviol, ite_true, unitsWalk]
        have hu := cst_unit_of_own c ρ hag hsv hv hviol
        simp only [Page.walkStep]
        exact Slots.walk_noop ρ μ d a' k inner hv (by simpa [Page.cst, unitP] using hu) st
      · simp only [hviol, Bool.false_eq_true, ite_false]
        by_cases hop : c.o pid = true
        · simp only [hop, ite_true, Page.walkStep]
          exact Slots.walk_units ρ μ d a' k c hag inner hv st
        · simp only [hop, Bool.false_eq_true, ite_false]; rw [unitsWalk_single]
theorem Slots.walk_units (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) (c : Cfg)
    (hag : Agrees c.K ρ) :
    (ss : Slots) → ss.Valid a → ∀ st,
      Slots.walk ρ μ d a k ss st = unitsWalk ρ μ d a k (Slots.units c ss) st
  | .nil, _, _ => rfl
  | .cons h ch rest, hv, st => by
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      simp only [Slots.walk, Slots.units]
      rw [unitsWalk_append, ← Page.walkStep_units ρ μ d a k c hag h ch hv'.1 hv'.2.1 hv'.2.2.1 st,
        ← Slots.walk_units ρ μ d a k c hag rest hv'.2.2.2]
end

/-! ### Well-formed stores for obligations -/

mutual
/-- The page, or every child below a split page, is a rule. -/
def Page.rulesOnly : Page → Bool
  | .rule .. => true
  | .policy .. => false
  | .split _ _ slots => Slots.rulesOnly slots
def Slots.rulesOnly : Slots → Bool
  | .nil => true
  | .cons _ ch rest => Page.rulesOnly ch && Slots.rulesOnly rest
end

mutual
/-- What Theorem 7 asks of the signed store: the two hasOb bits of every header are the bits
of the subtree it points to, and a rule-combining vertex combines rules.  (U5 also asked
for the `ordered` flag on first-applicable vertices; WIRE v2.1 walks them with a stop by
definition, so the flag is no longer a hypothesis.) -/
def Page.ObWF : Page → Prop
  | .rule .. => True
  | .policy _ _ _ rc _ _ slots =>
      (rc = true → Slots.rulesOnly slots = true) ∧ Slots.ObWF slots
  | .split _ _ slots => Slots.ObWF slots
def Slots.ObWF : Slots → Prop
  | .nil => True
  | .cons h ch rest =>
      h.obP = Page.hasOb .P ch ∧ h.obD = Page.hasOb .D ch ∧ Page.ObWF ch ∧ Slots.ObWF rest
end

/-- What the walk may assume of a unit. -/
structure UnitOK (c : Cfg) (a : Alg) (u : Hdr × Page) : Prop where
  sv : SlotValid (some a) u.1 u.2
  sp : u.2.splitOk a
  val : u.2.Valid
  bitP : u.1.obP = u.2.hasOb .P
  bitD : u.1.obD = u.2.hasOb .D
  wf : u.2.ObWF
  sealedSplit : u.2.isSplit = true → c.o u.2.pid = false ∧ violated c.K u.1.own = false

theorem UnitOK.bit {c : Cfg} {a : Alg} {u : Hdr × Page} (h : UnitOK c a u) (d : Eff) :
    u.1.ob d = u.2.hasOb d := by
  cases d
  · exact h.bitP
  · exact h.bitD

mutual
theorem Page.unitsOf_ok (c : Cfg) (a : Alg) :
    (h : Hdr) → (pg : Page) → SlotValid (some a) h pg → pg.splitOk a → pg.Valid →
      h.obP = pg.hasOb .P → h.obD = pg.hasOb .D → pg.ObWF →
      ∀ u ∈ Page.unitsOf c h pg, UnitOK c a u
  | h, .rule pid e tg cond obs, hsv, hs, hv, b1, b2, hw, u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu
      subst hu
      exact ⟨hsv, hs, hv, b1, b2, hw, fun h' => by simp [Page.isSplit] at h'⟩
  | h, .policy pid a' ord rc tg obs slots, hsv, hs, hv, b1, b2, hw, u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu
      subst hu
      exact ⟨hsv, hs, hv, b1, b2, hw, fun h' => by simp [Page.isSplit] at h'⟩
  | h, .split pid a' inner, hsv, hs, hv, b1, b2, hw, u, hu => by
      have hs' : a' = a := hs
      subst hs'
      simp only [Page.unitsOf] at hu
      by_cases hviol : violated c.K h.own = true
      · simp [hviol] at hu
      · simp only [hviol, Bool.false_eq_true, ite_false] at hu
        by_cases hop : c.o pid = true
        · simp only [hop, ite_true] at hu
          exact Slots.units_ok c a' inner hv hw u hu
        · simp only [hop, Bool.false_eq_true, ite_false, List.mem_singleton] at hu
          subst hu
          exact ⟨hsv, rfl, hv, b1, b2, hw, fun _ => ⟨by simpa [Page.pid] using hop, by simpa using hviol⟩⟩
theorem Slots.units_ok (c : Cfg) (a : Alg) :
    (ss : Slots) → ss.Valid a → ss.ObWF → ∀ u ∈ Slots.units c ss, UnitOK c a u
  | .nil, _, _, u, hu => by simp [Slots.units] at hu
  | .cons h ch rest, hv, hw, u, hu => by
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      have hw' : h.obP = Page.hasOb .P ch ∧ h.obD = Page.hasOb .D ch ∧ Page.ObWF ch ∧ Slots.ObWF rest := hw
      simp only [Slots.units, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Page.unitsOf_ok c a h ch hv'.1 hv'.2.1 hv'.2.2.1 hw'.1 hw'.2.1 hw'.2.2.1 u hu
      · exact Slots.units_ok c a rest hv'.2.2.2 hw'.2.2.2 u hu
end

mutual
theorem Page.unitsOf_rules (c : Cfg) :
    (h : Hdr) → (pg : Page) → pg.rulesOnly = true → ∀ u ∈ Page.unitsOf c h pg, u.2.rulesOnly = true
  | h, .rule .., _, u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu; subst hu; rfl
  | h, .policy .., hr, u, hu => by simp [Page.rulesOnly] at hr
  | h, .split pid a' inner, hr, u, hu => by
      simp only [Page.unitsOf] at hu
      by_cases hviol : violated c.K h.own = true
      · simp [hviol] at hu
      · simp only [hviol, Bool.false_eq_true, ite_false] at hu
        by_cases hop : c.o pid = true
        · simp only [hop, ite_true] at hu
          exact Slots.units_rules c inner (by simpa [Page.rulesOnly] using hr) u hu
        · simp only [hop, Bool.false_eq_true, ite_false, List.mem_singleton] at hu
          subst hu; exact hr
theorem Slots.units_rules (c : Cfg) :
    (ss : Slots) → ss.rulesOnly = true → ∀ u ∈ Slots.units c ss, u.2.rulesOnly = true
  | .nil, _, u, hu => by simp [Slots.units] at hu
  | .cons h ch rest, hr, u, hu => by
      have hr' : Page.rulesOnly ch = true ∧ Slots.rulesOnly rest = true := by
        simpa [Slots.rulesOnly] using hr
      simp only [Slots.units, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Page.unitsOf_rules c h ch hr'.1 u hu
      · exact Slots.units_rules c rest hr'.2 u hu
end

theorem foldSt_e (xs : List St) (hc : ∀ x ∈ xs, carrier .OOA x = true) (he : St.e ∈ xs) :
    foldSt .OOA xs = .e := by
  induction xs with
  | nil => cases he
  | cons x rest ih =>
    rw [foldSt_cons .OOA x rest (hc x (by simp))]
    rw [List.mem_cons] at he
    rcases he with he | he
    · rw [← he]; exact absorbing_op .OOA .e _ (by decide)
    · rw [ih (fun y hy => hc y (by simp [hy])) he]
      exact absorbing_op_left .OOA .e _ (by decide) (by decide)

theorem Slots.csts_carrier (ρ : Req) (a : Alg) :
    (ss : Slots) → ss.Valid a → ∀ x ∈ Slots.csts ρ a ss, carrier a x = true
  | .nil, _, x, hx => by simp [Slots.csts] at hx
  | .cons h ch rest, hv, x, hx => by
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      simp only [Slots.csts, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Page.cst_carrier ρ a ch hv'.2.1
      · exact Slots.csts_carrier ρ a rest hv'.2.2.2 x hx

mutual
/-- Under only-one-applicable, if the fold of a page is not the error state then no unit of
it has the error state. -/
theorem Page.unitsOf_noE (c : Cfg) (ρ : Req) :
    (h : Hdr) → (pg : Page) → pg.splitOk .OOA → pg.Valid → pg.cst ρ (some .OOA) ≠ .e →
      ∀ u ∈ Page.unitsOf c h pg, u.2.cst ρ (some .OOA) ≠ .e
  | h, .rule .., _, _, hne, u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu; subst hu; exact hne
  | h, .policy .., _, _, hne, u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu; subst hu; exact hne
  | h, .split pid a' inner, hs, hv, hne, u, hu => by
      have hs' : a' = .OOA := hs
      subst hs'
      simp only [Page.unitsOf] at hu
      by_cases hviol : violated c.K h.own = true
      · simp [hviol] at hu
      · simp only [hviol, Bool.false_eq_true, ite_false] at hu
        by_cases hop : c.o pid = true
        · simp only [hop, ite_true] at hu
          exact Slots.units_noE c ρ inner hv (by simpa [Page.cst] using hne) u hu
        · simp only [hop, Bool.false_eq_true, ite_false, List.mem_singleton] at hu
          subst hu; exact hne
theorem Slots.units_noE (c : Cfg) (ρ : Req) :
    (ss : Slots) → ss.Valid .OOA → foldSt .OOA (Slots.csts ρ .OOA ss) ≠ .e →
      ∀ u ∈ Slots.units c ss, u.2.cst ρ (some .OOA) ≠ .e
  | .nil, _, _, u, hu => by simp [Slots.units] at hu
  | .cons h ch rest, hv, hne, u, hu => by
      have hv' : SlotValid (some .OOA) h ch ∧ Page.splitOk .OOA ch ∧ Page.Valid ch ∧ Slots.Valid .OOA rest := hv
      have hcar := Slots.csts_carrier ρ .OOA (.cons h ch rest) hv
      have h1 : ch.cst ρ (some .OOA) ≠ .e := fun he =>
        hne (foldSt_e _ hcar (by simp [Slots.csts, he]))
      have h2 : foldSt .OOA (Slots.csts ρ .OOA rest) ≠ .e := by
        intro he
        apply hne
        simp only [Slots.csts]
        rw [foldSt_cons .OOA _ _ (Page.cst_carrier ρ .OOA ch hv'.2.1), he]
        exact absorbing_op_left .OOA .e _ (by decide) (by decide)
      simp only [Slots.units, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Page.unitsOf_noE c ρ h ch hv'.2.1 hv'.2.2.1 h1 u hu
      · exact Slots.units_noE c ρ rest hv'.2.2.2 h2 u hu
end

/-! ### Soundness of the abstract pairs -/

theorem Page.contrib_eq_pairs (c : Cfg) (p : Option Alg) (pg : Page) (hs : pg.isSplit = false) :
    Page.contrib c p pg = contribOf p (Page.pairs c pg) := by
  cases pg with
  | rule => simp only [Page.contrib, Page.pairs]
  | policy => simp only [Page.contrib, Page.pairs]
  | split => simp [Page.isSplit] at hs

/-- The (target value, value) of a rule or policy on a request lies among its abstract
pairs on every cut the request agrees with. -/
theorem Page.tv_mem_pairs (c : Cfg) (hn : c.naive = false) (ρ : Req) (hag : Agrees c.K ρ)
    (pg : Page) (hv : pg.Valid) (hs : pg.isSplit = false) : pg.tv ρ ∈ Page.pairs c pg := by
  cases pg with
  | split => simp [Page.isSplit] at hs
  | rule pid e tg cond obs =>
    simp only [Page.tv, Page.pairs, ruleVal, pairsOf, mem_prod2]
    refine ⟨_, Fm.eval_mem_aset tg hag, _, ?_, rfl⟩
    unfold ruleVT
    rw [mem_f5Set]
    refine ⟨_, ?_, f5On_mem_choices hag obs _⟩
    cases cond with
    | none => simp
    | some f => rw [mem_img]; exact ⟨_, Fm.eval_mem_aset f hag, rfl⟩
  | policy pid a ord rc tg obs slots =>
    simp only [Page.tv, Page.pairs, policyVal, pairsOf, mem_prod2]
    refine ⟨_, Fm.eval_mem_aset tg hag, _, ?_, rfl⟩
    unfold policyVT
    rw [mem_f5Set]
    refine ⟨_, ?_, f5On_mem_choices hag obs _⟩
    rw [mem_img]
    refine ⟨_, ?_, rfl⟩
    exact foldSets_mono a (Slots.sets_mono (c.le_fullOpen hn hag) a slots hv)
      (foldSets_single a (Slots.sets_full ρ a slots hv)).single_mem

/-! ## Part 4: what the status of a unit means on a request -/

theorem mem_pairs_form (c : Cfg) (pg : Page) (tv : T3 × V6) (h : tv ∈ Page.pairs c pg) :
    ∃ r w, tv.2 = valGiven r tv.1 w := by
  cases pg with
  | rule pid e tg cond obs =>
    simp only [Page.pairs, pairsOf, mem_prod2] at h
    obtain ⟨t, _, w, _, rfl⟩ := h
    exact ⟨some e, w, rfl⟩
  | policy pid a ord rc tg obs slots =>
    simp only [Page.pairs, pairsOf, mem_prod2] at h
    obtain ⟨t, _, w, _, rfl⟩ := h
    exact ⟨none, w, rfl⟩
  | split => simp [Page.pairs] at h

theorem gammaInj_spec : ∀ (a : Alg) (t : T3) (v : V6) (d : Eff),
    gammaInj a d = true → gamma a t v = cdOf a d → v = d.toV := by decide

/-- **A unit that is not `maybe` adds nothing.**  On every request that agrees with the
known keys, the walk through a unit whose status is not `maybe` collects no instance, and
a first-carrier walk passes over it. -/
theorem unit_not_maybe (c : Cfg) (hn : c.naive = false) (ρ : Req) (hag : Agrees c.K ρ) (μ : ObMode)
    (d : Eff) (a : Alg) (k : WalkKind) (u : Hdr × Page) (hok : UnitOK c a u)
    (hfa : a = .FA → k = .first) (hooa : a = .OOA → u.2.cst ρ (some a) ≠ .e)
    (hm : (unitStat c a d u).maybe = false) (st : Bool) :
    (Page.walkStep ρ μ d a k u.2 st).1 = [] ∧ (k = .fc → (Page.walkStep ρ μ d a k u.2 st).2 = st) := by
  obtain ⟨h, ch⟩ := u
  have hK1 : ch.cst ρ (some a) ∈ slotSet c (some a) h ch := cst_mem_slotSet c hn hag hok.sv hok.val
  by_cases hbit0 : ¬ (h.ob d = true)
  · have hno : ch.hasOb d = false := by
      have := hok.bit d
      simp only at this
      rw [← this]; simpa using hbit0
    exact ⟨Page.walkStep_noInst ρ μ d a k ch hno st,
      fun hk => by subst hk; rw [Page.walkStep_fcSkip ρ μ d a ch hno st]⟩
  have hbit : h.ob d = true := Decidable.of_not_not hbit0
  have hm' : (if ch.isSplit then maybeSplit c a d (h, ch)
      else if c.o ch.pid then maybeOpen c d (h, ch) else maybeSealed c a d (h, ch)) = false := hm
  by_cases hsp : ch.isSplit = true
  · -- a sealed split page
    simp only [hsp, ite_true] at hm'
    unfold maybeSplit at hm'
    simp only [hbit, Bool.true_and] at hm'
    by_cases hcd : walkAbs a (cdOf a d) = true
    · simp only [hcd, ite_true] at hm'
      have hne : ch.cst ρ (some a) ≠ cdOf a d := by
        intro he
        rw [he] at hK1
        have : (slotSet c (some a) h ch).contains (cdOf a d) = true := by simpa using hK1
        rw [hm'] at this; cases this
      by_cases ha : a = .FA
      · subst ha
        have hk := hfa rfl
        subst hk
        exact ⟨Page.walkStep_noTake_FA ρ μ d ch hok.sp hok.val hne st, fun hk => by cases hk⟩
      · have hbad : bad a d (ch.cst ρ (some a)) = false := by
          unfold bad
          have h1 : (ch.cst ρ (some a) == cdOf a d) = false := by simpa using hne
          rw [h1]
          by_cases hao : a = .OOA
          · have := hooa hao
            simp [this]
          · simp [hao]
        exact Page.walkStep_noTake ρ μ d a k ha hcd ch hok.sp hok.val hbad st
    · simp only [hcd, Bool.false_eq_true, ite_false] at hm'
      have hu : ch.cst ρ (some a) = unit a := by
        rw [List.any_eq_false] at hm'
        have := hm' _ hK1
        simpa using this
      rw [Page.walkStep_noop ρ μ d a k ch hok.sp hok.val hu st]
      exact ⟨rfl, fun _ => rfl⟩
  · -- a rule or a policy
    have hsp' : ch.isSplit = false := by simpa using hsp
    simp only [hsp', Bool.false_eq_true, ite_false] at hm'
    have hval : (ch.tv ρ).2 ≠ d.toV := by
      by_cases hop : c.o ch.pid = true
      · simp only [hop, ite_true] at hm'
        unfold maybeOpen valueSet at hm'
        simp only [hbit, Bool.true_and] at hm'
        by_cases hviol : violated c.K h.own = true
        · have := cst_unit_of_own c ρ hag hok.sv hok.val hviol
          rw [Page.value_of_unit ρ a ch hsp' this]
          exact fun h' => eff_ne_NA d h'.symm
        · simp only [hviol, Bool.false_eq_true, ite_false] at hm'
          intro hv
          have hmem : d.toV ∈ img (fun x : T3 × V6 => x.2) (Page.pairs c ch) := by
            rw [mem_img]
            exact ⟨ch.tv ρ, Page.tv_mem_pairs c hn ρ hag ch hok.val hsp', hv⟩
          have : (img (fun x : T3 × V6 => x.2) (Page.pairs c ch)).contains d.toV = true := by
            simpa using hmem
          rw [hm'] at this; cases this
      · simp only [hop, Bool.false_eq_true, ite_false] at hm'
        unfold maybeSealed at hm'
        simp only [hbit, Bool.true_and] at hm'
        intro hv
        rw [Page.cst_of_value ρ a ch hsp' d hv] at hK1
        have : (slotSet c (some a) h ch).contains (cdOf a d) = true := by simpa using hK1
        rw [hm'] at this; cases this
    rw [Page.walkStep_member ρ μ d a k ch hsp']
    exact stepOf_ne k a d st _ _ _ _ hval

/-- **A unit that is `sure` has value d in every world**, and its header set is {γ(d)}. -/
theorem unit_sure (c : Cfg) (hn : c.naive = false) (ρ : Req) (hag : Agrees c.K ρ) (d : Eff)
    (a : Alg) (u : Hdr × Page) (hok : UnitOK c a u) (hsp : u.2.isSplit = false)
    (hs : (unitStat c a d u).sure = true) :
    (u.2.tv ρ).2 = d.toV ∧ ∀ x ∈ slotSet c (some a) u.1 u.2, x = cdOf a d := by
  obtain ⟨h, ch⟩ := u
  have hK1 : ch.cst ρ (some a) ∈ slotSet c (some a) h ch := cst_mem_slotSet c hn hag hok.sv hok.val
  have hs' : (if ch.isSplit then false
      else if c.o ch.pid then sureOpen c d (h, ch) else sureSealed c a d (h, ch)) = true := hs
  simp only at hsp
  simp only [hsp, Bool.false_eq_true, ite_false] at hs'
  by_cases hop : c.o ch.pid = true
  · simp only [hop, ite_true] at hs'
    unfold sureOpen valueSet at hs'
    by_cases hviol : violated c.K h.own = true
    · cases d <;> simp [hviol, Eff.toV] at hs'
    · simp only [hviol, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
        beq_iff_eq] at hs'
      have hall := hs'.1
      have hv : (ch.tv ρ).2 = d.toV :=
        hall _ (by rw [mem_img]; exact ⟨ch.tv ρ, Page.tv_mem_pairs c hn ρ hag ch hok.val hsp, rfl⟩)
      refine ⟨hv, ?_⟩
      intro x hx
      unfold slotSet at hx
      rcases headerSet_cases c hn (some a) h (c.o ch.pid) (fun _ => Page.contrib c (some a) ch) with
        ⟨ho, _⟩ | ⟨_, hop', _⟩ | ⟨_, hop', _⟩ | ⟨_, _, e⟩
      · rw [ho] at hviol; exact absurd rfl hviol
      · rw [hop] at hop'; cases hop'
      · rw [hop] at hop'; cases hop'
      · rw [e, Page.contrib_eq_pairs c (some a) ch hsp] at hx
        unfold contribOf at hx
        rw [mem_img] at hx
        obtain ⟨tv, htv, rfl⟩ := hx
        have h2 : tv.2 = d.toV := hall _ (by rw [mem_img]; exact ⟨tv, htv, rfl⟩)
        obtain ⟨r, w, hw⟩ := mem_pairs_form c ch tv htv
        rw [h2] at hw
        have ht := (valGiven_eff hw.symm).1
        rw [ht, h2]; rfl
  · simp only [hop, Bool.false_eq_true, ite_false] at hs'
    unfold sureSealed at hs'
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hs'
    obtain ⟨⟨hinj, hall⟩, _⟩ := hs'
    refine ⟨?_, hall⟩
    have hc := hall _ hK1
    rw [Page.cst_eq ρ (some a) ch hsp] at hc
    exact gammaInj_spec a _ _ d hinj hc

/-- Rule L, soundness of the scan: if the scan of the later units returns `fixed`, a
document-order walk over them collects nothing, wherever it ends. -/
theorem scan_sound (c : Cfg) (hn : c.naive = false) (ρ : Req) (hag : Agrees c.K ρ) (μ : ObMode)
    (d : Eff) (a : Alg) :
    ∀ us : List (Hdr × Page), (∀ u ∈ us, UnitOK c a u) →
      (a = .OOA → ∀ u ∈ us, u.2.cst ρ (some a) ≠ .e) → scanFixed c a d us = true →
      ∀ st, (unitsWalk ρ μ d a .first us st).1 = [] := by
  intro us
  induction us with
  | nil => intros; rfl
  | cons v vs ih =>
    intro hok hooa hscan st
    have hv := hok v (by simp)
    simp only [scanFixed] at hscan
    simp only [unitsWalk]
    by_cases hmaybe : (unitStat c a d v).maybe = true
    · simp [hmaybe] at hscan
    · have hm : (unitStat c a d v).maybe = false := by simpa using hmaybe
      simp only [hm, Bool.false_eq_true, ite_false] at hscan
      obtain ⟨n1, _⟩ := unit_not_maybe c hn ρ hag μ d a .first v hv (fun _ => rfl)
        (fun ha => hooa ha v (by simp)) hm st
      rw [n1]
      by_cases hall : (unitStat c a d v).allAbs = true
      · have hK1 := cst_mem_slotSet c hn hag hv.sv hv.val (ρ := ρ)
        have hw : walkAbs a (v.2.cst ρ (some a)) = true := by
          have : (slotSet c (some a) v.1 v.2).all (walkAbs a) = true := hall
          rw [List.all_eq_true] at this
          exact this _ hK1
        rw [Page.walkStep_flag_first ρ μ d a v.2 hv.sp hv.val st, hw, Bool.or_true, unitsWalk_stopped]
        rfl
      · simp only [hall, Bool.false_eq_true, ite_false] at hscan
        rw [ih (fun u hu => hok u (by simp [hu])) (fun ha u hu => hooa ha u (by simp [hu])) hscan]
        rfl

theorem Page.rule_carries (d : Eff) (pg : Page) (hr : pg.rulesOnly = true) (hs : pg.isSplit = false) :
    obsHas d pg.ownObs = pg.hasOb d := by
  cases pg with
  | rule => rfl
  | policy => simp [Page.rulesOnly] at hr
  | split => simp [Page.isSplit] at hs

/-- **Soundness of the walk over the units** (step 4 of the procedure, with and without
rule L).  If the walk returns `rest`, the reference walk of Definition 5 collects exactly
`rest` on every request that agrees with the known keys. -/
theorem walkUnits_sound (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) (hn : c.naive = false)
    (a : Alg) (first fc : Bool) (kd : WalkKind)
    (hkd : kd = if fc then .fc else if first then .first else .all)
    (hfc : fc = true → a ≠ .FA) (hfa : a = .FA → first = true)
    (ρ : Req) (hag : Agrees c.K ρ) (rec : Hdr → Page → Option (List Inst)) :
    ∀ us : List (Hdr × Page), (∀ u ∈ us, UnitOK c a u) →
      (a = .OOA → ∀ u ∈ us, u.2.cst ρ (some a) ≠ .e) →
      (fc = true → ∀ u ∈ us, u.2.rulesOnly = true) →
      (∀ u ∈ us, u.2.isSplit = false → (unitStat c a d u).sure = true →
        ∀ out, rec u.1 u.2 = some out → u.2.W ρ μ d = out) →
      ∀ rest, walkUnits ruleL c a d first fc rec us = some rest →
        (unitsWalk ρ μ d a kd us false).1 = rest := by
  have hkfa : a = .FA → kd = .first := by
    intro ha
    have h1 : fc = false := by
      cases hf : fc with
      | false => rfl
      | true => exact absurd ha (hfc hf)
    rw [hkd, h1, hfa ha]; rfl
  intro us
  induction us with
  | nil =>
    intro _ _ _ _ rest h
    simp only [walkUnits, Option.some.injEq] at h
    subst h; rfl
  | cons u us ih =>
    intro hok hooa hrc hrec rest h
    have hu := hok u (by simp)
    have ihh := ih (fun v hv => hok v (by simp [hv])) (fun ha v hv => hooa ha v (by simp [hv]))
      (fun hf v hv => hrc hf v (by simp [hv])) (fun v hv => hrec v (by simp [hv]))
    have hK1 : u.2.cst ρ (some a) ∈ slotSet c (some a) u.1 u.2 := cst_mem_slotSet c hn hag hu.sv hu.val
    simp only [walkUnits] at h
    simp only [unitsWalk]
    by_cases hskip : (fc && !u.1.ob d) = true
    · -- first-carrier walk, no expression for d below this unit
      simp only [hskip, ite_true] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip
      have hkdfc : kd = .fc := by rw [hkd, hskip.1]; rfl
      have hno : u.2.hasOb d = false := by rw [← hu.bit d]; exact hskip.2
      rw [hkdfc, Page.walkStep_fcSkip ρ μ d a u.2 hno false, ← hkdfc]
      exact ihh rest h
    · have hskip' : (fc && !u.1.ob d) = false := by simpa using hskip
      simp only [hskip', Bool.false_eq_true, ite_false] at h
      by_cases hmaybe0 : ¬ ((unitStat c a d u).maybe = true)
      · -- the unit cannot contribute
        have hm : (unitStat c a d u).maybe = false := by simpa using hmaybe0
        simp only [hm, Bool.not_false, ite_true] at h
        obtain ⟨n1, n2⟩ := unit_not_maybe c hn ρ hag μ d a kd u hu hkfa
          (fun ha => hooa ha u (by simp)) hm false
        rw [n1]
        by_cases hcond : (first && !fc && (unitStat c a d u).anyAbs) = true
        · simp only [hcond, ite_true] at h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨hfirst, hnfc⟩, hany⟩ := hcond
          have hkdf : kd = .first := by rw [hkd, hnfc, hfirst]; rfl
          rw [hkdf]
          by_cases hall : (unitStat c a d u).allAbs = true
          · simp only [hall, ite_true, Option.some.injEq] at h
            subst h
            have hw : walkAbs a (u.2.cst ρ (some a)) = true := by
              have : (slotSet c (some a) u.1 u.2).all (walkAbs a) = true := hall
              rw [List.all_eq_true] at this
              exact this _ hK1
            rw [Page.walkStep_flag_first ρ μ d a u.2 hu.sp hu.val false, hw, Bool.or_true,
              unitsWalk_stopped]
            rfl
          · simp only [hall, Bool.false_eq_true, ite_false] at h
            by_cases hl : (ruleL && scanFixed c a d us) = true
            · simp only [hl, ite_true, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true] at hl
              rw [scan_sound c hn ρ hag μ d a us (fun v hv => hok v (by simp [hv]))
                (fun ha v hv => hooa ha v (by simp [hv])) hl.2]
              rfl
            · simp [hl] at h
        · have hcond' : (first && !fc && (unitStat c a d u).anyAbs) = false := by simpa using hcond
          simp only [hcond', Bool.false_eq_true, ite_false] at h
          have hflag : (Page.walkStep ρ μ d a kd u.2 false).2 = false := by
            cases hf : fc with
            | true => exact n2 (by rw [hkd, hf]; rfl)
            | false =>
              cases hfi : first with
              | false =>
                have : kd = .all := by rw [hkd, hf, hfi]; rfl
                rw [this]; exact Page.walkStep_flag_all ρ μ d a u.2 false
              | true =>
                have hkdf : kd = .first := by rw [hkd, hf, hfi]; rfl
                rw [hkdf, Page.walkStep_flag_first ρ μ d a u.2 hu.sp hu.val false]
                rw [hf, hfi] at hcond'
                simp only [Bool.not_false, Bool.and_self, Bool.true_and] at hcond'
                have : (slotSet c (some a) u.1 u.2).any (walkAbs a) = false := hcond'
                rw [List.any_eq_false] at this
                simpa using this _ hK1
          rw [hflag]
          simpa using ihh rest h
      · -- the unit may contribute: it must be an opened or sealed rule / policy that is sure
        have hmaybe : (unitStat c a d u).maybe = true := Decidable.of_not_not hmaybe0
        simp only [hmaybe, Bool.not_true, Bool.false_eq_true, ite_false] at h
        by_cases hsp : u.2.isSplit = true
        · simp [hsp] at h
        · have hsp' : u.2.isSplit = false := by simpa using hsp
          simp only [hsp', Bool.false_eq_true, ite_false] at h
          by_cases hsure0 : ¬ ((unitStat c a d u).sure = true)
          · simp [hsure0] at h
          have hsure : (unitStat c a d u).sure = true := Decidable.of_not_not hsure0
          simp only [hsure, Bool.not_true, Bool.false_eq_true, ite_false] at h
          cases hr : rec u.1 u.2 with
          | none => simp [hr] at h
          | some sub =>
            simp only [hr] at h
            obtain ⟨hval, hks⟩ := unit_sure c hn ρ hag d a u hu hsp' hsure
            have hW := hrec u (by simp) hsp' hsure sub hr
            have hcst : u.2.cst ρ (some a) = cdOf a d := Page.cst_of_value ρ a u.2 hsp' d hval
            have hcdks : cdOf a d ∈ slotSet c (some a) u.1 u.2 := by rw [← hcst]; exact hK1
            rw [Page.walkStep_member ρ μ d a kd u.2 hsp', hval, hcst, hW]
            by_cases hbr : (fc || (first && (unitStat c a d u).allAbs)) = true
            · simp only [hbr, ite_true, Option.some.injEq] at h
              subst h
              cases hf : fc with
              | true =>
                have hkdfc : kd = .fc := by rw [hkd, hf]; rfl
                have hbit : u.1.ob d = true := by
                  rw [hf] at hskip'
                  simpa using hskip'
                have hcar : obsHas d u.2.ownObs = true := by
                  rw [Page.rule_carries d u.2 (hrc hf u (by simp)) hsp', ← hu.bit d]; exact hbit
                rw [hkdfc]
                simp only [stepOf, hcar, and_self, ite_true, Bool.false_eq_true, ite_false,
                  unitsWalk_stopped, List.append_nil]
              | false =>
                rw [hf] at hbr
                simp only [Bool.false_or, Bool.and_eq_true] at hbr
                have hkdf : kd = .first := by rw [hkd, hf, hbr.1]; rfl
                have hw : walkAbs a (cdOf a d) = true := by
                  have : (slotSet c (some a) u.1 u.2).all (walkAbs a) = true := hbr.2
                  rw [List.all_eq_true] at this
                  exact this _ hcdks
                rw [hkdf]
                simp only [stepOf, hw, ite_true, Bool.false_eq_true, ite_false, unitsWalk_stopped,
                  List.append_nil]
            · have hbr' : (fc || (first && (unitStat c a d u).allAbs)) = false := by simpa using hbr
              simp only [hbr', Bool.false_eq_true, ite_false] at h
              cases hwu : walkUnits ruleL c a d first fc rec us with
              | none => simp [hwu] at h
              | some rest' =>
                simp only [hwu, Option.map_some, Option.some.injEq] at h
                subst h
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hbr'
                obtain ⟨hf, hfa'⟩ := hbr'
                have hflagF : (stepOf kd a d false d.toV (cdOf a d) (obsHas d u.2.ownObs) sub)
                    = (sub, false) := by
                  rcases hfa' with hfi | hna
                  · have : kd = .all := by rw [hkd, hf, hfi]; rfl
                    rw [this]; simp [stepOf]
                  · cases hfi : first with
                    | false =>
                      have : kd = .all := by rw [hkd, hf, hfi]; rfl
                      rw [this]; simp [stepOf]
                    | true =>
                      have hkdf : kd = .first := by rw [hkd, hf, hfi]; rfl
                      have hw : walkAbs a (cdOf a d) = false := by
                        have hna' : (slotSet c (some a) u.1 u.2).all (walkAbs a) = false := hna
                        cases hwa : walkAbs a (cdOf a d) with
                        | false => rfl
                        | true =>
                          exfalso
                          have : (slotSet c (some a) u.1 u.2).all (walkAbs a) = true := by
                            rw [List.all_eq_true]
                            intro x hx; rw [hks x hx]; exact hwa
                          rw [hna'] at this; cases this
                      rw [hkdf]; simp [stepOf, hw]
                rw [hflagF]
                simp only
                rw [ihh rest' hwu]

/-! ## Part 5: Theorem 7 and Theorem 7′ -/

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.flatMap_cons]
    rw [h x (by simp), flatMap_congr' (fun y hy => h y (by simp [hy]))]

theorem ObExpr.inst_known (o : ObExpr) (K : Known) (ρ : Req) (hag : Agrees K ρ)
    (hk : o.keysKnown K = true) : o.inst K.completion = o.inst ρ := by
  unfold ObExpr.inst
  congr 2
  apply flatMap_congr'
  intro x hx
  unfold ObExpr.keysKnown at hk
  rw [List.all_eq_true] at hk
  have := hk x hx
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with hc | hkn
  · simp [Assign.pairsOn, hc]
  · cases hK : K x.key with
    | none => simp [hK] at hkn
    | some b => simp [Known.completion, hK, hag.eq hK]

/-- Step 3 of the procedure returns the own instances of every request that agrees with
the read keys. -/
theorem ownInst?_sound (K : Known) (ρ : Req) (hag : Agrees K ρ) (obs : List ObExpr) (d : Eff)
    (out : List Inst) (h : ownInst? K obs d = some out) : ownInst ρ obs d = out := by
  unfold ownInst? at h
  by_cases hall : ((obs.filter (·.eff == d)).all (·.keysKnown K)) = true
  · simp only [hall, ite_true, Option.some.injEq] at h
    subst h
    unfold ownInst
    apply List.map_congr_left
    intro o ho
    rw [List.all_eq_true] at hall
    exact (ObExpr.inst_known o K ρ hag (hall o ho)).symm
  · simp [hall] at h

theorem final_OOA_eff : ∀ (s : St) (d : Eff), final .OOA s = d.toV → s ≠ .e := by decide

theorem isFcAlg_ne_FA : ∀ a : Alg, isFcAlg a = true → a ≠ .FA := by decide

/-- **Soundness of Ob_μ(C, d), with and without rule L.**  If the procedure returns `out` on
a slot whose vertex has value d in every world of the cut, then W_μ of the vertex is `out`
on every request that agrees with the known keys. -/
theorem obProc_sound (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) (hn : c.naive = false) :
    ∀ (fuel : Nat) (h : Hdr) (pg : Page), pg.isSplit = false → pg.Valid → pg.ObWF →
      h.ob d = pg.hasOb d →
      ∀ out, obProc ruleL μ d c fuel h pg = some out →
      (∀ ρ, Agrees c.K ρ → (pg.tv ρ).2 = d.toV) →
      ∀ ρ, Agrees c.K ρ → pg.W ρ μ d = out := by
  intro fuel
  induction fuel with
  | zero => intro h pg _ _ _ _ out hp; simp [obProc] at hp
  | succ n ih =>
    intro h pg hsp hv hw hbit out hp hval ρ hag
    simp only [obProc] at hp
    by_cases hb : h.ob d = true
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false] at hp
      by_cases hop : c.o pg.pid = true
      · simp only [hop, Bool.not_true, Bool.false_eq_true, ite_false] at hp
        cases pg with
        | split => simp [Page.isSplit] at hsp
        | rule pid e tg cond obs =>
          simp only at hp
          simp only [Page.W]
          exact ownInst?_sound c.K ρ hag obs d out hp
        | policy pid a ord rc tg obs slots =>
          simp only at hp
          cases hown : ownInst? c.K obs d with
          | none => simp [hown] at hp
          | some own =>
            simp only [hown] at hp
            cases hwu : walkUnits ruleL c a d (μ != .all || ord || a == .FA)
                (μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d)) (obProc ruleL μ d c n)
                (Slots.units c slots) with
            | none => simp [hwu] at hp
            | some rest =>
              simp only [hwu, Option.map_some, Option.some.injEq] at hp
              subst hp
              have hv' : Slots.Valid a slots := hv
              have hw' : (rc = true → Slots.rulesOnly slots = true) ∧ Slots.ObWF slots := hw
              simp only [Page.W]
              rw [ownInst?_sound c.K ρ hag obs d own hown, Slots.walk_units ρ μ d a _ c hag slots hv' false]
              congr 1
              refine walkUnits_sound ruleL μ d c hn a (μ != .all || ord || a == .FA)
                (μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d)) (kindOf μ a ord rc d) rfl ?_ ?_
                ρ hag (obProc ruleL μ d c n) (Slots.units c slots) (Slots.units_ok c a slots hv' hw'.2)
                ?_ ?_ ?_ rest hwu
              · intro hf
                simp only [Bool.and_eq_true] at hf
                exact isFcAlg_ne_FA a hf.1.2
              · intro ha; simp [ha]
              · intro ha
                subst ha
                apply Slots.units_noE c ρ slots hv'
                have hvv := hval ρ hag
                simp only [Page.tv, policyVal] at hvv
                have h1 := (valGiven_eff hvv).2
                have h2 := f5_eq_eff _ _ _ d h1
                exact final_OOA_eff _ d h2
              · intro hf
                simp only [Bool.and_eq_true, beq_iff_eq] at hf
                exact Slots.units_rules c slots (hw'.1 hf.1.1.2)
              · intro u hu hus hsure out' hrec
                have hok := Slots.units_ok c a slots hv' hw'.2 u hu
                exact ih u.1 u.2 hus hok.val hok.wf (hok.bit d) out' hrec
                  (fun ρ' hag' => (unit_sure c hn ρ' hag' d a u hok hus hsure).1) ρ hag
      · simp [hop] at hp
    · have hb' : h.ob d = false := by simpa using hb
      simp only [hb', Bool.not_false, ite_true, Option.some.injEq] at hp
      subst hp
      exact Page.W_nil ρ μ d pg (by rw [← hbit]; exact hb')

/-- What Theorem 7 asks of the signed index: valid headers (Lemmas 2, 3, 5), exact hasOb
bits, rule-combining vertices over rules.  Nothing is asked of the `ordered` flag: since
WIRE v2.1 a first-applicable vertex is walked with a stop whatever the flag says. -/
structure Index.ObReady (ix : Index) : Prop where
  valid : ix.Valid
  wf : ix.root.ObWF
  bitP : ix.rootHdr.obP = ix.root.hasOb .P
  bitD : ix.rootHdr.obD = ix.root.hasOb .D

theorem Index.ObReady.bit {ix : Index} (h : ix.ObReady) (d : Eff) : ix.rootHdr.ob d = ix.root.hasOb d := by
  cases d
  · exact h.bitP
  · exact h.bitD

/-- **Theorem 7(1), soundness — and Theorem 7′ with `ruleL := true`.**  Let C be a cut
with V(C) = {d}, d ∈ {P, D}.  If Ob_μ(C, d) returns L, then W_μ(root) = L on every request
that agrees with r on the known keys, r included: an accepted certificate carries exactly
the instances the semantics μ prescribes (`first`, `all` or `fc`). -/
theorem theorem7_sound (ix : Index) (hr : ix.ObReady) (c : Cfg) (hn : c.naive = false) (d : Eff)
    (hacc : ix.accepts c d.toV) (ruleL : Bool) (μ : ObMode) (L : List Inst)
    (hproc : ix.obligations ruleL μ d c = some L) :
    ∀ ρ, Agrees c.K ρ → ix.root.W ρ μ d = L :=
  obProc_sound ruleL μ d c hn _ ix.rootHdr ix.root hr.valid.root hr.valid.pages hr.wf (hr.bit d) L hproc
    (fun ρ' hag' => certificate_sound ix hr.valid c hn ρ' hag' d.toV hacc)

/-- **Theorem 7(1)** for the procedure of U1. -/
theorem theorem7 (ix : Index) (hr : ix.ObReady) (c : Cfg) (hn : c.naive = false) (d : Eff)
    (hacc : ix.accepts c d.toV) (μ : ObMode) (L : List Inst)
    (hproc : ix.obligations false μ d c = some L) (ρ : Req) (hag : Agrees c.K ρ) :
    ix.value ρ = d.toV ∧ ix.root.W ρ μ d = L :=
  ⟨certificate_sound ix hr.valid c hn ρ hag d.toV hacc,
   theorem7_sound ix hr c hn d hacc false μ L hproc ρ hag⟩

/-- **Theorem 7′ (rule L).**  The procedure with the suffix look-ahead of U3 is sound for
the three semantics. -/
theorem theorem7' (ix : Index) (hr : ix.ObReady) (c : Cfg) (hn : c.naive = false) (d : Eff)
    (hacc : ix.accepts c d.toV) (μ : ObMode) (L : List Inst)
    (hproc : ix.obligations true μ d c = some L) (ρ : Req) (hag : Agrees c.K ρ) :
    ix.value ρ = d.toV ∧ ix.root.W ρ μ d = L :=
  ⟨certificate_sound ix hr.valid c hn ρ hag d.toV hacc,
   theorem7_sound ix hr c hn d hacc true μ L hproc ρ hag⟩

/-! ### Rule L accepts whatever the U1 test accepts -/

theorem walkUnits_ruleL (c : Cfg) (a : Alg) (d : Eff) (first fc : Bool)
    (rec rec' : Hdr → Page → Option (List Inst))
    (hrec : ∀ h pg out, rec h pg = some out → rec' h pg = some out) :
    ∀ (us : List (Hdr × Page)) (rest : List Inst),
      walkUnits false c a d first fc rec us = some rest →
      walkUnits true c a d first fc rec' us = some rest := by
  intro us
  induction us with
  | nil => intro rest h; simpa [walkUnits] using h
  | cons u us ih =>
    intro rest h
    simp only [walkUnits] at h ⊢
    by_cases h1 : (fc && !u.1.ob d) = true
    · simp only [h1, ite_true] at h ⊢; exact ih rest h
    · simp only [h1, Bool.false_eq_true, ite_false] at h ⊢
      by_cases h2 : (!(unitStat c a d u).maybe) = true
      · simp only [h2, ite_true] at h ⊢
        by_cases h3 : (first && !fc && (unitStat c a d u).anyAbs) = true
        · simp only [h3, ite_true] at h ⊢
          by_cases h4 : (unitStat c a d u).allAbs = true
          · simp only [h4, ite_true] at h ⊢; exact h
          · simp [h4] at h
        · simp only [h3, Bool.false_eq_true, ite_false] at h ⊢; exact ih rest h
      · simp only [h2, Bool.false_eq_true, ite_false] at h ⊢
        by_cases h5 : u.2.isSplit = true
        · simp [h5] at h
        · simp only [h5, Bool.false_eq_true, ite_false] at h ⊢
          by_cases h6 : (!(unitStat c a d u).sure) = true
          · simp [h6] at h
          · simp only [h6, Bool.false_eq_true, ite_false] at h ⊢
            cases hr : rec u.1 u.2 with
            | none => simp [hr] at h
            | some sub =>
              simp only [hr] at h
              rw [hrec _ _ _ hr]
              simp only
              by_cases h7 : (fc || (first && (unitStat c a d u).allAbs)) = true
              · simp only [h7, ite_true] at h ⊢; exact h
              · simp only [h7, Bool.false_eq_true, ite_false] at h ⊢
                cases hw : walkUnits false c a d first fc rec us with
                | none => simp [hw] at h
                | some r =>
                  rw [ih r hw]
                  simpa [hw] using h

theorem obProc_ruleL (μ : ObMode) (d : Eff) (c : Cfg) :
    ∀ (fuel : Nat) (h : Hdr) (pg : Page) (out : List Inst),
      obProc false μ d c fuel h pg = some out → obProc true μ d c fuel h pg = some out := by
  intro fuel
  induction fuel with
  | zero => intro h pg out hp; simp [obProc] at hp
  | succ n ih =>
    intro h pg out hp
    simp only [obProc] at hp ⊢
    by_cases hb : (!h.ob d) = true
    · simp only [hb, ite_true] at hp ⊢; exact hp
    · simp only [hb, Bool.false_eq_true, ite_false] at hp ⊢
      by_cases hop : (!c.o pg.pid) = true
      · simp [hop] at hp
      · simp only [hop, Bool.false_eq_true, ite_false] at hp ⊢
        cases pg with
        | rule => exact hp
        | split => simp at hp
        | policy pid a ord rc tg obs slots =>
          simp only at hp ⊢
          cases hown : ownInst? c.K obs d with
          | none => simp [hown] at hp
          | some own =>
            simp only [hown] at hp ⊢
            cases hwu : walkUnits false c a d (μ != .all || ord || a == .FA)
                (μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d)) (obProc false μ d c n)
                (Slots.units c slots) with
            | none => simp [hwu] at hp
            | some rest =>
              rw [walkUnits_ruleL c a d _ _ (obProc false μ d c n) (obProc true μ d c n) (ih) _ rest hwu]
              simpa [hwu] using hp

/-- **Theorem 7′, second part.**  Rule L accepts every cut that the U1 test accepts, with
the same multiset of obligations; it never asks for more. -/
theorem ruleL_extends (ix : Index) (μ : ObMode) (d : Eff) (c : Cfg) (L : List Inst)
    (h : ix.obligations false μ d c = some L) : ix.obligations true μ d c = some L :=
  obProc_ruleL μ d c _ _ _ L h

/-! ### Items 3 and 4 of Theorem 7 -/

/-- **Theorem 7(3), pruning.**  A slot whose header has ob_d = 0 returns the empty multiset
at once: the subtree is never opened for the sake of obligations, whatever it holds and
whether or not it is opened. -/
theorem theorem7_pruning (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) (fuel : Nat) (h : Hdr)
    (pg : Page) (hb : h.ob d = false) : obProc ruleL μ d c (fuel + 1) h pg = some [] := by
  simp [obProc, hb]

theorem f5_fixed : ∀ (fp fd : Bool) (d : Eff), f5 fp fd d.toV = d.toV →
    (match d with
      | .P => fp
      | .D => fd) = false := by decide

/-- **Theorem 7(4), first half.**  A vertex whose value is d has only succeeding
assignments in its own expressions of effect d. -/
theorem theorem7_f5 (ρ : Req) (pg : Page) (hs : pg.isSplit = false) (d : Eff)
    (hv : (pg.tv ρ).2 = d.toV) : f5Fail ρ pg.ownObs d = false := by
  cases pg with
  | split => simp [Page.isSplit] at hs
  | rule pid e tg cond obs =>
    simp only [Page.tv, ruleVal] at hv
    have h1 := (valGiven_eff hv).2
    have h2 := f5_eq_eff _ _ _ d h1
    unfold f5On at h1
    rw [h2] at h1
    have := f5_fixed _ _ d h1
    cases d <;> simpa [Page.ownObs] using this
  | policy pid a ord rc tg obs slots =>
    simp only [Page.tv, policyVal] at hv
    have h1 := (valGiven_eff hv).2
    have h2 := f5_eq_eff _ _ _ d h1
    unfold f5On at h1
    rw [h2] at h1
    have := f5_fixed _ _ d h1
    cases d <;> simpa [Page.ownObs] using this

/-- **Theorem 7(4), second half.**  An assignment of effect d that can fail on an unread key
keeps ψ(d) among the abstract values of d: the key must be read before the decision d is
certified. -/
theorem theorem7_f5_unread (K : Known) (obs : List ObExpr) (d : Eff)
    (hu : f5Unread K obs d = true) (hk : f5KnownFail K obs d = false) :
    psi d.toV ∈ f5Choices K obs d.toV := by
  cases d <;> simp [Eff.toV, f5Choices, hu, hk, psi]

/-! ### Theorem 7(2): completeness when every page is open and every key read -/

theorem Page.pairs_full (ρ : Req) (pg : Page) (hv : pg.Valid) (hs : pg.isSplit = false) :
    SetEq (Page.pairs (Cfg.fullOpen ρ) pg) [pg.tv ρ] := by
  cases pg with
  | split => simp [Page.isSplit] at hs
  | rule pid e tg cond obs =>
    simp only [Page.pairs, Page.tv, ruleVal, pairsOf]
    exact prod2_single (Fm.aset_full tg ρ) (ruleVT_full ρ e cond obs)
  | policy pid a ord rc tg obs slots =>
    simp only [Page.pairs, Page.tv, policyVal, pairsOf]
    exact prod2_single (Fm.aset_full tg ρ)
      (f5Set_full_single ρ obs (img_single (foldSets_single a (Slots.sets_full ρ a slots hv))))

mutual
theorem Page.unitsOf_height (c : Cfg) :
    (h : Hdr) → (pg : Page) → ∀ u ∈ Page.unitsOf c h pg, u.2.height ≤ pg.height
  | h, .rule .., u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu; subst hu; exact Nat.le_refl _
  | h, .policy .., u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu; subst hu; exact Nat.le_refl _
  | h, .split pid a inner, u, hu => by
      simp only [Page.unitsOf] at hu
      by_cases hviol : violated c.K h.own = true
      · simp [hviol] at hu
      · simp only [hviol, Bool.false_eq_true, ite_false] at hu
        by_cases hop : c.o pid = true
        · simp only [hop, ite_true] at hu
          simpa [Page.height] using Slots.units_height c inner u hu
        · simp only [hop, Bool.false_eq_true, ite_false, List.mem_singleton] at hu
          subst hu; exact Nat.le_refl _
theorem Slots.units_height (c : Cfg) :
    (ss : Slots) → ∀ u ∈ Slots.units c ss, u.2.height ≤ ss.height
  | .nil, u, hu => by simp [Slots.units] at hu
  | .cons h ch rest, u, hu => by
      simp only [Slots.units, List.mem_append] at hu
      simp only [Slots.height]
      rcases hu with hu | hu
      · exact Nat.le_trans (Page.unitsOf_height c h ch u hu) (Nat.le_max_left _ _)
      · exact Nat.le_trans (Slots.units_height c rest u hu) (Nat.le_max_right _ _)
end

mutual
theorem Page.unitsOf_full (ρ : Req) :
    (h : Hdr) → (pg : Page) → ∀ u ∈ Page.unitsOf (Cfg.fullOpen ρ) h pg, u.2.isSplit = false
  | h, .rule .., u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu; subst hu; rfl
  | h, .policy .., u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu; subst hu; rfl
  | h, .split pid a inner, u, hu => by
      simp only [Page.unitsOf] at hu
      by_cases hviol : violated (Cfg.fullOpen ρ).K h.own = true
      · simp [hviol] at hu
      · simp only [hviol, Bool.false_eq_true, ite_false] at hu
        have hop : (Cfg.fullOpen ρ).o pid = true := rfl
        simp only [hop, ite_true] at hu
        exact Slots.units_full ρ inner u hu
theorem Slots.units_full (ρ : Req) :
    (ss : Slots) → ∀ u ∈ Slots.units (Cfg.fullOpen ρ) ss, u.2.isSplit = false
  | .nil, u, hu => by simp [Slots.units] at hu
  | .cons h ch rest, u, hu => by
      simp only [Slots.units, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Page.unitsOf_full ρ h ch u hu
      · exact Slots.units_full ρ rest u hu
end

theorem ownInst?_full (ρ : Req) (obs : List ObExpr) (d : Eff) :
    ∃ out, ownInst? (full ρ) obs d = some out := by
  unfold ownInst?
  have : ((obs.filter (·.eff == d)).all (·.keysKnown (full ρ))) = true := by
    rw [List.all_eq_true]
    intro o _
    unfold ObExpr.keysKnown
    rw [List.all_eq_true]
    intro x _
    simp [full]
  simp only [this, ite_true]
  exact ⟨_, rfl⟩

/-- On the full cut the walk over the units never fails. -/
theorem walkUnits_full (ruleL : Bool) (d : Eff) (ρ : Req) (a : Alg) (first fc : Bool)
    (rec : Hdr → Page → Option (List Inst)) :
    ∀ us : List (Hdr × Page), (∀ u ∈ us, UnitOK (Cfg.fullOpen ρ) a u) →
      (∀ u ∈ us, u.2.isSplit = false) →
      (∀ u ∈ us, (u.2.tv ρ).2 = d.toV → ∃ out, rec u.1 u.2 = some out) →
      ∃ rest, walkUnits ruleL (Cfg.fullOpen ρ) a d first fc rec us = some rest := by
  intro us
  induction us with
  | nil => intros; exact ⟨[], rfl⟩
  | cons u us ih =>
    intro hok hns hrec
    obtain ⟨rest', hrest'⟩ := ih (fun v hv => hok v (by simp [hv])) (fun v hv => hns v (by simp [hv]))
      (fun v hv => hrec v (by simp [hv]))
    have hu := hok u (by simp)
    have hsp := hns u (by simp)
    have hks : SetEq (slotSet (Cfg.fullOpen ρ) (some a) u.1 u.2) [u.2.cst ρ (some a)] :=
      slotSet_full ρ hu.sv (Page.contrib_full ρ (some a) u.2 hu.val)
    simp only [walkUnits]
    by_cases h1 : (fc && !u.1.ob d) = true
    · simp only [h1, ite_true]; exact ⟨rest', hrest'⟩
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : (!(unitStat (Cfg.fullOpen ρ) a d u).maybe) = true
      · simp only [h2, ite_true]
        by_cases h3 : (first && !fc && (unitStat (Cfg.fullOpen ρ) a d u).anyAbs) = true
        · simp only [h3, ite_true]
          -- the header set is a singleton, so "some" is "all"
          have hall : (unitStat (Cfg.fullOpen ρ) a d u).allAbs = true := by
            simp only [Bool.and_eq_true] at h3
            have hany : (slotSet (Cfg.fullOpen ρ) (some a) u.1 u.2).any (walkAbs a) = true := h3.2
            rw [List.any_eq_true] at hany
            obtain ⟨x, hx, hwx⟩ := hany
            show (slotSet (Cfg.fullOpen ρ) (some a) u.1 u.2).all (walkAbs a) = true
            rw [List.all_eq_true]
            intro y hy
            rw [hks.mem_single hy, ← hks.mem_single hx]; exact hwx
          simp only [hall, ite_true]; exact ⟨[], rfl⟩
        · simp only [h3, Bool.false_eq_true, ite_false]; exact ⟨rest', hrest'⟩
      · simp only [h2, Bool.false_eq_true, ite_false, hsp]
        have hmaybe : (unitStat (Cfg.fullOpen ρ) a d u).maybe = true := by simpa using h2
        -- an opened unit that may have value d has value d and is sure
        have hm' : (if u.2.isSplit then maybeSplit (Cfg.fullOpen ρ) a d u
            else if (Cfg.fullOpen ρ).o u.2.pid then maybeOpen (Cfg.fullOpen ρ) d u
            else maybeSealed (Cfg.fullOpen ρ) a d u) = true := hmaybe
        have hop : (Cfg.fullOpen ρ).o u.2.pid = true := rfl
        simp only [hsp, Bool.false_eq_true, ite_false, hop, ite_true] at hm'
        unfold maybeOpen at hm'
        simp only [Bool.and_eq_true] at hm'
        have hvs : valueSet (Cfg.fullOpen ρ) u = [d.toV] ∨
            SetEq (valueSet (Cfg.fullOpen ρ) u) [(u.2.tv ρ).2] := by
          unfold valueSet
          by_cases hviol : violated (Cfg.fullOpen ρ).K u.1.own = true
          · have hc := hm'.2
            unfold valueSet at hc
            simp only [hviol, ite_true] at hc
            cases d <;> simp [Eff.toV] at hc
          · simp only [hviol, Bool.false_eq_true, ite_false]
            exact Or.inr (img_single (Page.pairs_full ρ u.2 hu.val hsp))
        have hval : (u.2.tv ρ).2 = d.toV := by
          rcases hvs with hv1 | hv2
          · have hc := hm'.2
            unfold valueSet at hc hv1
            by_cases hviol : violated (Cfg.fullOpen ρ).K u.1.own = true
            · simp only [hviol, ite_true] at hc
              cases d <;> simp [Eff.toV] at hc
            · simp only [hviol, Bool.false_eq_true, ite_false] at hv1
              have := (img_single (f := fun x : T3 × V6 => x.2) (Page.pairs_full ρ u.2 hu.val hsp))
              rw [hv1] at this
              exact (this.mem_single (by simp)).symm
          · have hc : d.toV ∈ valueSet (Cfg.fullOpen ρ) u := by simpa using hm'.2
            exact (hv2.mem_single hc).symm
        have hsure : (unitStat (Cfg.fullOpen ρ) a d u).sure = true := by
          show (if u.2.isSplit then false
            else if (Cfg.fullOpen ρ).o u.2.pid then sureOpen (Cfg.fullOpen ρ) d u
            else sureSealed (Cfg.fullOpen ρ) a d u) = true
          simp only [hsp, Bool.false_eq_true, ite_false, hop, ite_true]
          unfold sureOpen
          have hc : d.toV ∈ valueSet (Cfg.fullOpen ρ) u := by simpa using hm'.2
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true',
            List.isEmpty_eq_false_iff_exists_mem]
          refine ⟨?_, ⟨_, hc⟩⟩
          intro x hx
          rcases hvs with hv1 | hv2
          · rw [hv1] at hx; simpa using hx
          · rw [hv2.mem_single hx, hval]
        simp only [hsure, Bool.not_true, Bool.false_eq_true, ite_false]
        obtain ⟨sub, hsub⟩ := hrec u (by simp) hval
        simp only [hsub]
        by_cases h7 : (fc || (first && (unitStat (Cfg.fullOpen ρ) a d u).allAbs)) = true
        · simp only [h7, ite_true]; exact ⟨sub, rfl⟩
        · simp only [h7, Bool.false_eq_true, ite_false, hrest', Option.map_some]
          exact ⟨_, rfl⟩

/-- **Theorem 7(2), completeness.**  When every page is open and every key read the
procedure returns: every header set is a singleton, every unit is either sure or not
maybe, and no failure can occur.  (An honest prover therefore reaches a certificate by
following the failure hints, each of which asks for a page or a key not yet in the cut.) -/
theorem theorem7_complete (ruleL : Bool) (μ : ObMode) (d : Eff) (ρ : Req) :
    ∀ (fuel : Nat) (h : Hdr) (pg : Page), pg.isSplit = false → pg.Valid → pg.ObWF →
      pg.height ≤ fuel → (pg.tv ρ).2 = d.toV →
      ∃ out, obProc ruleL μ d (Cfg.fullOpen ρ) fuel h pg = some out := by
  intro fuel
  induction fuel with
  | zero =>
    intro h pg hsp _ _ hh _
    cases pg with
    | rule => simp [Page.height] at hh
    | policy => simp [Page.height] at hh
    | split => simp [Page.isSplit] at hsp
  | succ n ih =>
    intro h pg hsp hv hw hh hval
    simp only [obProc]
    by_cases hb : (!h.ob d) = true
    · simp only [hb, ite_true]; exact ⟨[], rfl⟩
    · have hop : (Cfg.fullOpen ρ).o pg.pid = true := rfl
      simp only [hb, Bool.false_eq_true, ite_false, hop, Bool.not_true]
      cases pg with
      | split => simp [Page.isSplit] at hsp
      | rule pid e tg cond obs => exact ownInst?_full ρ obs d
      | policy pid a ord rc tg obs slots =>
        simp only
        obtain ⟨own, hown⟩ := ownInst?_full ρ obs d
        have hown' : ownInst? (Cfg.fullOpen ρ).K obs d = some own := hown
        simp only [hown']
        have hv' : Slots.Valid a slots := hv
        have hw' : (rc = true → Slots.rulesOnly slots = true) ∧ Slots.ObWF slots := hw
        have hok := Slots.units_ok (Cfg.fullOpen ρ) a slots hv' hw'.2
        obtain ⟨rest, hrest⟩ := walkUnits_full ruleL d ρ a (μ != .all || ord || a == .FA)
          (μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d)) (obProc ruleL μ d (Cfg.fullOpen ρ) n)
          (Slots.units (Cfg.fullOpen ρ) slots) hok (Slots.units_full ρ slots)
          (fun u hu hvu => ih u.1 u.2 (Slots.units_full ρ slots u hu) (hok u hu).val (hok u hu).wf
            (by
              have h1 := Slots.units_height (Cfg.fullOpen ρ) slots u hu
              simp only [Page.height] at hh
              omega) hvu)
        rw [hrest]
        exact ⟨_, rfl⟩

/-- **Theorem 7(2) for an index.**  On the full cut of a request with decision d ∈ {P, D}
the obligation test returns, and what it returns is W_μ(root) on the request. -/
theorem theorem7_complete_index (ix : Index) (hr : ix.ObReady) (ruleL : Bool) (μ : ObMode)
    (d : Eff) (ρ : Req) (hd : ix.value ρ = d.toV) :
    ∃ L, ix.obligations ruleL μ d (Cfg.fullOpen ρ) = some L ∧ ix.root.W ρ μ d = L := by
  obtain ⟨L, hL⟩ := theorem7_complete ruleL μ d ρ (ix.root.height + 1) ix.rootHdr ix.root
    hr.valid.root hr.valid.pages hr.wf (Nat.le_succ _) hd
  refine ⟨L, hL, ?_⟩
  have hacc : ix.accepts (Cfg.fullOpen ρ) d.toV := by
    have := slotSet_full ρ hr.valid.slot (Page.contrib_full ρ none ix.root hr.valid.pages)
    rw [ix.cst_root hr.valid ρ, hd] at this
    exact this
  exact theorem7_sound ix hr (Cfg.fullOpen ρ) rfl d hacc ruleL μ L hL ρ (agrees_full ρ)

/-! ## Theorem 7 for the index the compiler builds -/

mutual
/-- What Theorem 7 asks of a policy tree before it is compiled: a rule-combining vertex
combines rules. -/
def Page.SkelOb : Page → Prop
  | .rule .. => True
  | .policy _ _ _ rc _ _ slots =>
      (rc = true → Slots.rulesOnly slots = true) ∧ Slots.SkelOb slots
  | .split _ _ slots => Slots.SkelOb slots
def Slots.SkelOb : Slots → Prop
  | .nil => True
  | .cons _ ch rest => Page.SkelOb ch ∧ Slots.SkelOb rest
end

mutual
theorem Page.canonize_hasOb (m : Mode) (d : Eff) : (pg : Page) → (pg.canonize m).hasOb d = pg.hasOb d
  | .rule .. => rfl
  | .policy _ a _ _ _ _ slots => by
      simp only [Page.canonize, Page.hasOb]; rw [Slots.canonize_hasOb m d a slots]
  | .split _ a slots => by
      simp only [Page.canonize, Page.hasOb]; rw [Slots.canonize_hasOb m d a slots]
theorem Slots.canonize_hasOb (m : Mode) (d : Eff) (a : Alg) :
    (ss : Slots) → (ss.canonize m a).hasOb d = ss.hasOb d
  | .nil => rfl
  | .cons _ ch rest => by
      simp only [Slots.canonize, Slots.hasOb]
      rw [Page.canonize_hasOb m d ch, Slots.canonize_hasOb m d a rest]
end

mutual
theorem Page.canonize_rulesOnly (m : Mode) : (pg : Page) → (pg.canonize m).rulesOnly = pg.rulesOnly
  | .rule .. => rfl
  | .policy .. => rfl
  | .split _ a slots => by
      simp only [Page.canonize, Page.rulesOnly]; rw [Slots.canonize_rulesOnly m a slots]
theorem Slots.canonize_rulesOnly (m : Mode) (a : Alg) :
    (ss : Slots) → (ss.canonize m a).rulesOnly = ss.rulesOnly
  | .nil => rfl
  | .cons _ ch rest => by
      simp only [Slots.canonize, Slots.rulesOnly]
      rw [Page.canonize_rulesOnly m ch, Slots.canonize_rulesOnly m a rest]
end

mutual
/-- The compiler writes exact hasOb bits and keeps the two structural conditions. -/
theorem Page.canonize_obWF (m : Mode) : (pg : Page) → pg.SkelOb → (pg.canonize m).ObWF
  | .rule .., _ => trivial
  | .policy _ a _ _ _ _ slots, h => by
      have h' : (_ = true → Slots.rulesOnly slots = true) ∧ Slots.SkelOb slots := h
      exact ⟨fun hrc => by rw [Slots.canonize_rulesOnly]; exact h'.1 hrc,
        Slots.canonize_obWF m a slots h'.2⟩
  | .split _ a slots, h => Slots.canonize_obWF m a slots h
theorem Slots.canonize_obWF (m : Mode) (a : Alg) : (ss : Slots) → ss.SkelOb → (ss.canonize m a).ObWF
  | .nil, _ => trivial
  | .cons _ ch rest, h => by
      have h' : Page.SkelOb ch ∧ Slots.SkelOb rest := h
      exact ⟨rfl, rfl, Page.canonize_obWF m ch h'.1, Slots.canonize_obWF m a rest h'.2⟩
end

/-- The compiled index satisfies the hypotheses of Theorem 7. -/
theorem Index.build_obReady {m : Mode} (hm : m ≠ .naive) (root : Page) (hs : root.Skel)
    (hr : root.isSplit = false) (hw : root.SkelOb) : (Index.build m root).ObReady :=
  ⟨Index.canon_valid hm _ (Index.build_canon m root hs hr), Page.canonize_obWF m root hw, rfl, rfl⟩

/-- **Theorems 7 and 7′ for the compiled index** (modes (i) and (ii), fan-out and split
layout arbitrary, semantics `first`, `all` or `fc`, with or without rule L): if the
checker accepts the decision d and the obligation list L on a cut, then every request that
agrees with the known keys has decision d and W_μ(root) = L. -/
theorem theorem7_compiled {m : Mode} (hm : m ≠ .naive) (root : Page) (hs : root.Skel)
    (hr : root.isSplit = false) (hw : root.SkelOb) (c : Cfg) (hn : c.naive = false) (d : Eff)
    (hacc : (Index.build m root).accepts c d.toV) (ruleL : Bool) (μ : ObMode) (L : List Inst)
    (hproc : (Index.build m root).obligations ruleL μ d c = some L) (ρ : Req) (hag : Agrees c.K ρ) :
    (Index.build m root).value ρ = d.toV ∧ (Index.build m root).root.W ρ μ d = L :=
  let hrdy := Index.build_obReady hm root hs hr hw
  ⟨certificate_sound _ hrdy.valid c hn ρ hag d.toV hacc,
   theorem7_sound _ hrdy c hn d hacc ruleL μ L hproc ρ hag⟩

end CertHier
