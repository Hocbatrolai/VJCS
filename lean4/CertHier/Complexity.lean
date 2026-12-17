/-
  CertHier.Complexity — Lemma 4 (small worlds), Theorem 3 (a), (b), (b*), (c) and
  Proposition 9 (the lower bound and its two parts) (U1, Section 6).

  What is proved, and what is cited.  For each of the three reductions of Theorem 3 the
  mechanised statement is the two-way correctness of the reduction on the index the compiler
  builds (`Index.build .ii`): the instance is positive if and only if the source instance is.
  The hardness of the source problems (CNF-SAT, VERTEX COVER on cubic graphs and its
  APX-hardness, ∃∀-3DNF) and the counting of the reductions' running time are the classical
  results the paper cites (Cook-Levin, Tovey 1984, Alimonti-Kann 2000, Stockmeyer-Wrathall);
  they are not mechanised.  Theorem 3(c) is proved as the optimality of a bottom-up programme
  with dominance pruning (`optPages`), and Proposition 9 follows from it, from
  `Index.V_mono` and from `theorem1`.
-/
import CertHier.Exactness

namespace CertHier

/-! ## Common facts about cuts -/

/-- The cut that opens every page and knows K. -/
def Cfg.allOpen (K : Known) : Cfg := { K := K, o := fun _ => true, naive := false }

theorem Cfg.allOpen_withReq (K : Known) (ρ : Req) : (Cfg.allOpen K).withReq ρ = Cfg.fullOpen ρ := rfl

/-- With every page open and every key read, V is the singleton of the standard value. -/
theorem V_fullOpen (ix : Index) (hv : ix.Valid) (ρ : Req) :
    SetEq (ix.V (Cfg.fullOpen ρ)) [.v (ix.value ρ)] := by
  have hs := slotSet_full ρ hv.slot (Page.contrib_full ρ none ix.root hv.pages)
  rw [ix.cst_root hv ρ] at hs
  exact hs

/-- On a cut that opens every page, E(C) is the set of values of the requests that agree with
the known keys. -/
theorem E_allOpen (ix : Index) (hv : ix.Valid) (K : Known) (x : St) :
    ix.E (Cfg.allOpen K) x ↔ ∃ ρ, Agrees K ρ ∧ x = .v (ix.value ρ) := by
  constructor
  · rintro ⟨ρ, hag, hx⟩
    exact ⟨ρ, hag, (V_fullOpen ix hv ρ).mem_single hx⟩
  · rintro ⟨ρ, hag, rfl⟩
    exact ⟨ρ, hag, (V_fullOpen ix hv ρ).single_mem⟩

/-- A valid sealed slot keeps in its mask the contribution of every world. -/
theorem SlotValid.cst_mem_mask {p : Option Alg} {h : Hdr} {ch : Page} (hs : SlotValid p h ch)
    (hv : ch.Valid) (ρ : Req) : ch.cst ρ p ∈ h.mask :=
  hs.mask (Cfg.fullOpen ρ) rfl (Page.contrib_full ρ p ch hv).single_mem

/-- Every value of a world belongs to E(C) of every cut whose knowledge it agrees with. -/
theorem value_mem_E (ix : Index) (hv : ix.Valid) (c : Cfg) (hn : c.naive = false) (ρ : Req)
    (hag : Agrees c.K ρ) : ix.E c (.v (ix.value ρ)) :=
  (theorem1 ix hv c hn ρ hag).1

/-! ## Lemma 4: small worlds

The congruence half: the value of a world on a cut depends only on the values the world
gives to the occurrences of the cut (Definition 3) and on the known keys.  The construction
half: every world can be shrunk, key by key, to sub-bags that keep the witnesses of its true
existential tests and its unviolated constraints, and that keep emptiness, singleton-ness
and length ≥ 2; such a world gives every occurrence the same value. -/

/-- Two requests give the same value to an occurrence. -/
def Occ.same (ρ ρ' : Req) : Occ → Prop
  | .atom a => a.eval ρ = a.eval ρ'
  | .asg x => x.failsOn (ρ x.key) = x.failsOn (ρ' x.key)
  | .con c => c.violatedBy (ρ c.key) = c.violatedBy (ρ' c.key)

/-- ρ and ρ' agree on every occurrence of a list. -/
def SameOn (ρ ρ' : Req) (occs : List Occ) : Prop := ∀ o ∈ occs, o.same ρ ρ'

theorem SameOn.left {ρ ρ' : Req} {A B : List Occ} (h : SameOn ρ ρ' (A ++ B)) : SameOn ρ ρ' A :=
  fun o ho => h o (List.mem_append_left _ ho)

theorem SameOn.right {ρ ρ' : Req} {A B : List Occ} (h : SameOn ρ ρ' (A ++ B)) : SameOn ρ ρ' B :=
  fun o ho => h o (List.mem_append_right _ ho)

theorem full_completion (ρ : Req) : (full ρ).completion = ρ := rfl

/-- An atom whose keys are all known takes the same value on two requests that agree with the
knowledge. -/
theorem Atom.eval_agree {K : Known} {ρ ρ' : Req} (h1 : Agrees K ρ) (h2 : Agrees K ρ') (a : Atom)
    (hk : a.known K = true) : a.eval ρ = a.eval ρ' := by
  have e1 := Atom.eval_of_known a h1 hk
  have e2 := Atom.eval_of_known a h2 hk
  rw [full_completion] at e1 e2
  rw [e1, e2]

theorem Fm.aset_full_congr {ρ ρ' : Req} (f : Fm) (h : ∀ a ∈ f.atoms, a.eval ρ = a.eval ρ') :
    f.aset (full ρ) = f.aset (full ρ') := by
  induction f with
  | tt => rfl
  | ff => rfl
  | atom a =>
    simp only [Fm.aset]
    rw [Atom.aset_full, Atom.aset_full, h a (by simp [Fm.atoms])]
  | not f ih => simp only [Fm.aset]; rw [ih h]
  | and f g ihf ihg =>
    simp only [Fm.aset]
    rw [ihf (fun a ha => h a (by simp [Fm.atoms, ha])), ihg (fun a ha => h a (by simp [Fm.atoms, ha]))]
  | or f g ihf ihg =>
    simp only [Fm.aset]
    rw [ihf (fun a ha => h a (by simp [Fm.atoms, ha])), ihg (fun a ha => h a (by simp [Fm.atoms, ha]))]

theorem Fm.aset_congr_occ {K : Known} {ρ ρ' : Req} (h1 : Agrees K ρ) (h2 : Agrees K ρ') (f : Fm)
    (hs : SameOn ρ ρ' (f.occs K)) : f.aset (full ρ) = f.aset (full ρ') := by
  apply Fm.aset_full_congr
  intro a ha
  by_cases hk : a.known K = true
  · exact Atom.eval_agree h1 h2 a hk
  · exact hs (.atom a) (by simp [Fm.occs, ha, hk])

theorem f5Fail_congr {ρ ρ' : Req} {obs : List ObExpr} {d : Eff}
    (h : ∀ o ∈ obs, ∀ x ∈ o.assigns, x.fallible = true → x.failsOn (ρ x.key) = x.failsOn (ρ' x.key)) :
    f5Fail ρ obs d = f5Fail ρ' obs d := by
  cases h1 : f5Fail ρ obs d <;> cases h2 : f5Fail ρ' obs d
  · rfl
  · rw [f5Fail_iff] at h2
    obtain ⟨o, ho, he, x, hx, hf, hfails⟩ := h2
    have : f5Fail ρ obs d = true := f5Fail_iff.2 ⟨o, ho, he, x, hx, hf, by rw [h o ho x hx hf]; exact hfails⟩
    rw [h1] at this; cases this
  · rw [f5Fail_iff] at h1
    obtain ⟨o, ho, he, x, hx, hf, hfails⟩ := h1
    have : f5Fail ρ' obs d = true := f5Fail_iff.2 ⟨o, ho, he, x, hx, hf, by rw [← h o ho x hx hf]; exact hfails⟩
    rw [h2] at this; cases this
  · rfl

theorem f5Set_full_congr {ρ ρ' : Req} {obs : List ObExpr} (hP : f5Fail ρ obs .P = f5Fail ρ' obs .P)
    (hD : f5Fail ρ obs .D = f5Fail ρ' obs .D) (vT : List V6) :
    f5Set (full ρ) obs vT = f5Set (full ρ') obs vT := by
  have : f5Choices (full ρ) obs = f5Choices (full ρ') obs := by
    funext v; rw [f5Choices_full, f5Choices_full]; simp only [f5On, hP, hD]
  unfold f5Set; rw [this]

theorem obs_congr {K : Known} {ρ ρ' : Req} (h1 : Agrees K ρ) (h2 : Agrees K ρ') (obs : List ObExpr)
    (hs : SameOn ρ ρ' (obsOccs K obs)) (d : Eff) : f5Fail ρ obs d = f5Fail ρ' obs d := by
  apply f5Fail_congr
  intro o ho x hx hf
  cases hk : K x.key with
  | some b => rw [h1.eq hk, h2.eq hk]
  | none =>
    have hm : x ∈ unreadAsg K obs o.eff := mem_unreadAsg.2 ⟨o, ho, rfl, hx, hf, hk⟩
    have hin : Occ.asg x ∈ obsOccs K obs := by
      unfold obsOccs
      rw [List.mem_map]
      refine ⟨x, ?_, rfl⟩
      cases he : o.eff <;> rw [he] at hm <;> simp [hm]
    exact hs _ hin

theorem violated_congr {K : Known} {ρ ρ' : Req} (h1 : Agrees K ρ) (h2 : Agrees K ρ') (cons : List Con)
    (hs : SameOn ρ ρ' (conOccs K cons)) : violated (full ρ) cons = violated (full ρ') cons := by
  have key : ∀ c ∈ cons, c.violatedBy (ρ c.key) = c.violatedBy (ρ' c.key) := by
    intro c hc
    cases hk : K c.key with
    | some b => rw [h1.eq hk, h2.eq hk]
    | none => exact hs (.con c) (by unfold conOccs; simp [hc, hk])
  cases A : violated (full ρ) cons <;> cases B : violated (full ρ') cons
  · rfl
  · rw [violated_iff] at B
    obtain ⟨c, hc, b, hb, hv⟩ := B
    have hb' : ρ' c.key = b := by simpa [full] using hb
    have : violated (full ρ) cons = true :=
      violated_iff.2 ⟨c, hc, ρ c.key, rfl, by rw [key c hc, hb']; exact hv⟩
    rw [A] at this; cases this
  · rw [violated_iff] at A
    obtain ⟨c, hc, b, hb, hv⟩ := A
    have hb' : ρ c.key = b := by simpa [full] using hb
    have : violated (full ρ') cons = true :=
      violated_iff.2 ⟨c, hc, ρ' c.key, rfl, by rw [← key c hc, hb']; exact hv⟩
    rw [B] at this; cases this
  · rfl

theorem conOccs_append (K : Known) (A B : List Con) : conOccs K (A ++ B) = conOccs K A ++ conOccs K B := by
  unfold conOccs; simp [List.filter_append]

/-! ### Set equality of folds -/

/-- Pointwise set equality of two lists of slot sets. -/
inductive EqL : List (List St) → List (List St) → Prop
  | nil : EqL [] []
  | cons {A B : List St} {As Bs : List (List St)} : SetEq A B → EqL As Bs → EqL (A :: As) (B :: Bs)

theorem EqL.subL : {As Bs : List (List St)} → EqL As Bs → SubL As Bs
  | _, _, .nil => SubL.nil
  | _, _, .cons h t => SubL.cons h.subset t.subL

theorem EqL.symm : {As Bs : List (List St)} → EqL As Bs → EqL Bs As
  | _, _, .nil => EqL.nil
  | _, _, .cons h t => EqL.cons h.symm t.symm

theorem foldSets_congr (a : Alg) {As Bs : List (List St)} (h : EqL As Bs) :
    SetEq (foldSets a As) (foldSets a Bs) :=
  SetEq.of_subsets (foldSets_mono a h.subL) (foldSets_mono a h.symm.subL)

theorem img_congr {β : Type} [DecidableEq β] {f : St → β} {A B : List St} (h : SetEq A B) :
    SetEq (img f A) (img f B) := SetEq.of_subsets (img_mono h.subset) (img_mono h.superset)

theorem f5Set_congr (K : Known) (obs : List ObExpr) {A B : List V6} (h : SetEq A B) :
    SetEq (f5Set K obs A) (f5Set K obs B) :=
  SetEq.of_subsets (f5Set_mono (Known.le_refl K) obs h.subset) (f5Set_mono (Known.le_refl K) obs h.superset)

theorem contribOf_pairs_congr (p : Option Alg) (r : Option Eff) (tvs : List T3) {A B : List V6}
    (h : SetEq A B) : SetEq (contribOf p (pairsOf r tvs A)) (contribOf p (pairsOf r tvs B)) :=
  SetEq.of_subsets (contribOf_mono p (pairsOf_mono r (fun _ hx => hx) h.subset))
    (contribOf_mono p (pairsOf_mono r (fun _ hx => hx) h.superset))

/-! ### The congruence theorem -/

/-- The header set of a sealed slot, under the sound header rule. -/
theorem slotSet_sealed (c : Cfg) (hn : c.naive = false) (p : Option Alg) (h : Hdr) (ch : Page)
    (hop : c.o ch.pid = false) :
    slotSet c p h ch = if violated c.K h.own then [unitP p]
      else if (!h.lift.isEmpty && violated c.K h.lift) then h.lmask else h.mask := by
  unfold slotSet headerSet; simp [hn, hop]

/-- The header set of an opened slot, under the sound header rule. -/
theorem slotSet_opened (c : Cfg) (hn : c.naive = false) (p : Option Alg) (h : Hdr) (ch : Page)
    (hop : c.o ch.pid = true) :
    slotSet c p h ch = if violated c.K h.own then [unitP p] else Page.contrib c p ch := by
  unfold slotSet headerSet; simp [hn, hop]

theorem slot_congr {m : Mode} (hm : m ≠ .naive) (c : Cfg) (hn : c.naive = false) (p : Option Alg)
    (h : Hdr) (ch : Page) (hh : HdrCanon m p h ch)
    (hsp : ∀ pid a sl, ch = .split pid a sl → p = some a) (hcan : ch.Canon m)
    {ρ ρ' : Req} (h1 : Agrees c.K ρ) (h2 : Agrees c.K ρ')
    (ihp : SameOn ρ ρ' (Page.occs c ch) →
      SetEq (Page.contrib (c.withReq ρ) p ch) (Page.contrib (c.withReq ρ') p ch))
    (hs : SameOn ρ ρ' (slotOccs c h ch)) :
    SetEq (slotSet (c.withReq ρ) p h ch) (slotSet (c.withReq ρ') p h ch) := by
  have hval : ch.Valid := Page.canon_valid hm ch hcan
  rcases headerSet_cases c hn p h (c.o ch.pid) (fun _ => Page.contrib c p ch) with
    ⟨ho, _⟩ | ⟨ho, hop, hne, hl, _⟩ | ⟨ho, hop, hnl, _⟩ | ⟨ho, hop, _⟩
  · -- (H1): the own constraint is violated by a known key
    rw [slotSet_own (c.withReq ρ) p h ch (violated_mono h1 ho),
      slotSet_own (c.withReq ρ') p h ch (violated_mono h2 ho)]
    exact SetEq.refl _
  · -- (H2): sealed, lifted constraint violated: the own constraints decide
    have hocc : slotOccs c h ch = conOccs c.K h.own := by
      unfold slotOccs sealedCons; simp [ho, hop, hne, hl]
    rw [hocc] at hs
    have eo : violated (c.withReq ρ).K h.own = violated (c.withReq ρ').K h.own :=
      violated_congr h1 h2 h.own hs
    have el : violated (c.withReq ρ).K h.lift = violated (c.withReq ρ').K h.lift := by
      show violated (full ρ) h.lift = violated (full ρ') h.lift
      rw [violated_mono h1 hl, violated_mono h2 hl]
    rw [slotSet_sealed (c.withReq ρ) hn p h ch hop, slotSet_sealed (c.withReq ρ') hn p h ch hop, eo, el]
    exact SetEq.refl _
  · -- (H3): sealed: the own and the lifted constraints decide
    have hl' : violated c.K h.lift = false := by
      cases hv : violated c.K h.lift with
      | false => rfl
      | true => exact absurd ⟨violated_ne_nil hv, hv⟩ hnl
    have hocc : slotOccs c h ch = conOccs c.K (h.own ++ h.lift) := by
      unfold slotOccs sealedCons; simp [ho, hop, hl']
    rw [hocc, conOccs_append] at hs
    have eo : violated (c.withReq ρ).K h.own = violated (c.withReq ρ').K h.own :=
      violated_congr h1 h2 h.own hs.left
    have el : violated (c.withReq ρ).K h.lift = violated (c.withReq ρ').K h.lift :=
      violated_congr h1 h2 h.lift hs.right
    rw [slotSet_sealed (c.withReq ρ) hn p h ch hop, slotSet_sealed (c.withReq ρ') hn p h ch hop, eo, el]
    exact SetEq.refl _
  · -- (H4): opened: the page decides, up to the own constraints (Lemmas 2 and 5)
    have hocc : slotOccs c h ch = Page.occs c ch := by unfold slotOccs; simp [ho, hop]
    rw [hocc] at hs
    have ih := ihp hs
    have hset : ∀ σ : Req, slotSet (c.withReq σ) p h ch =
        if violated (full σ) h.own then [unitP p] else Page.contrib (c.withReq σ) p ch :=
      fun σ => slotSet_opened (c.withReq σ) hn p h ch hop
    have hunit : ∀ σ : Req, violated (full σ) h.own = true →
        SetEq (Page.contrib (c.withReq σ) p ch) [unitP p] := by
      intro σ hv
      have hall := contrib_unit_of_own hm p h ch hh hsp hcan (c.withReq σ) hn hv
      obtain ⟨x, hx⟩ := Page.contrib_nonempty (c.withReq σ) hn p ch hval
      rw [setEq_singleton]
      exact ⟨by rw [← hall x hx]; exact hx, hall⟩
    rw [hset ρ, hset ρ']
    by_cases v1 : violated (full ρ) h.own = true <;> by_cases v2 : violated (full ρ') h.own = true
    · simp only [v1, v2, ite_true]; exact SetEq.refl _
    · simp only [v1, ite_true, v2, Bool.false_eq_true, ite_false]
      exact ((ih.symm).trans (hunit ρ v1)).symm
    · simp only [v1, Bool.false_eq_true, ite_false, v2, ite_true]
      exact ih.trans (hunit ρ' v2)
    · simp only [v1, v2, Bool.false_eq_true, ite_false]; exact ih

mutual
/-- **Congruence.**  On a canonical index, two worlds of a cut that give the same values to
the occurrences below a page give the page the same set of contributions. -/
theorem Page.congr_occ {m : Mode} (hm : m ≠ .naive) (c : Cfg) (hn : c.naive = false)
    (p : Option Alg) {ρ ρ' : Req} (h1 : Agrees c.K ρ) (h2 : Agrees c.K ρ') :
    (pg : Page) → pg.Canon m → SameOn ρ ρ' (Page.occs c pg) →
      SetEq (Page.contrib (c.withReq ρ) p pg) (Page.contrib (c.withReq ρ') p pg)
  | .rule pid e tg cond obs, _, hs => by
      simp only [Page.occs] at hs
      have htg := Fm.aset_congr_occ h1 h2 tg hs.left.left
      have hob := obs_congr h1 h2 obs hs.right
      have hvt : ruleVT (full ρ) e cond obs = ruleVT (full ρ') e cond obs := by
        unfold ruleVT
        rw [f5Set_full_congr (hob .P) (hob .D)]
        cases cond with
        | none => rfl
        | some f =>
          simp only
          rw [Fm.aset_congr_occ h1 h2 f hs.left.right]
      show SetEq (contribOf p (pairsOf (some e) (tg.aset (full ρ)) (ruleVT (full ρ) e cond obs)))
        (contribOf p (pairsOf (some e) (tg.aset (full ρ')) (ruleVT (full ρ') e cond obs)))
      rw [htg, hvt]
      exact SetEq.refl _
  | .policy pid a ord rc tg obs slots, hc, hs => by
      simp only [Page.occs] at hs
      have htg := Fm.aset_congr_occ h1 h2 tg hs.left.left
      have hob := obs_congr h1 h2 obs hs.left.right
      have hsl := Slots.congr_occ hm c hn a h1 h2 slots hc hs.right
      show SetEq (contribOf p (pairsOf none (tg.aset (full ρ))
          (f5Set (full ρ) obs (img (final a) (foldSets a (Slots.sets (c.withReq ρ) a slots))))))
        (contribOf p (pairsOf none (tg.aset (full ρ'))
          (f5Set (full ρ') obs (img (final a) (foldSets a (Slots.sets (c.withReq ρ') a slots))))))
      rw [htg, f5Set_full_congr (hob .P) (hob .D)]
      exact contribOf_pairs_congr p none _ (f5Set_congr _ obs (img_congr (foldSets_congr a hsl)))
  | .split pid a slots, hc, hs => by
      simp only [Page.occs] at hs
      exact foldSets_congr a (Slots.congr_occ hm c hn a h1 h2 slots hc hs)
theorem Slots.congr_occ {m : Mode} (hm : m ≠ .naive) (c : Cfg) (hn : c.naive = false) (a : Alg)
    {ρ ρ' : Req} (h1 : Agrees c.K ρ) (h2 : Agrees c.K ρ') :
    (ss : Slots) → ss.Canon m a → SameOn ρ ρ' (Slots.occs c ss) →
      EqL (Slots.sets (c.withReq ρ) a ss) (Slots.sets (c.withReq ρ') a ss)
  | .nil, _, _ => by simp only [Slots.sets]; exact EqL.nil
  | .cons h ch rest, hc, hs => by
      have hc' : HdrCanon m (some a) h ch ∧ Page.splitOk a ch ∧ Page.Canon m ch ∧ Slots.Canon m a rest := hc
      have hsp : ∀ pid a' sl, ch = .split pid a' sl → some a = some a' := by
        intro pid a' sl he
        have := hc'.2.1
        rw [he] at this
        simp only [Page.splitOk] at this
        rw [this]
      have hs' : SameOn ρ ρ' (slotOccs c h ch ++ Slots.occs c rest) := hs
      rw [Slots.sets_cons, Slots.sets_cons]
      exact EqL.cons
        (slot_congr hm c hn (some a) h ch hc'.1 hsp hc'.2.2.1 h1 h2
          (Page.congr_occ hm c hn (some a) h1 h2 ch hc'.2.2.1) hs'.left)
        (Slots.congr_occ hm c hn a h1 h2 rest hc'.2.2.2 hs'.right)
end

/-- **Congruence at the root.**  Two worlds of a cut that give the same values to every
occurrence of the cut have the same abstract value set: V(C[ρ]) depends on ρ only through
the known keys and the occurrences. -/
theorem Index.V_congr {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) {ρ ρ' : Req} (h1 : Agrees c.K ρ) (h2 : Agrees c.K ρ')
    (hs : SameOn ρ ρ' (ix.occs c)) : SetEq (ix.V (c.withReq ρ)) (ix.V (c.withReq ρ')) := by
  have hsp : ∀ pid a sl, ix.root = .split pid a sl → (none : Option Alg) = some a := by
    intro pid a sl he
    have := hc.root
    rw [he] at this
    simp [Page.isSplit] at this
  exact slot_congr hm c hn none ix.rootHdr ix.root hc.slot hsp hc.pages h1 h2
    (Page.congr_occ hm c hn none h1 h2 ix.root hc.pages) hs

/-! ### The small world -/

/-- The first element of a bag that passes a test, as a list of at most one element. -/
def firstPass (p : Val → Bool) (b : Bag) : List Val := (b.find? p).toList

theorem firstPass_sub (p : Val → Bool) (b : Bag) : ∀ x ∈ firstPass p b, x ∈ b := by
  intro x hx
  unfold firstPass at hx
  cases h : b.find? p with
  | none => rw [h] at hx; simp at hx
  | some y => rw [h] at hx; simp at hx; subst hx; exact List.mem_of_find?_eq_some h

theorem firstPass_pass (p : Val → Bool) (b : Bag) (h : b.any p = true) : ∃ x ∈ firstPass p b, p x = true := by
  unfold firstPass
  cases hf : b.find? p with
  | none =>
    rw [List.find?_eq_none] at hf
    rw [List.any_eq_true] at h
    obtain ⟨x, hx, hp⟩ := h
    exact absurd hp (hf x hx)
  | some y => exact ⟨y, by simp, List.find?_some hf⟩

theorem firstPass_length (p : Val → Bool) (b : Bag) : (firstPass p b).length ≤ 1 := by
  unfold firstPass; cases b.find? p <;> simp

/-- A sub-bag that keeps the witnesses of a test keeps the value of the test. -/
theorem any_eq_of_wit {p : Val → Bool} {b b' : Bag} (hsub : ∀ x ∈ b', x ∈ b)
    (hw : ∀ x ∈ firstPass p b, x ∈ b') : b'.any p = b.any p := by
  cases hb : b.any p with
  | true =>
    obtain ⟨x, hx, hp⟩ := firstPass_pass p b hb
    exact List.any_eq_true.2 ⟨x, hw x hx, hp⟩
  | false =>
    rw [List.any_eq_false] at hb ⊢
    exact fun x hx => hb x (hsub x hx)

/-- The test of an existential one-key atom (`match`, `is_in`, `member`). -/
def Atom.passB (a : Atom) (x : Val) : Bool :=
  match a.kind with
  | .match => match a.consts.head? with
    | some c => a.fn.app c x
    | none => false
  | .isIn => match a.consts.head? with
    | some c => Val.eqv c x
    | none => false
  | .member => a.consts.any fun c => Val.eqv c x
  | _ => false

/-- The pair test of a two-key atom. -/
def Atom.pairB (a : Atom) (b1 : Bag) (x : Val) : Bool := b1.any fun y => a.fn.app x y

/-- The witnesses an occurrence needs in the bag of key k on the world ρ (at most two): the
first passing element of a true existential test, the first matching pair of a true two-key
atom, an element of S for an unviolated constraint (k, S). -/
def Occ.wit (ρ : Req) (k : Key) : Occ → List Val
  | .atom a =>
      if a.kind = .anyOfAny then
        match (ρ a.k0).find? (a.pairB (ρ a.k1)) with
        | none => []
        | some x => (if a.k0 = k then [x] else []) ++
            (if a.k1 = k then firstPass (fun y => a.fn.app x y) (ρ a.k1) else [])
      else if a.k0 = k then firstPass a.passB (ρ k) else []
  | .asg _ => []
  | .con c => if c.key = k then firstPass (fun x => c.vals.any fun s => Val.eqv s x) (ρ k) else []

theorem Occ.wit_sub (ρ : Req) (k : Key) (o : Occ) : ∀ x ∈ o.wit ρ k, x ∈ ρ k := by
  intro x hx
  cases o with
  | atom a =>
    simp only [Occ.wit] at hx
    split at hx
    · split at hx
      · simp at hx
      · rename_i y hy
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · split at hx
          · rename_i hk; simp at hx; subst hx; subst hk; exact List.mem_of_find?_eq_some hy
          · simp at hx
        · split at hx
          · rename_i hk; subst hk; exact firstPass_sub _ _ x hx
          · simp at hx
    · split at hx
      · exact firstPass_sub _ _ x hx
      · simp at hx
  | asg _ => simp [Occ.wit] at hx
  | con c =>
    simp only [Occ.wit] at hx
    split at hx
    · exact firstPass_sub _ _ x hx
    · simp at hx

theorem Occ.wit_length (ρ : Req) (k : Key) (o : Occ) :
    (o.wit ρ k).length ≤ if o.touches k then 2 else 0 := by
  cases o with
  | atom a =>
    simp only [Occ.wit]
    by_cases hk2 : a.kind = .anyOfAny
    · have htwo : a.two = true := by simp [Atom.two, hk2]
      have ht := Occ.touches_two htwo k
      simp only [hk2, ↓reduceIte]
      split
      · simp
      · rename_i y _
        have hfp := firstPass_length (fun z => a.fn.app y z) (ρ a.k1)
        by_cases hto : (Occ.atom a).touches k = true
        · simp only [hto, ↓reduceIte]
          rw [List.length_append]
          have e1 : (if a.k0 = k then [y] else []).length ≤ 1 := by split <;> simp
          have e2 : (if a.k1 = k then firstPass (fun z => a.fn.app y z) (ρ a.k1) else []).length ≤ 1 := by
            split
            · exact hfp
            · simp
          omega
        · have hn0 : ¬ a.k0 = k := fun h => hto (ht.2 (Or.inl h))
          have hn1 : ¬ a.k1 = k := fun h => hto (ht.2 (Or.inr h))
          simp [hn0, hn1]
    · have htwo : a.two = false := by simp [Atom.two, hk2]
      simp only [hk2, ↓reduceIte]
      split
      · rename_i h0
        have hto : (Occ.atom a).touches k = true := by
          simp [Occ.touches, Occ.keys, Atom.keys, htwo, h0]
        simp only [hto, ↓reduceIte]
        have := firstPass_length a.passB (ρ k); omega
      · simp
  | asg _ => simp [Occ.wit]
  | con c =>
    simp only [Occ.wit]
    split
    · rename_i h0
      have hto : (Occ.con c).touches k = true := by simp [Occ.touches, Occ.keys, h0]
      simp only [hto, ↓reduceIte]
      have := firstPass_length (fun x => c.vals.any fun s => Val.eqv s x) (ρ k); omega
    · simp

/-- Keep a bag of at most two elements; of a longer bag keep the witnesses and its first two
elements, so that emptiness, singleton-ness and length ≥ 2 are kept. -/
def shrinkBag (W b : Bag) : Bag := if b.length ≤ 2 then b else W ++ b.take 2

/-- The small world: every known key keeps its bag; every unread key keeps the witnesses of
the occurrences of the cut and at most two more elements. -/
def smallWorld (K : Known) (occs : List Occ) (ρ : Req) : Req := fun k =>
  match K k with
  | some b => b
  | none => shrinkBag (occs.flatMap (Occ.wit ρ k)) (ρ k)

/-- The relation between a bag of the small world and the bag it comes from. -/
structure BagSim (b' b : Bag) : Prop where
  sub : ∀ x ∈ b', x ∈ b
  empty : b'.isEmpty = b.isEmpty
  small : b.length ≤ 2 → b' = b
  big : 2 < b.length → 2 ≤ b'.length

theorem BagSim.refl (b : Bag) : BagSim b b := ⟨fun _ h => h, rfl, fun _ => rfl, fun h => by omega⟩

theorem bagSim_shrink (W b : Bag) (hW : ∀ x ∈ W, x ∈ b) : BagSim (shrinkBag W b) b := by
  unfold shrinkBag
  by_cases hb : b.length ≤ 2
  · simp only [hb, ↓reduceIte]; exact BagSim.refl b
  · simp only [hb, ↓reduceIte]
    have htake : (b.take 2).length = 2 := by rw [List.length_take]; omega
    refine ⟨?_, ?_, fun h => absurd h hb, fun _ => ?_⟩
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hW x hx
      · exact List.mem_of_mem_take hx
    · cases W <;> cases b <;> simp_all
    · rw [List.length_append]; omega

theorem smallWorld_sim {K : Known} {ρ : Req} (hag : Agrees K ρ) (occs : List Occ) (k : Key) :
    BagSim (smallWorld K occs ρ k) (ρ k) := by
  unfold smallWorld
  cases hk : K k with
  | some b => simp only; rw [hag.eq hk]; exact BagSim.refl b
  | none =>
    simp only
    apply bagSim_shrink
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨o, _, hx⟩ := hx
    exact Occ.wit_sub ρ k o x hx

theorem smallWorld_wit {K : Known} {ρ : Req} (hag : Agrees K ρ) (occs : List Occ) (k : Key)
    (o : Occ) (ho : o ∈ occs) : ∀ x ∈ o.wit ρ k, x ∈ smallWorld K occs ρ k := by
  intro x hx
  unfold smallWorld
  cases hk : K k with
  | some b => simp only; rw [← hag.eq hk]; exact Occ.wit_sub ρ k o x hx
  | none =>
    simp only
    unfold shrinkBag
    split
    · exact Occ.wit_sub ρ k o x hx
    · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨o, ho, hx⟩)

theorem smallWorld_agrees {K : Known} {ρ : Req} (occs : List Occ) : Agrees K (smallWorld K occs ρ) := by
  intro k b hk
  simp [full, smallWorld, hk]

/-! ### Every occurrence keeps its value in the small world -/

theorem evalB_exist (a : Atom) (hk : a.kind = .match ∨ a.kind = .isIn ∨ a.kind = .member) (b b1 : Bag) :
    a.evalB b b1 = if b.isEmpty then (if a.mbp0 then .U else .F) else if b.any a.passB then .T else .F := by
  rcases hk with hk | hk | hk
  · unfold Atom.evalB Atom.passB; rw [hk]
    cases a.consts.head? with
    | none => simp
    | some c => rfl
  · unfold Atom.evalB Atom.passB; rw [hk]
    cases a.consts.head? with
    | none => simp
    | some c => rfl
  · unfold Atom.evalB Atom.passB; rw [hk]

theorem evalB_single_long (a : Atom) (hk : a.kind = .cmp1 ∨ a.kind = .bool1) (b b1 : Bag)
    (hb : 2 ≤ b.length) : a.evalB b b1 = .U := by
  match b, hb with
  | _ :: _ :: _, _ => rcases hk with hk | hk <;> simp [Atom.evalB, hk]

theorem Occ.same_small {K : Known} {ρ : Req} (hag : Agrees K ρ) (occs : List Occ) (o : Occ) (ho : o ∈ occs) :
    o.same ρ (smallWorld K occs ρ) := by
  have sim := smallWorld_sim hag occs
  have wit := smallWorld_wit hag occs
  cases o with
  | atom a =>
    show a.eval ρ = a.eval (smallWorld K occs ρ)
    unfold Atom.eval
    by_cases hpair : a.kind = .anyOfAny
    · -- two-key atom: emptiness of both bags and the matching pair
      have e0 := (sim a.k0).empty
      have e1 := (sim a.k1).empty
      have hpb : (smallWorld K occs ρ a.k0).any (a.pairB (smallWorld K occs ρ a.k1)) =
          (ρ a.k0).any (a.pairB (ρ a.k1)) := by
        cases hb : (ρ a.k0).any (a.pairB (ρ a.k1)) with
        | true =>
          obtain ⟨x, hx, hp⟩ := firstPass_pass _ _ hb
          unfold firstPass at hx
          cases hf : (ρ a.k0).find? (a.pairB (ρ a.k1)) with
          | none => rw [hf] at hx; simp at hx
          | some x' =>
            rw [hf] at hx; simp at hx; subst hx
            have hx0 : x ∈ smallWorld K occs ρ a.k0 := wit a.k0 (.atom a) ho x (by
              simp only [Occ.wit, hpair, ite_true, hf]; simp)
            unfold Atom.pairB at hp
            obtain ⟨y, hy, hyp⟩ := firstPass_pass _ _ hp
            have hy1 : y ∈ smallWorld K occs ρ a.k1 := wit a.k1 (.atom a) ho y (by
              simp only [Occ.wit, hpair, ite_true, hf]; simp [hy])
            exact List.any_eq_true.2 ⟨x, hx0, List.any_eq_true.2 ⟨y, hy1, hyp⟩⟩
        | false =>
          rw [List.any_eq_false] at hb ⊢
          intro x hx hp
          apply hb x ((sim a.k0).sub x hx)
          unfold Atom.pairB at hp ⊢
          obtain ⟨y, hy, hyp⟩ := List.any_eq_true.1 hp
          exact List.any_eq_true.2 ⟨y, (sim a.k1).sub y hy, hyp⟩
      unfold Atom.evalB Atom.pairB at *
      rw [hpair]
      simp only
      rw [e0, e1, hpb]
    · have htwo : a.two = false := by simp [Atom.two, hpair]
      rw [Atom.evalB_one_key a htwo (ρ a.k0) (ρ a.k1) (ρ a.k0),
        Atom.evalB_one_key a htwo (smallWorld K occs ρ a.k0) (smallWorld K occs ρ a.k1) (smallWorld K occs ρ a.k0)]
      have s0 := sim a.k0
      by_cases hex : a.kind = .match ∨ a.kind = .isIn ∨ a.kind = .member
      · rw [evalB_exist a hex, evalB_exist a hex, s0.empty,
          any_eq_of_wit s0.sub (fun x hx => wit a.k0 (.atom a) ho x (by
            simp only [Occ.wit, hpair, ite_false, ite_true]; exact hx))]
      · have hs : a.kind = .cmp1 ∨ a.kind = .bool1 := by
          cases hk : a.kind <;> simp_all
        by_cases hl : (ρ a.k0).length ≤ 2
        · rw [s0.small hl]
        · rw [evalB_single_long a hs _ _ (by omega), evalB_single_long a hs _ _ (s0.big (by omega))]
  | asg x =>
    show x.failsOn (ρ x.key) = x.failsOn (smallWorld K occs ρ x.key)
    have s0 := sim x.key
    by_cases hl : (ρ x.key).length ≤ 2
    · rw [s0.small hl]
    · have h2 := s0.big (by omega)
      unfold Assign.failsOn
      rw [s0.empty]
      have e1 : ((ρ x.key).length != 1) = true := bne_iff_ne.2 (by omega)
      have e2 : ((smallWorld K occs ρ x.key).length != 1) = true := bne_iff_ne.2 (by omega)
      rw [e1, e2]
  | con c =>
    show c.violatedBy (ρ c.key) = c.violatedBy (smallWorld K occs ρ c.key)
    have s0 := sim c.key
    have hany := any_eq_of_wit (p := fun x => c.vals.any fun s => Val.eqv s x) s0.sub
      (fun x hx => wit c.key (.con c) ho x (by simp only [Occ.wit, ite_true]; exact hx))
    have hall : ∀ b : Bag, b.all (fun x => c.vals.all fun s => !Val.eqv s x) =
        !(b.any fun x => c.vals.any fun s => Val.eqv s x) := by
      intro b
      cases h : b.any (fun x => c.vals.any fun s => Val.eqv s x) with
      | true =>
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 h
        obtain ⟨s, hs, he⟩ := List.any_eq_true.1 hp
        simp only [Bool.not_true]
        rw [Bool.eq_false_iff]
        intro hall
        have := (List.all_eq_true.1 hall) x hx
        have := (List.all_eq_true.1 this) s hs
        rw [he] at this; cases this
      | false =>
        simp only [Bool.not_false]
        rw [List.all_eq_true]
        intro x hx
        rw [List.all_eq_true]
        intro s hs
        have := (List.any_eq_false.1 h) x hx
        rw [List.any_eq_true] at this
        cases he : Val.eqv s x
        · rfl
        · exact absurd ⟨s, hs, he⟩ this
    unfold Con.violatedBy
    rw [hall, hall, hany, s0.empty]

/-- The number of occurrences of a cut that read the key k (n_k of Lemma 4). -/
def occCount (occs : List Occ) (k : Key) : Nat := occs.countP fun o => o.touches k

theorem wit_flatMap_length (ρ : Req) (k : Key) :
    ∀ occs : List Occ, (occs.flatMap (Occ.wit ρ k)).length ≤ 2 * occCount occs k
  | [] => by simp [occCount]
  | o :: os => by
      rw [List.flatMap_cons, List.length_append]
      have ih := wit_flatMap_length ρ k os
      have ho := Occ.wit_length ρ k o
      unfold occCount at *
      rw [List.countP_cons]
      split at ho <;> rename_i h <;> simp only [h, ↓reduceIte] <;> omega

theorem smallWorld_length {K : Known} (occs : List Occ) (ρ : Req) (k : Key) (hk : K k = none) :
    (smallWorld K occs ρ k).length ≤ 2 * occCount occs k + 2 := by
  unfold smallWorld
  rw [hk]
  simp only
  unfold shrinkBag
  have := wit_flatMap_length ρ k occs
  split
  · omega
  · rw [List.length_append, List.length_take]; omega

/-- **Lemma 4 (small worlds).**  On an index built in mode (i) or (ii), every world ρ of a cut
C has a small companion ρ′: it agrees with the known keys, every bag of ρ′ is a sub-bag of the
bag of ρ, every unread key k has at most 2·n_k + 2 elements, n_k being the number of
occurrences of k in the cut (Definition 3), and the two worlds have the same abstract value
set on the cut — in particular the same value. -/
theorem lemma4_small_worlds {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (ρ : Req) (hag : Agrees c.K ρ) :
    Agrees c.K (smallWorld c.K (ix.occs c) ρ) ∧
    (∀ k, ∀ x ∈ smallWorld c.K (ix.occs c) ρ k, x ∈ ρ k) ∧
    (∀ k, c.K k = none → (smallWorld c.K (ix.occs c) ρ k).length ≤ 2 * occCount (ix.occs c) k + 2) ∧
    SetEq (ix.V (c.withReq (smallWorld c.K (ix.occs c) ρ))) (ix.V (c.withReq ρ)) := by
  refine ⟨smallWorld_agrees _, fun k => (smallWorld_sim hag _ k).sub, fun k hk => smallWorld_length _ ρ k hk, ?_⟩
  exact (Index.V_congr hm ix hc c hn hag (smallWorld_agrees _)
    (fun o ho => Occ.same_small hag (ix.occs c) o ho)).symm

/-- **Lemma 4, the paper's form.**  If a cut has a world of value v, it has one in which every
unread key has at most 2·n_k + 2 elements. -/
theorem lemma4 {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (x : St) (hx : ix.E c x) :
    ∃ ρ', Agrees c.K ρ' ∧ (∀ k, c.K k = none → (ρ' k).length ≤ 2 * occCount (ix.occs c) k + 2) ∧
      x ∈ ix.V (c.withReq ρ') := by
  obtain ⟨ρ, hag, hxv⟩ := hx
  obtain ⟨h1, _, h3, h4⟩ := lemma4_small_worlds hm ix hc c hn ρ hag
  exact ⟨_, h1, h3, h4.superset hxv⟩

/-- E(C) is the set of values of the small worlds: the certificate of the coNP and Σ₂ᴾ
membership arguments has bags of linear size. -/
theorem E_iff_small {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (x : St) :
    ix.E c x ↔ ∃ ρ', Agrees c.K ρ' ∧ (∀ k, c.K k = none → (ρ' k).length ≤ 2 * occCount (ix.occs c) k + 2) ∧
      x ∈ ix.V (c.withReq ρ') := by
  constructor
  · exact lemma4 hm ix hc c hn x
  · rintro ⟨ρ', h1, _, h3⟩; exact ⟨ρ', h1, h3⟩

/-! ## The gadgets of Theorem 3: common definitions -/

/-- The constants of the reductions. -/
def tVal : Val := .str "t"
def cVal : Val := .str "c"
def zVal : Val := .str "z"

/-- The test "v ∈ bag(k)" (`is_in`, MustBePresent unset): never Indeterminate. -/
def inAtom (k : Key) (v : Val) : Atom :=
  { kind := .isIn, fn := .eq, consts := [v], k0 := k, k1 := k, mbp0 := false, mbp1 := false, cf := false }

/-- The equality match "k = v" of a target (MustBePresent unset). -/
def eqAtom (k : Key) (v : Val) : Atom :=
  { kind := .match, fn := .eq, consts := [v], k0 := k, k1 := k, mbp0 := false, mbp1 := false, cf := false }

/-- n-ary conjunction and disjunction of the page format: left folds from `tt` and `ff`. -/
def Fm.andN (fs : List Fm) : Fm := fs.foldl .and .tt
def Fm.orN (fs : List Fm) : Fm := fs.foldl .or .ff

/-- A truth value as a Kleene value. -/
def b3 (b : Bool) : T3 := if b then .T else .F

theorem and3_b3 (x y : Bool) : and3 (b3 x) (b3 y) = b3 (x && y) := by cases x <;> cases y <;> rfl
theorem or3_b3 (x y : Bool) : or3 (b3 x) (b3 y) = b3 (x || y) := by cases x <;> cases y <;> rfl
theorem not3_b3 (x : Bool) : not3 (b3 x) = b3 (!x) := by cases x <;> rfl
theorem b3_inj {x y : Bool} (h : b3 x = b3 y) : x = y := by cases x <;> cases y <;> first | rfl | cases h

theorem inAtom_eval (k : Key) (v : Val) (ρ : Req) : (inAtom k v).eval ρ = b3 ((ρ k).any (Val.eqv v)) := by
  unfold Atom.eval Atom.evalB inAtom b3
  cases ρ k <;> simp

theorem eqAtom_eval (k : Key) (v : Val) (ρ : Req) : (eqAtom k v).eval ρ = b3 ((ρ k).any (Val.eqv v)) := by
  unfold Atom.eval Atom.evalB eqAtom b3
  cases ρ k <;> simp [Fn.app]

theorem foldl_and_map_eval (ρ : Req) {α : Type} (F : α → Fm) (g : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, (F x).eval ρ = b3 (g x)) →
    ∀ (acc : Fm) (bacc : Bool), acc.eval ρ = b3 bacc → ((xs.map F).foldl .and acc).eval ρ = b3 (bacc && xs.all g)
  | [], _, acc, bacc, h => by simp [h]
  | x :: xs, hxs, acc, bacc, h => by
      simp only [List.map_cons, List.foldl_cons, List.all_cons]
      rw [foldl_and_map_eval ρ F g xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (.and acc (F x)) (bacc && g x)
        (by simp only [Fm.eval]; rw [h, hxs x (by simp), and3_b3])]
      rw [Bool.and_assoc]

theorem foldl_or_map_eval (ρ : Req) {α : Type} (F : α → Fm) (g : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, (F x).eval ρ = b3 (g x)) →
    ∀ (acc : Fm) (bacc : Bool), acc.eval ρ = b3 bacc → ((xs.map F).foldl .or acc).eval ρ = b3 (bacc || xs.any g)
  | [], _, acc, bacc, h => by simp [h]
  | x :: xs, hxs, acc, bacc, h => by
      simp only [List.map_cons, List.foldl_cons, List.any_cons]
      rw [foldl_or_map_eval ρ F g xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (.or acc (F x)) (bacc || g x)
        (by simp only [Fm.eval]; rw [h, hxs x (by simp), or3_b3])]
      rw [Bool.or_assoc]

/-- The n-ary conjunction of formulas with truth values g is true when all of them are. -/
theorem andN_map_eval (ρ : Req) {α : Type} (F : α → Fm) (g : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, (F x).eval ρ = b3 (g x)) : (Fm.andN (xs.map F)).eval ρ = b3 (xs.all g) := by
  unfold Fm.andN
  rw [foldl_and_map_eval ρ F g xs h .tt true rfl]; simp

/-- The n-ary disjunction of formulas with truth values g is true when one of them is. -/
theorem orN_map_eval (ρ : Req) {α : Type} (F : α → Fm) (g : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, (F x).eval ρ = b3 (g x)) : (Fm.orN (xs.map F)).eval ρ = b3 (xs.any g) := by
  unfold Fm.orN
  rw [foldl_or_map_eval ρ F g xs h .ff false rfl]; simp

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp [h]

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

/-- The F5 step does nothing without expressions. -/
theorem f5On_nil (ρ : Req) (v : V6) : f5On ρ [] v = v := by
  cases v <;> rfl

/-- The slots of a list of pages, with default headers (the compiler recomputes them). -/
def slotsOf : List Page → Slots
  | [] => .nil
  | p :: ps => .cons default p (slotsOf ps)

theorem csts_slotsOf (ρ : Req) (a : Alg) : ∀ ps : List Page, (∀ p ∈ ps, p.isSplit = false) →
    Slots.csts ρ a (slotsOf ps) = (ps.map (Page.tv ρ)).map (fun c => gamma a c.1 c.2)
  | [], _ => rfl
  | p :: ps, h => by
      simp only [slotsOf, Slots.csts, List.map_cons]
      rw [Page.cst_eq ρ (some a) p (h p (by simp)), csts_slotsOf ρ a ps (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      rfl

/-- The value of a policy of target `tt` without expressions over non-split pages. -/
theorem value_policy (ρ : Req) (pid : Nat) (a : Alg) (ha : a ≠ .OOA) (ord rc : Bool) (ps : List Page)
    (hps : ∀ p ∈ ps, p.isSplit = false) :
    (Page.policy pid a ord rc .tt [] (slotsOf ps)).value ρ =
      final a (.v (combV a (ps.map fun p => (p.tv ρ).2))) := by
  simp only [Page.value, Page.tv, policyVal, Fm.eval, valGiven]
  rw [csts_slotsOf ρ a ps hps, foldSt_values a ha, f5On_nil, List.map_map]
  rfl

/-! ## Theorem 3(a): EXACT-STOP -/

/-- A literal: a variable and a sign. -/
structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

abbrev Clause := List Lit
abbrev CNF := List Clause

def Lit.holds (α : Nat → Bool) (l : Lit) : Bool := α l.var == l.pos
def CNF.holds (α : Nat → Bool) (φ : CNF) : Bool := φ.all fun cl => cl.any (Lit.holds α)

/-- The world of an assignment: x_k is "t ∈ bag(k)". -/
def worldOf (α : Nat → Bool) : Req := fun k => if α k then [tVal] else []

/-- The assignment a world gives to the variables. -/
def asgOf (ρ : Req) (k : Nat) : Bool := (ρ k).any (Val.eqv tVal)

theorem asgOf_worldOf (α : Nat → Bool) : asgOf (worldOf α) = α := by
  funext k
  unfold asgOf worldOf
  cases α k <;> simp [Val.eqv_refl]

def litFm (l : Lit) : Fm := if l.pos then .atom (inAtom l.var tVal) else .not (.atom (inAtom l.var tVal))

/-- The CNF as a condition (n-ary connectives of the page format). -/
def cnfFm (φ : CNF) : Fm := Fm.andN (φ.map fun cl => Fm.orN (cl.map litFm))

theorem litFm_eval (ρ : Req) (l : Lit) : (litFm l).eval ρ = b3 (l.holds (asgOf ρ)) := by
  unfold litFm Lit.holds asgOf
  cases hp : l.pos
  · simp only [Bool.false_eq_true, ↓reduceIte, Fm.eval]
    rw [inAtom_eval, not3_b3]
    cases (ρ l.var).any (Val.eqv tVal) <;> rfl
  · simp only [↓reduceIte, Fm.eval]
    rw [inAtom_eval]
    cases (ρ l.var).any (Val.eqv tVal) <;> rfl

theorem cnfFm_eval (ρ : Req) (φ : CNF) : (cnfFm φ).eval ρ = b3 (φ.holds (asgOf ρ)) := by
  unfold cnfFm CNF.holds
  exact andN_map_eval ρ _ _ φ (fun cl _ => orN_map_eval ρ litFm _ cl (fun l _ => litFm_eval ρ l))

/-- **The reduction of Theorem 3(a), first form**: FA[ rule Permit with condition φ ; rule Deny ]. -/
def cnfRoot (φ : CNF) : Page :=
  .policy 0 .FA true true .tt []
    (.cons default (.rule 1 .P .tt (some (cnfFm φ)) []) (.cons default (.rule 2 .D .tt none []) .nil))

/-- The index the compiler builds for it (header mode (ii)). -/
def cnfIndex (φ : CNF) : Index := Index.build .ii (cnfRoot φ)

theorem cnfIndex_valid (φ : CNF) : (cnfIndex φ).Valid :=
  Index.canon_valid (m := .ii) (by decide) _ (Index.build_canon .ii _ ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl)

/-- The decision of a world: Permit when it satisfies φ, Deny otherwise. -/
theorem cnfIndex_value (φ : CNF) (ρ : Req) :
    (cnfIndex φ).value ρ = if φ.holds (asgOf ρ) then .P else .D := by
  rw [cnfIndex, Index.build_value]
  simp only [cnfRoot, Page.value, Page.tv, policyVal, Slots.csts, Page.cst, ruleVal, cnfFm_eval, Fm.eval]
  cases φ.holds (asgOf ρ) <;> rfl

/-- **Theorem 3(a), hardness reduction.**  On the cut that opens the three pages and reads no
key, E(C) = {Deny} if and only if the CNF formula is unsatisfiable.  (EXACT-STOP is in coNP by
`E_iff_small`; CNF-SAT is NP-complete: cited.) -/
theorem theorem3a (φ : CNF) :
    (∀ x, (cnfIndex φ).E (Cfg.allOpen noKnowledge) x ↔ x = .v .D) ↔ ∀ α : Nat → Bool, φ.holds α = false := by
  have hv := cnfIndex_valid φ
  constructor
  · intro h α
    have hE : (cnfIndex φ).E (Cfg.allOpen noKnowledge) (.v ((cnfIndex φ).value (worldOf α))) :=
      (E_allOpen _ hv _ _).2 ⟨worldOf α, Known.none_le _, rfl⟩
    have h2 := (h _).1 hE
    rw [cnfIndex_value, asgOf_worldOf] at h2
    cases hα : φ.holds α
    · rfl
    · rw [hα] at h2; cases h2
  · intro h x
    rw [E_allOpen _ hv]
    constructor
    · rintro ⟨ρ, _, rfl⟩; rw [cnfIndex_value, h]; rfl
    · rintro rfl; exact ⟨fun _ => [], Known.none_le _, by rw [cnfIndex_value, h]; rfl⟩

/-- The two cases of the reduction on its own: E(C) = {D} when φ is unsatisfiable, and Permit
is a value of the cut when φ is satisfiable. -/
theorem theorem3a_sat (φ : CNF) (α : Nat → Bool) (hα : φ.holds α = true) :
    (cnfIndex φ).E (Cfg.allOpen noKnowledge) (.v .P) :=
  (E_allOpen _ (cnfIndex_valid φ) _ _).2 ⟨worldOf α, Known.none_le _, by
    rw [cnfIndex_value, asgOf_worldOf, hα]; rfl⟩

/-! ### Theorem 3(a), second form: a condition-free tree of depth three -/

/-- Permit for a true Boolean, Deny for a false one. -/
def pd (b : Bool) : V6 := if b then .P else .D

theorem joinPO_pd (x y : Bool) : joinPO (pd x) (pd y) = pd (x || y) := by cases x <;> cases y <;> rfl
theorem joinDO_pd (x y : Bool) : joinDO (pd x) (pd y) = pd (x && y) := by cases x <;> cases y <;> rfl

theorem foldl_joinPO_pd {α : Type} (g : α → Bool) :
    ∀ (xs : List α) (b : Bool), (xs.map fun x => pd (g x)).foldl joinPO (pd b) = pd (b || xs.any g)
  | [], b => by simp
  | x :: xs, b => by
      simp only [List.map_cons, List.foldl_cons, List.any_cons]
      rw [joinPO_pd, foldl_joinPO_pd g xs, Bool.or_assoc]

theorem foldl_joinDO_pd {α : Type} (g : α → Bool) :
    ∀ (xs : List α) (b : Bool), (xs.map fun x => pd (g x)).foldl joinDO (pd b) = pd (b && xs.all g)
  | [], b => by simp
  | x :: xs, b => by
      simp only [List.map_cons, List.foldl_cons, List.all_cons]
      rw [joinDO_pd, foldl_joinDO_pd g xs, Bool.and_assoc]

/-- A permit-overrides fold of Permit/Deny values: NA when empty, otherwise Permit iff one of
them is. -/
theorem combV_PO_pd {α : Type} (g : α → Bool) (xs : List α) :
    combV .PO (xs.map fun x => pd (g x)) = if xs = [] then .NA else pd (xs.any g) := by
  rw [combV_PO]
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons, List.foldl_cons, reduceCtorEq, ↓reduceIte, List.any_cons]
    have : joinPO .NA (pd (g x)) = pd (g x) := by cases g x <;> rfl
    rw [this, foldl_joinPO_pd]

theorem combV_DO_pd {α : Type} (g : α → Bool) (xs : List α) :
    combV .DO (xs.map fun x => pd (g x)) = if xs = [] then .NA else pd (xs.all g) := by
  rw [combV_DO]
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons, List.foldl_cons, reduceCtorEq, ↓reduceIte, List.all_cons]
    have : joinDO .NA (pd (g x)) = pd (g x) := by cases g x <;> rfl
    rw [this, foldl_joinDO_pd]

/-- The literal policy FA[ rule e₁ with target k = t ; rule e₂ ]: e₁ = Permit and e₂ = Deny
for x_k, the two effects exchanged for ¬x_k. -/
def litPol (pid : Nat) (l : Lit) : Page :=
  .policy pid .FA true true .tt []
    (slotsOf [.rule (pid + 1) (if l.pos then .P else .D) (.atom (eqAtom l.var tVal)) none [],
              .rule (pid + 2) (if l.pos then .D else .P) .tt none []])

def litPages (pid : Nat) : List Lit → List Page
  | [] => []
  | l :: ls => litPol pid l :: litPages (pid + 3) ls

/-- A clause is the PO set of its literal policies. -/
def clausePol (pid : Nat) (cl : Clause) : Page := .policy pid .PO false false .tt [] (slotsOf (litPages (pid + 1) cl))

def clausePages (pid : Nat) : List Clause → List Page
  | [] => []
  | cl :: cls => clausePol pid cl :: clausePages (pid + 1 + 3 * cl.length) cls

/-- **The reduction of Theorem 3(a), second form**: φ is the DO set of its clauses; no
condition anywhere; depth three. -/
def cnfTreeRoot (φ : CNF) : Page := .policy 0 .DO false false .tt [] (slotsOf (clausePages 1 φ))

def cnfTreeIndex (φ : CNF) : Index := Index.build .ii (cnfTreeRoot φ)

theorem skel_slotsOf (a : Alg) : ∀ ps : List Page, (∀ p ∈ ps, p.Skel ∧ p.isSplit = false) → (slotsOf ps).Skel a
  | [], _ => trivial
  | p :: ps, h => by
      have hp := h p (by simp)
      refine ⟨?_, hp.1, skel_slotsOf a ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩
      cases p with
      | split => simp [Page.isSplit] at hp
      | rule => trivial
      | policy => trivial

theorem litPol_skel (pid : Nat) (l : Lit) : (litPol pid l).Skel ∧ (litPol pid l).isSplit = false :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, rfl⟩

theorem litPages_skel : ∀ (pid : Nat) (cl : Clause), ∀ p ∈ litPages pid cl, p.Skel ∧ p.isSplit = false
  | _, [], p, hp => by simp [litPages] at hp
  | pid, l :: ls, p, hp => by
      simp only [litPages, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact litPol_skel pid l
      · exact litPages_skel (pid + 3) ls p hp

theorem clausePages_skel : ∀ (pid : Nat) (φ : CNF), ∀ p ∈ clausePages pid φ, p.Skel ∧ p.isSplit = false
  | _, [], p, hp => by simp [clausePages] at hp
  | pid, cl :: cls, p, hp => by
      simp only [clausePages, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨skel_slotsOf .PO _ (litPages_skel (pid + 1) cl), rfl⟩
      · exact clausePages_skel _ cls p hp

theorem cnfTreeIndex_valid (φ : CNF) : (cnfTreeIndex φ).Valid :=
  Index.canon_valid (m := .ii) (by decide) _
    (Index.build_canon .ii _ (skel_slotsOf .DO _ (clausePages_skel 1 φ)) rfl)

theorem litPol_value (ρ : Req) (pid : Nat) (l : Lit) : (litPol pid l).value ρ = pd (l.holds (asgOf ρ)) := by
  unfold litPol
  rw [value_policy ρ pid .FA (by decide) true true _ (by simp [Page.isSplit])]
  simp only [List.map, Page.tv, ruleVal, Fm.eval, eqAtom_eval, f5On_nil, combV_FA, List.foldl]
  unfold Lit.holds asgOf pd
  cases (ρ l.var).any (Val.eqv tVal) <;> cases l.pos <;> rfl

theorem litPages_values (ρ : Req) : ∀ (pid : Nat) (cl : Clause),
    (litPages pid cl).map (fun p => (p.tv ρ).2) = cl.map fun l => pd (l.holds (asgOf ρ))
  | _, [] => rfl
  | pid, l :: ls => by
      simp only [litPages, List.map_cons]
      rw [litPages_values ρ (pid + 3) ls]
      congr 1
      exact litPol_value ρ pid l

theorem clausePol_value (ρ : Req) (pid : Nat) (cl : Clause) :
    (clausePol pid cl).value ρ = if cl = [] then .NA else pd (cl.any (Lit.holds (asgOf ρ))) := by
  unfold clausePol
  rw [value_policy ρ pid .PO (by decide) false false _ (fun p hp => (litPages_skel (pid + 1) cl p hp).2),
    litPages_values, combV_PO_pd]
  split <;> rfl

theorem clausePages_values (ρ : Req) (hne : ∀ cl ∈ φ, cl ≠ []) : ∀ (pid : Nat),
    (clausePages pid φ).map (fun p => (p.tv ρ).2) = φ.map fun cl => pd (cl.any (Lit.holds (asgOf ρ))) := by
  induction φ with
  | nil => intro _; rfl
  | cons cl cls ih =>
    intro pid
    simp only [clausePages, List.map_cons]
    rw [ih (fun c hc => hne c (List.mem_cons_of_mem _ hc))]
    congr 1
    have := clausePol_value ρ pid cl
    rw [ite_neg' (hne cl (by simp))] at this
    exact this

/-- The decision of a world on the tree form: NA for the empty formula, otherwise Permit when
the world satisfies φ and Deny when it does not — provided no clause is empty. -/
theorem cnfTreeIndex_value (φ : CNF) (hne : ∀ cl ∈ φ, cl ≠ []) (ρ : Req) :
    (cnfTreeIndex φ).value ρ = if φ = [] then .NA else pd (φ.holds (asgOf ρ)) := by
  rw [cnfTreeIndex, Index.build_value]
  unfold cnfTreeRoot
  rw [value_policy ρ 0 .DO (by decide) false false _ (fun p hp => (clausePages_skel 1 φ p hp).2),
    clausePages_values ρ hne, combV_DO_pd]
  unfold CNF.holds
  split <;> rfl

/-- **Theorem 3(a), condition-free trees of depth three.**  If no clause is empty, then on the
cut that opens every page and reads no key, E(C) = {Deny} iff φ is unsatisfiable.  Every key
k is read only by the targets of the literal policies of x_k. -/
theorem theorem3a_tree (φ : CNF) (hne : ∀ cl ∈ φ, cl ≠ []) :
    (∀ x, (cnfTreeIndex φ).E (Cfg.allOpen noKnowledge) x ↔ x = .v .D) ↔ ∀ α : Nat → Bool, φ.holds α = false := by
  have hv := cnfTreeIndex_valid φ
  constructor
  · intro h α
    have hE : (cnfTreeIndex φ).E (Cfg.allOpen noKnowledge) (.v ((cnfTreeIndex φ).value (worldOf α))) :=
      (E_allOpen _ hv _ _).2 ⟨worldOf α, Known.none_le _, rfl⟩
    have h2 := (h _).1 hE
    rw [cnfTreeIndex_value φ hne, asgOf_worldOf] at h2
    cases hα : φ.holds α
    · rfl
    · rw [hα] at h2
      split at h2
      · cases h2
      · cases h2
  · intro h x
    have hφ : φ ≠ [] := by
      intro e; have := h (fun _ => true); rw [e] at this; cases this
    rw [E_allOpen _ hv]
    constructor
    · rintro ⟨ρ, _, rfl⟩; rw [cnfTreeIndex_value φ hne, h, ite_neg' hφ]; rfl
    · rintro rfl; exact ⟨fun _ => [], Known.none_le _, by rw [cnfTreeIndex_value φ hne, h, ite_neg' hφ]; rfl⟩

/-- **A boundary condition the paper does not state.**  The tree form needs non-empty clauses:
for the formula with one empty clause, which is unsatisfiable, the clause is an empty PO set of
value NotApplicable, the root is NotApplicable on every world, and E(C) = {NA} ≠ {Deny}. -/
theorem theorem3a_tree_needs_nonempty_clauses :
    (∀ α, CNF.holds α [[]] = false) ∧
    ∀ x, (cnfTreeIndex [[]]).E (Cfg.allOpen noKnowledge) x ↔ x = .v .NA := by
  refine ⟨fun α => rfl, fun x => ?_⟩
  rw [E_allOpen _ (cnfTreeIndex_valid _)]
  have hval : ∀ ρ, (cnfTreeIndex [[]]).value ρ = .NA := by
    intro ρ; rw [cnfTreeIndex, Index.build_value]; rfl
  constructor
  · rintro ⟨ρ, _, rfl⟩; rw [hval]
  · rintro rfl; exact ⟨fun _ => [], Known.none_le _, by rw [hval]⟩

/-! ## Theorem 3(b): MIN-CERT -/

/-- A finite graph: vertices are keys, edges are pairs of keys. -/
structure Graph where
  n : Nat
  edges : List (Nat × Nat)

/-- S covers every edge. -/
def IsCover (G : Graph) (S : List Nat) : Prop := ∀ e ∈ G.edges, e.1 ∈ S ∨ e.2 ∈ S

/-- The condition "c ∈ bag(k_u) and c ∈ bag(k_v)" of the Deny rule of the edge (u, v). -/
def edgeCond (e : Nat × Nat) : Fm := Fm.andN [.atom (inAtom e.1 cVal), .atom (inAtom e.2 cVal)]

def edgeRule (pid : Nat) (e : Nat × Nat) : Page := .rule pid .D .tt (some (edgeCond e)) []

def permitRule (pid : Nat) : Page := .rule pid .P .tt none []

/-- The rule pages ρ₁ … ρ_m, π (page numbers pid, pid + 1, …). -/
def vcPages (pid : Nat) : List (Nat × Nat) → List Page
  | [] => [permitRule pid]
  | e :: es => edgeRule pid e :: vcPages (pid + 1) es

/-- **The reduction of Theorem 3(b)**: DO[ ρ₁, …, ρ_m, π ], flat layout. -/
def vcRoot (G : Graph) : Page := .policy 0 .DO false true .tt [] (slotsOf (vcPages 1 G.edges))

def vcIndex (G : Graph) : Index := Index.build .ii (vcRoot G)

/-- The request: the bag {z} for every key. -/
def vcReq : Req := fun _ => [zVal]

theorem eqv_c_z : Val.eqv cVal zVal = false := by simp [Val.eqv, cVal, zVal, Val.num?]

/-! ### The compiled headers of a policy over target-free rules -/

/-- Every page is a rule without target. -/
def TTRules (ps : List Page) : Prop := ∀ p ∈ ps, ∃ pid e cond obs, p = .rule pid e .tt cond obs

theorem mkHdr_rule_own (m : Mode) (p : Option Alg) (pid : Nat) (e : Eff) (cond : Option Fm) (obs : List ObExpr) :
    (mkHdr m p (.rule pid e .tt cond obs)).own = [] := rfl

theorem mkHdr_rule_lift (m : Mode) (p : Option Alg) (pid : Nat) (e : Eff) (cond : Option Fm) (obs : List ObExpr) :
    (mkHdr m p (.rule pid e .tt cond obs)).lift = [] := by
  cases m <;> rfl

/-- A slot without constraints: opened, it holds the contribution of its page; sealed, its mask. -/
theorem slotSet_free (c : Cfg) (hn : c.naive = false) (p : Option Alg) (h : Hdr) (ch : Page)
    (ho : h.own = []) (hl : h.lift = []) :
    slotSet c p h ch = if c.o ch.pid then Page.contrib c p ch else h.mask := by
  unfold slotSet headerSet
  rw [ho, hl]
  cases c.o ch.pid <;> simp [violated_nil, hn]

theorem sets_TTRules (c : Cfg) (hn : c.naive = false) (a : Alg) :
    ∀ ps : List Page, TTRules ps →
      Slots.sets c a (Slots.canonize .ii a (slotsOf ps)) =
        ps.map fun q => if c.o q.pid then Page.contrib c (some a) q else Page.contrib staticCfg (some a) q
  | [], _ => rfl
  | q :: ps, h => by
      obtain ⟨pid, e, cond, obs, rfl⟩ := h q (by simp)
      simp only [slotsOf, Slots.canonize, Page.canonize, List.map_cons]
      rw [Slots.sets_cons, slotSet_free c hn (some a) _ _ (mkHdr_rule_own _ _ _ _ _ _) (mkHdr_rule_lift _ _ _ _ _ _),
        sets_TTRules c hn a ps (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
      rfl

theorem build_root (pid : Nat) (a : Alg) (ord rc : Bool) (ps : List Page) :
    (Index.build .ii (.policy pid a ord rc .tt [] (slotsOf ps))).root =
      .policy pid a ord rc .tt [] (Slots.canonize .ii a (slotsOf ps)) := rfl

theorem ccs_TTRules (a : Alg) : ∀ (q : Page) (ps : List Page), TTRules (q :: ps) →
    ∃ rest, Slots.ccs .ii a (Slots.canonize .ii a (slotsOf (q :: ps))) = [] :: rest
  | q, ps, h => by
      obtain ⟨pid, e, cond, obs, rfl⟩ := h q (by simp)
      exact ⟨_, rfl⟩

/-- The root header of a policy of target `tt` over a non-empty list of target-free rules has
no constraint: its V is its contribution when opened and its static mask when sealed. -/
theorem build_V_TTRules (c : Cfg) (hn : c.naive = false) (pid : Nat) (a : Alg) (ord rc : Bool) (q : Page)
    (ps : List Page) (h : TTRules (q :: ps)) :
    (Index.build .ii (.policy pid a ord rc .tt [] (slotsOf (q :: ps)))).V c =
      if c.o pid then Page.contrib c none (.policy pid a ord rc .tt [] (Slots.canonize .ii a (slotsOf (q :: ps))))
      else Page.contrib staticCfg none (.policy pid a ord rc .tt [] (Slots.canonize .ii a (slotsOf (q :: ps)))) := by
  obtain ⟨rest, hr⟩ := ccs_TTRules a q ps h
  unfold Index.V
  rw [build_root]
  apply slotSet_free c hn none
  · rfl
  · show canonLiftCons .ii none (Page.canonize .ii _) = []
    simp only [Page.canonize]
    unfold canonLiftCons liftKept rawLift conLift
    simp only [hr, mergeCons, List.map_nil, dedup, List.filter_nil, List.isEmpty_nil, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The contribution of a root policy of target `tt` without expressions. -/
theorem mem_rootContrib (c : Cfg) (pid : Nat) (a : Alg) (ord rc : Bool) (ss : Slots) (x : St) :
    x ∈ Page.contrib c none (.policy pid a ord rc .tt [] ss) ↔
      ∃ s ∈ foldSets a (Slots.sets c a ss), x = .v (final a s) := by
  simp only [Page.contrib, policyVT, Fm.aset]
  rw [mem_contribOf]
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    simp only [List.mem_singleton] at ht
    subst ht
    rw [mem_f5Set] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [mem_img] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have : v = final a s := by
      cases hf : final a s <;> rw [hf] at hv <;> simpa [f5Choices, f5KnownFail, f5Unread] using hv
    exact ⟨s, hs, by rw [this]; rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨.T, by simp, final a s, ?_, rfl⟩
    rw [mem_f5Set]
    refine ⟨final a s, mem_img.2 ⟨s, hs, rfl⟩, ?_⟩
    cases final a s <;> simp [f5Choices, f5KnownFail, f5Unread]

/-! ### Choices in a deny-overrides fold -/

theorem joinDO_D_right : ∀ v, joinDO v .D = .D := by decide

theorem foldl_DO_absorb : ∀ (xs : List St) (acc : St), St.v .D ∈ xs → xs.foldl (op .DO) acc = .v .D
  | [], _, h => by cases h
  | x :: xs, acc, h => by
      simp only [List.foldl_cons]
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · have : op .DO acc (.v .D) = .v .D := by
          show St.v (joinDO acc.toV (St.v .D).toV) = .v .D
          rw [show (St.v .D).toV = .D from rfl, joinDO_D_right]
        rw [this]
        exact foldl_fixed _ _ (fun y => by
          show St.v (joinDO (St.v .D).toV y.toV) = .v .D
          rw [show (St.v .D).toV = .D from rfl, joinDO_D_left]) xs
      · exact foldl_DO_absorb xs _ h

theorem pick_exists : ∀ (sets : List (List St)), (∀ S ∈ sets, ∃ x, x ∈ S) → ∃ xs, Pick xs sets
  | [], _ => ⟨[], .nil⟩
  | S :: rest, hne => by
      obtain ⟨x, hx⟩ := hne S (by simp)
      obtain ⟨xs, hxs⟩ := pick_exists rest (fun U hU => hne U (List.mem_cons_of_mem _ hU))
      exact ⟨x :: xs, .cons hx hxs⟩

theorem pick_through : ∀ (sets : List (List St)) (y : St), (∀ S ∈ sets, ∃ x, x ∈ S) → (∃ S ∈ sets, y ∈ S) →
    ∃ xs, Pick xs sets ∧ y ∈ xs
  | [], _, _, ⟨_, h, _⟩ => by cases h
  | S :: rest, y, hne, ⟨S', hS', hy⟩ => by
      rw [List.mem_cons] at hS'
      rcases hS' with rfl | hS'
      · obtain ⟨xs, hxs⟩ := pick_exists rest (fun U hU => hne U (List.mem_cons_of_mem _ hU))
        exact ⟨y :: xs, .cons hy hxs, by simp⟩
      · obtain ⟨x, hx⟩ := hne S (by simp)
        obtain ⟨xs, hxs, hyx⟩ := pick_through rest y (fun U hU => hne U (List.mem_cons_of_mem _ hU)) ⟨S', hS', hy⟩
        exact ⟨x :: xs, .cons hx hxs, List.mem_cons_of_mem _ hyx⟩

/-- A deny-overrides fold of non-empty sets one of which holds Deny holds Deny. -/
theorem foldSets_DO_D (sets : List (List St)) (hne : ∀ S ∈ sets, ∃ x, x ∈ S)
    (hD : ∃ S ∈ sets, St.v .D ∈ S) : St.v .D ∈ foldSets .DO sets := by
  obtain ⟨xs, hxs, hD⟩ := pick_through sets _ hne hD
  rw [mem_foldSets]
  exact ⟨xs, hxs, foldl_DO_absorb xs _ hD⟩

/-! ### The slots of the gadget -/

theorem inAtom_aset_none (K : Known) (k : Key) (v : Val) (hk : K k = none) :
    (inAtom k v).aset K = [.T, .F] := by
  simp [Atom.aset, Atom.known, Atom.keys, Atom.two, inAtom, hk, Atom.static, Atom.canU]

theorem inAtom_aset_some (K : Known) (k : Key) (v : Val) (b : Bag) (hk : K k = some b) :
    (inAtom k v).aset K = [b3 (b.any (Val.eqv v))] := by
  have hkn : (inAtom k v).known K = true := by simp [Atom.known, Atom.keys, Atom.two, inAtom, hk]
  simp only [Atom.aset, hkn, ↓reduceIte]
  rw [inAtom_eval]
  simp [Known.completion, hk]

theorem edgeCond_aset_T (K : Known) (e : Nat × Nat) (h1 : K e.1 = none) (h2 : K e.2 = none) :
    T3.T ∈ (edgeCond e).aset K := by
  simp only [edgeCond, Fm.andN, List.foldl, Fm.aset, inAtom_aset_none K _ _ h1, inAtom_aset_none K _ _ h2]
  decide

theorem edgeCond_aset_F (K : Known) (e : Nat × Nat) (h : K e.1 = some [zVal] ∨ K e.2 = some [zVal]) :
    ∀ t ∈ (edgeCond e).aset K, t = .F := by
  intro t ht
  simp only [edgeCond, Fm.andN, List.foldl, Fm.aset, mem_prod2] at ht
  obtain ⟨a, ⟨u, hu, w, hw, rfl⟩, b, hb, rfl⟩ := ht
  simp only [List.mem_singleton] at hu
  subst hu
  rcases h with h | h
  · rw [inAtom_aset_some K _ _ _ h] at hw
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [List.any_cons, List.any_nil, Bool.or_false, eqv_c_z]
    cases b <;> rfl
  · rw [inAtom_aset_some K _ _ _ h] at hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [List.any_cons, List.any_nil, Bool.or_false, eqv_c_z]
    cases w <;> rfl

theorem mem_edgeContrib (c : Cfg) (pid : Nat) (e : Nat × Nat) (x : St) :
    x ∈ Page.contrib c (some .DO) (edgeRule pid e) ↔
      ∃ cv ∈ (edgeCond e).aset c.K, x = .v (ruleValue .T (some cv) .D) := by
  simp only [Page.contrib, edgeRule, ruleVT, Fm.aset]
  rw [mem_contribOf]
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    simp only [List.mem_singleton] at ht
    subst ht
    rw [mem_f5Set] at hv
    obtain ⟨w, hw, hv⟩ := hv
    rw [mem_img] at hw
    obtain ⟨cv, hcv, rfl⟩ := hw
    refine ⟨cv, hcv, ?_⟩
    have : v = ruleValue .T (some cv) .D := by
      cases cv <;> simpa [ruleValue, f5Choices, f5KnownFail, f5Unread, psi, Eff.toV] using hv
    rw [this]
    cases cv <;> rfl
  · rintro ⟨cv, hcv, rfl⟩
    refine ⟨.T, by simp, ruleValue .T (some cv) .D, ?_, by cases cv <;> rfl⟩
    rw [mem_f5Set]
    refine ⟨_, mem_img.2 ⟨cv, hcv, rfl⟩, ?_⟩
    cases cv <;> simp [ruleValue, f5Choices, f5KnownFail, f5Unread, psi, Eff.toV]

theorem permit_contrib (c : Cfg) (pid : Nat) : ∀ x, x ∈ Page.contrib c (some .DO) (permitRule pid) ↔ x = .v .P := by
  intro x
  simp only [Page.contrib, permitRule, ruleVT, Fm.aset]
  rw [mem_contribOf]
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    simp only [List.mem_singleton] at ht
    subst ht
    have : v = .P := by simpa [f5Set, f5Choices, f5KnownFail, f5Unread, Eff.toV] using hv
    subst this; rfl
  · rintro rfl
    exact ⟨.T, by simp, .P, by simp [f5Set, f5Choices, f5KnownFail, f5Unread, Eff.toV], rfl⟩

theorem vcPages_TT : ∀ (pid : Nat) (es : List (Nat × Nat)), TTRules (vcPages pid es)
  | pid, [] => by
      intro p hp; simp only [vcPages, List.mem_singleton] at hp; subst hp; exact ⟨_, _, _, _, rfl⟩
  | pid, e :: es => by
      intro p hp
      simp only [vcPages, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨_, _, _, _, rfl⟩
      · exact vcPages_TT (pid + 1) es p hp

theorem vcPages_cons (pid : Nat) (es : List (Nat × Nat)) : ∃ q ps, vcPages pid es = q :: ps := by
  cases es <;> exact ⟨_, _, rfl⟩

/-! ### Counting the elements of a certificate -/

theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: A, B, hnd, hs => by
      have ha : a ∈ B := hs a (by simp)
      have hnd' := List.nodup_cons.1 hnd
      have hsub : ∀ x ∈ A, x ∈ B.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h => hnd'.1 (by subst h; exact hx))).2 (hs x (List.mem_cons_of_mem _ hx))
      have ih := nodup_subset_length_le hnd'.2 hsub
      rw [List.length_erase_of_mem ha] at ih
      have := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega

def CutElem.pageOf : CutElem → Option Nat
  | .page i => some i
  | .key _ => none

def CutElem.keyOf : CutElem → Option Key
  | .key k => some k
  | .page _ => none

theorem cut_length_split : ∀ L : List CutElem,
    L.length = (L.filterMap CutElem.pageOf).length + (L.filterMap CutElem.keyOf).length
  | [] => rfl
  | x :: L => by
      have ih := cut_length_split L
      cases x <;> simp [List.filterMap_cons, CutElem.pageOf, CutElem.keyOf, ih] <;> omega

theorem mem_pages {L : List CutElem} {i : Nat} : i ∈ L.filterMap CutElem.pageOf ↔ CutElem.page i ∈ L := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩; cases x <;> simp [CutElem.pageOf] at h; subst h; exact hx
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_keys {L : List CutElem} {k : Key} : k ∈ L.filterMap CutElem.keyOf ↔ CutElem.key k ∈ L := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩; cases x <;> simp [CutElem.keyOf] at h; subst h; exact hx
  · intro h; exact ⟨_, h, rfl⟩

/-- A certificate that opens the pages 0, …, N − 1 holds at least N page elements. -/
theorem pages_length_ge (L : List CutElem) (N : Nat) (h : ∀ i < N, CutElem.page i ∈ L) :
    N ≤ (L.filterMap CutElem.pageOf).length := by
  have := nodup_subset_length_le (A := List.range N) (B := L.filterMap CutElem.pageOf) List.nodup_range
    (fun i hi => mem_pages.2 (h i (List.mem_range.1 hi)))
  simpa using this

/-! ### The claim of the proof of Theorem 3(b) -/

theorem vcIndex_V (G : Graph) (c : Cfg) (hn : c.naive = false) :
    (vcIndex G).V c =
      if c.o 0 then Page.contrib c none (.policy 0 .DO false true .tt [] (Slots.canonize .ii .DO (slotsOf (vcPages 1 G.edges))))
      else Page.contrib staticCfg none (.policy 0 .DO false true .tt [] (Slots.canonize .ii .DO (slotsOf (vcPages 1 G.edges)))) := by
  obtain ⟨q, ps, hq⟩ := vcPages_cons 1 G.edges
  have h := build_V_TTRules c hn 0 .DO false true q ps (hq ▸ vcPages_TT 1 G.edges)
  unfold vcIndex vcRoot
  rw [hq]; exact h

/-- The slot set of a page of the gadget on a cut. -/
def vcSlot (c : Cfg) (q : Page) : List St :=
  if c.o q.pid then Page.contrib c (some .DO) q else Page.contrib staticCfg (some .DO) q

theorem vc_sets (G : Graph) (c : Cfg) (hn : c.naive = false) :
    Slots.sets c .DO (Slots.canonize .ii .DO (slotsOf (vcPages 1 G.edges))) = (vcPages 1 G.edges).map (vcSlot c) :=
  sets_TTRules c hn .DO _ (vcPages_TT 1 G.edges)

theorem staticCfg_sets (G : Graph) :
    Slots.sets staticCfg .DO (Slots.canonize .ii .DO (slotsOf (vcPages 1 G.edges))) =
      (vcPages 1 G.edges).map (vcSlot staticCfg) :=
  sets_TTRules staticCfg rfl .DO _ (vcPages_TT 1 G.edges)

theorem vcSlot_nonempty (c : Cfg) (hn : c.naive = false) :
    ∀ (start : Nat) (es : List (Nat × Nat)), ∀ S ∈ (vcPages start es).map (vcSlot c), ∃ x, x ∈ S := by
  intro start es S hS
  rw [List.mem_map] at hS
  obtain ⟨q, hq, rfl⟩ := hS
  obtain ⟨pid, e, cond, obs, rfl⟩ := vcPages_TT start es q hq
  unfold vcSlot
  split
  · exact Page.contrib_nonempty c hn (some .DO) (.rule pid e .tt cond obs) trivial
  · exact Page.contrib_nonempty staticCfg rfl (some .DO) (.rule pid e .tt cond obs) trivial

/-- Deny in the slot set of an edge rule: sealed, or opened with both of its keys unread. -/
theorem edge_D (c : Cfg) (pid : Nat) (e : Nat × Nat) (h : c.o pid = false ∨ (c.K e.1 = none ∧ c.K e.2 = none)) :
    St.v .D ∈ vcSlot c (edgeRule pid e) := by
  unfold vcSlot
  rcases h with h | ⟨h1, h2⟩
  · have h' : c.o (edgeRule pid e).pid = false := h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    exact (mem_edgeContrib staticCfg pid e _).2 ⟨.T, edgeCond_aset_T _ e rfl rfl, rfl⟩
  · split
    · exact (mem_edgeContrib c pid e _).2 ⟨.T, edgeCond_aset_T _ e h1 h2, rfl⟩
    · exact (mem_edgeContrib staticCfg pid e _).2 ⟨.T, edgeCond_aset_T _ e rfl rfl, rfl⟩

/-- On an opened root, Deny in some slot set puts Deny in V(C). -/
theorem vc_root_D (c : Cfg) (hn : c.naive = false) (G : Graph) (sets : List (List St))
    (hsets : sets = (vcPages 1 G.edges).map (vcSlot c)) (hD : ∃ S ∈ sets, St.v .D ∈ S) :
    St.v .D ∈ foldSets .DO sets := by
  apply foldSets_DO_D sets _ hD
  rw [hsets]; exact vcSlot_nonempty c hn 1 G.edges

theorem edge_mem_vcPages : ∀ (start : Nat) (es : List (Nat × Nat)) (e : Nat × Nat), e ∈ es →
    ∃ pid, edgeRule pid e ∈ vcPages start es ∧ start ≤ pid ∧ pid < start + es.length
  | _, [], _, h => by cases h
  | start, e' :: es, e, h => by
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨start, by simp [vcPages], Nat.le_refl _, by simp⟩
      · obtain ⟨pid, hp, h1, h2⟩ := edge_mem_vcPages (start + 1) es e h
        exact ⟨pid, by simp [vcPages, hp], by omega, by simp; omega⟩

theorem pid_edge_vcPages : ∀ (start : Nat) (es : List (Nat × Nat)) (pid : Nat), start ≤ pid → pid < start + es.length →
    ∃ e, edgeRule pid e ∈ vcPages start es
  | _, [], pid, h1, h2 => by simp at h2; omega
  | start, e :: es, pid, h1, h2 => by
      by_cases h : pid = start
      · subst h; exact ⟨e, by simp [vcPages]⟩
      · obtain ⟨e', he'⟩ := pid_edge_vcPages (start + 1) es pid (by omega) (by simp at h2; omega)
        exact ⟨e', by simp [vcPages, he']⟩

theorem vcRoot_D_static (G : Graph) (hm : G.edges ≠ []) :
    St.v .D ∈ Page.contrib staticCfg none (.policy 0 .DO false true .tt [] (Slots.canonize .ii .DO (slotsOf (vcPages 1 G.edges)))) := by
  rw [mem_rootContrib]
  refine ⟨.v .D, ?_, rfl⟩
  rw [staticCfg_sets]
  obtain ⟨e, es, he⟩ : ∃ e es, G.edges = e :: es := by
    cases h : G.edges with
    | nil => exact absurd h hm
    | cons e es => exact ⟨e, es, rfl⟩
  apply foldSets_DO_D _ (vcSlot_nonempty staticCfg rfl 1 G.edges)
  refine ⟨vcSlot staticCfg (edgeRule 1 e), List.mem_map.2 ⟨_, by rw [he]; simp [vcPages], rfl⟩, ?_⟩
  exact edge_D staticCfg 1 e (Or.inl rfl)

/-- **The claim of Theorem 3(b).**  When G has an edge, a cut for the request {z}, …, {z}
certifies Permit only if it opens the policy page and the page of every edge rule, and reads a
key of every edge. -/
theorem vc_claim (G : Graph) (hm : G.edges ≠ []) (c : Cfg) (hn : c.naive = false)
    (hacc : (vcIndex G).accepts c .P) :
    c.o 0 = true ∧ (∀ pid, 1 ≤ pid → pid ≤ G.edges.length → c.o pid = true) ∧
      ∀ e ∈ G.edges, c.K e.1 ≠ none ∨ c.K e.2 ≠ none := by
  have hP : ∀ x ∈ (vcIndex G).V c, x = .v .P := fun x hx => hacc.mem_single hx
  have hroot : c.o 0 = true := by
    cases h0 : c.o 0 with
    | true => rfl
    | false =>
      exfalso
      have := hP _ (by rw [vcIndex_V G c hn, h0]; exact vcRoot_D_static G hm)
      cases this
  have hV : ∀ S ∈ (vcPages 1 G.edges).map (vcSlot c), St.v .D ∈ S → False := by
    intro S hS hD
    have := hP (.v .D) (by
      rw [vcIndex_V G c hn, hroot]
      simp only [↓reduceIte]
      rw [mem_rootContrib]
      refine ⟨.v .D, ?_, rfl⟩
      rw [vc_sets G c hn]
      exact vc_root_D c hn G _ rfl ⟨S, hS, hD⟩)
    cases this
  refine ⟨hroot, ?_, ?_⟩
  · intro pid h1 h2
    obtain ⟨e, he⟩ := pid_edge_vcPages 1 G.edges pid h1 (by omega)
    cases hop : c.o pid with
    | true => rfl
    | false => exact (hV _ (List.mem_map.2 ⟨_, he, rfl⟩) (edge_D c pid e (Or.inl hop))).elim
  · intro e he
    obtain ⟨pid, hp, _, _⟩ := edge_mem_vcPages 1 G.edges e he
    by_cases h1 : c.K e.1 = none
    · by_cases h2 : c.K e.2 = none
      · exact (hV _ (List.mem_map.2 ⟨_, hp, rfl⟩) (edge_D c pid e (Or.inr ⟨h1, h2⟩))).elim
      · exact Or.inr h2
    · exact Or.inl h1

/-- The fold of the gadget when every edge rule yields NA and π yields Permit. -/
theorem foldSt_NA_P : ∀ (es : List (Nat × Nat)) (acc : St), acc = .v .NA →
    ((es.map fun _ => St.v .NA) ++ [St.v .P]).foldl (op .DO) acc = .v .P
  | [], acc, h => by subst h; rfl
  | _ :: es, acc, h => by
      subst h
      simp only [List.map_cons, List.cons_append, List.foldl_cons]
      exact foldSt_NA_P es _ rfl

theorem edge_contrib_NA (c : Cfg) (pid : Nat) (e : Nat × Nat)
    (h : c.K e.1 = some [zVal] ∨ c.K e.2 = some [zVal]) :
    SetEq (Page.contrib c (some .DO) (edgeRule pid e)) [.v .NA] := by
  rw [setEq_singleton]
  constructor
  · obtain ⟨t, ht⟩ := Fm.aset_nonempty (edgeCond e) c.K
    have := edgeCond_aset_F c.K e h t ht
    subst this
    exact (mem_edgeContrib c pid e _).2 ⟨.F, ht, rfl⟩
  · intro x hx
    obtain ⟨cv, hcv, rfl⟩ := (mem_edgeContrib c pid e x).1 hx
    rw [edgeCond_aset_F c.K e h cv hcv]; rfl

theorem vc_singL (c : Cfg) :
    ∀ (start : Nat) (es : List (Nat × Nat)), (∀ e ∈ es, c.K e.1 = some [zVal] ∨ c.K e.2 = some [zVal]) →
      (∀ pid, start ≤ pid → pid < start + es.length → c.o pid = true) →
      SingL ((vcPages start es).map (vcSlot c)) ((es.map fun _ => St.v .NA) ++ [St.v .P])
  | start, [], _, _ => by
      simp only [vcPages, List.map_cons, List.map_nil, List.nil_append]
      refine SingL.cons ?_ SingL.nil
      unfold vcSlot
      split
      · exact fun x => (permit_contrib c start x).trans (by simp)
      · exact fun x => (permit_contrib staticCfg start x).trans (by simp)
  | start, e :: es, hcov, hop => by
      simp only [vcPages, List.map_cons, List.cons_append]
      refine SingL.cons ?_ (vc_singL c (start + 1) es (fun e' he' => hcov e' (List.mem_cons_of_mem _ he'))
        (fun pid h1 h2 => hop pid (by omega) (by simp; omega)))
      have ho : c.o (edgeRule start e).pid = true := hop start (Nat.le_refl _) (by simp)
      unfold vcSlot
      simp only [ho, ↓reduceIte]
      exact edge_contrib_NA c start e (hcov e (by simp))

/-- **Theorem 3(b), MIN-CERT is NP-hard (the reduction).**  For every graph G and every K′:
there is a certificate of at most N_idx + K′ elements (opened index pages and read support
keys), N_idx = m + 1 in the flat layout, that the abstract checker accepts for Permit on the
request {z}, …, {z}, if and only if G has a vertex cover of at most K′ vertices.  (The NP-hardness
of VERTEX COVER is cited.) -/
theorem theorem3b (G : Graph) (K' : Nat) :
    (∃ L : List CutElem, (vcIndex G).accepts (cutOf vcReq [] L) .P ∧ L.length ≤ G.edges.length + 1 + K') ↔
    (∃ S : List Nat, IsCover G S ∧ S.length ≤ K') := by
  constructor
  · rintro ⟨L, hacc, hlen⟩
    by_cases hm : G.edges = []
    · refine ⟨[], fun e he => ?_, Nat.zero_le _⟩
      rw [hm] at he; cases he
    obtain ⟨h0, hpages, hcov⟩ := vc_claim G hm _ rfl hacc
    refine ⟨L.filterMap CutElem.keyOf, ?_, ?_⟩
    · intro e he
      have hknown : ∀ k, (cutOf vcReq [] L).K k ≠ none → k ∈ L.filterMap CutElem.keyOf := by
        intro k hk
        rw [mem_keys]
        simp only [cutOf] at hk
        split at hk
        · rename_i hc; simpa using hc
        · exact absurd rfl hk
      rcases hcov e he with h | h
      · exact Or.inl (hknown _ h)
      · exact Or.inr (hknown _ h)
    · have hsplit := cut_length_split L
      have hge := pages_length_ge L (G.edges.length + 1) (fun i hi => by
        have : (cutOf vcReq [] L).o i = true := by
          by_cases hi0 : i = 0
          · subst hi0; exact h0
          · exact hpages i (by omega) (by omega)
        simpa [cutOf] using this)
      omega
  · rintro ⟨S, hS, hlen⟩
    let L := (List.range (G.edges.length + 1)).map CutElem.page ++ S.map CutElem.key
    refine ⟨L, ?_, by simp [L]; omega⟩
    have ho : ∀ i, (cutOf vcReq [] L).o i = decide (i < G.edges.length + 1) := by
      intro i; simp [cutOf, L]
    have hK : ∀ k ∈ S, (cutOf vcReq [] L).K k = some [zVal] := by
      intro k hk; simp [cutOf, L, hk, vcReq]
    have hcov : ∀ e ∈ G.edges, (cutOf vcReq [] L).K e.1 = some [zVal] ∨ (cutOf vcReq [] L).K e.2 = some [zVal] :=
      fun e he => (hS e he).imp (hK _) (hK _)
    have hsing := vc_singL (cutOf vcReq [] L) 1 G.edges hcov (fun pid _ h2 => by rw [ho]; simp; omega)
    have h0 : (cutOf vcReq [] L).o 0 = true := by rw [ho]; simp
    have hfold := foldSets_single .DO hsing
    rw [show foldSt .DO ((G.edges.map fun _ => St.v .NA) ++ [St.v .P]) = .v .P from
      foldSt_NA_P G.edges (unit .DO) rfl] at hfold
    unfold Index.accepts
    rw [vcIndex_V G _ rfl]
    simp only [h0, ↓reduceIte]
    intro x
    rw [mem_rootContrib, vc_sets G _ rfl]
    constructor
    · rintro ⟨s, hs, rfl⟩; rw [hfold.mem_single hs]; exact List.mem_singleton.2 rfl
    · intro hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨.v .P, hfold.single_mem, rfl⟩

/-- The value of the request of the reduction is Permit: every Deny rule is NotApplicable. -/
theorem vcIndex_value (G : Graph) : (vcIndex G).value vcReq = .P := by
  have hv : (vcIndex G).Valid := Index.canon_valid (m := .ii) (by decide) _
    (Index.build_canon .ii _ (skel_slotsOf .DO _ (fun p hp => by
      obtain ⟨pid, e, cond, obs, rfl⟩ := vcPages_TT 1 G.edges p hp; exact ⟨trivial, rfl⟩)) rfl)
  have hacc := (theorem3b G G.edges.length).2 ⟨G.edges.map Prod.fst, fun e he => Or.inl (List.mem_map.2 ⟨e, he, rfl⟩),
    by simp⟩
  obtain ⟨L, hL, _⟩ := hacc
  exact certificate_sound _ hv _ rfl vcReq (cutOf_agrees vcReq [] L) .P hL

/-! ### Approximation: cubic graphs (Alimonti–Kann) -/

/-- The degree of a vertex. -/
def Graph.deg (G : Graph) (v : Nat) : Nat := G.edges.countP fun e => e.1 == v || e.2 == v

theorem sum_map_add {α : Type} (f g : α → Nat) : ∀ S : List α,
    (S.map fun v => f v + g v).sum = (S.map f).sum + (S.map g).sum
  | [] => rfl
  | v :: S => by simp only [List.map_cons, List.sum_cons, sum_map_add f g S]; omega

theorem le_sum_map {α : Type} (f : α → Nat) : ∀ {S : List α} {v : α}, v ∈ S → f v ≤ (S.map f).sum
  | [], _, h => by cases h
  | w :: S, v, h => by
      simp only [List.map_cons, List.sum_cons]
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := le_sum_map f h; omega

theorem cover_edges_le : ∀ (es : List (Nat × Nat)) (S : List Nat), (∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) →
    es.length ≤ (S.map fun v => es.countP fun e => e.1 == v || e.2 == v).sum
  | [], _, _ => Nat.zero_le _
  | e :: es, S, h => by
      have ih := cover_edges_le es S (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      simp only [List.countP_cons, List.length_cons]
      rw [sum_map_add (fun v => es.countP fun e => e.1 == v || e.2 == v)
        (fun v => if (e.1 == v || e.2 == v) = true then 1 else 0)]
      have hone : 1 ≤ (S.map fun v => if (e.1 == v || e.2 == v) = true then 1 else 0).sum := by
        rcases h e (by simp) with h1 | h1
        · have h' : (if (e.1 == e.1 || e.2 == e.1) = true then 1 else 0) ≤
              (S.map fun v => if (e.1 == v || e.2 == v) = true then 1 else 0).sum :=
            le_sum_map (fun v => if (e.1 == v || e.2 == v) = true then 1 else 0) h1
          have : (if (e.1 == e.1 || e.2 == e.1) = true then 1 else 0) = 1 := by simp
          omega
        · have h' : (if (e.1 == e.2 || e.2 == e.2) = true then 1 else 0) ≤
              (S.map fun v => if (e.1 == v || e.2 == v) = true then 1 else 0).sum :=
            le_sum_map (fun v => if (e.1 == v || e.2 == v) = true then 1 else 0) h1
          have : (if (e.1 == e.2 || e.2 == e.2) = true then 1 else 0) = 1 := by simp
          omega
      omega

theorem sum_le_mul {α : Type} (f : α → Nat) (k : Nat) (h : ∀ v, f v ≤ k) : ∀ S : List α, (S.map f).sum ≤ k * S.length
  | [] => by simp
  | v :: S => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      have := sum_le_mul f k h S; have := h v; omega

/-- **On a graph of maximum degree 3, every vertex cover has at least |E| / 3 vertices.** -/
theorem cubic_cover_bound (G : Graph) (h3 : ∀ v, G.deg v ≤ 3) (S : List Nat) (hS : IsCover G S) :
    G.edges.length ≤ 3 * S.length :=
  Nat.le_trans (cover_edges_le G.edges S hS) (sum_le_mul _ 3 h3 S)

/-- **Approximation transfer (the arithmetic of the APX-hardness argument).**  With ε = E/D: a
certificate within a factor 1 + ε of the optimum N + τ, where N ≤ 2m + 1 index pages and
m ≤ 3τ (cubic graphs), reads q ≤ (1 + 7ε)·τ + ε keys.  A PTAS for MIN-CERT would therefore
give one for VERTEX COVER on cubic graphs, which is APX-hard (Alimonti and Kann 2000: cited). -/
theorem apx_transfer {m N τ q D E : Nat} (hτ : m ≤ 3 * τ) (hN : N ≤ 2 * m + 1)
    (happrox : (N + q) * D ≤ (D + E) * (N + τ)) : q * D ≤ (D + 7 * E) * τ + E := by
  have h1 : E * N ≤ E * (2 * m + 1) := Nat.mul_le_mul_left _ hN
  have h2 : E * m ≤ E * (3 * τ) := Nat.mul_le_mul_left _ hτ
  simp only [Nat.add_mul, Nat.mul_add] at happrox h1 h2 ⊢
  have e1 : E * (2 * m) = 2 * (E * m) := by rw [Nat.mul_left_comm]
  have e2 : E * (3 * τ) = 3 * (E * τ) := by rw [Nat.mul_left_comm]
  have e3 : 7 * E * τ = 7 * (E * τ) := by rw [Nat.mul_assoc]
  have e4 : N * D = D * N := Nat.mul_comm _ _
  rw [e1] at h1; rw [e2] at h2; rw [e3]; rw [e4] at happrox
  omega

/-- The flat layout has N_idx = m + 1 ≤ 2m + 1 index pages. -/
theorem vc_flat_pages (G : Graph) : G.edges.length + 1 ≤ 2 * G.edges.length + 1 := by omega

/-! ## Theorem 3(b*): SEMANTIC-MIN-CERT -/

/-- A literal of an ∃∀ formula: x_i or y_j, with a sign. -/
inductive QLit
  | x (i : Nat) (pos : Bool)
  | y (j : Nat) (pos : Bool)
  deriving DecidableEq, Repr

/-- ∃ x₀ … x_{n−1} ∀ y₀ … y_{m−1} ⋁_terms ⋀_literals. -/
structure QBF2 where
  n : Nat
  m : Nat
  terms : List (List QLit)

def QLit.holds (x y : Nat → Bool) : QLit → Bool
  | .x i pos => x i == pos
  | .y j pos => y j == pos

def QBF2.psi (Φ : QBF2) (x y : Nat → Bool) : Bool := Φ.terms.any fun t => t.all (QLit.holds x y)

/-- The formula is true. -/
def QBF2.Holds (Φ : QBF2) : Prop := ∃ x : Nat → Bool, ∀ y : Nat → Bool, Φ.psi x y = true

/-- The x-literals name variables below n, the y-literals variables below m. -/
def QBF2.WF (Φ : QBF2) : Prop :=
  ∀ t ∈ Φ.terms, ∀ l ∈ t, match l with
    | .x i _ => i < Φ.n
    | .y j _ => j < Φ.m

/-- The keys p_i, n_i, q_j. -/
def QBF2.pK (_ : QBF2) (i : Nat) : Key := i
def QBF2.nK (Φ : QBF2) (i : Nat) : Key := Φ.n + i
def QBF2.qK (Φ : QBF2) (j : Nat) : Key := 2 * Φ.n + j

/-- x_i is "t ∈ bag(p_i)", ¬x_i is "t ∈ bag(n_i)", y_j is "t ∈ bag(q_j)", ¬y_j its negation. -/
def QBF2.litFm (Φ : QBF2) : QLit → Fm
  | .x i true => .atom (inAtom (Φ.pK i) tVal)
  | .x i false => .atom (inAtom (Φ.nK i) tVal)
  | .y j true => .atom (inAtom (Φ.qK j) tVal)
  | .y j false => .not (.atom (inAtom (Φ.qK j) tVal))

/-- The guard ¬(c ∈ bag(p_i) ∧ c ∈ bag(n_i)). -/
def QBF2.guard (Φ : QBF2) (i : Nat) : Fm :=
  .not (Fm.andN [.atom (inAtom (Φ.pK i) cVal), .atom (inAtom (Φ.nK i) cVal)])

/-- The parts of the condition: the n guards, then the disjunction Ψ of the terms. -/
def QBF2.items (Φ : QBF2) : List (Option Nat) := (List.range Φ.n).map some ++ [none]

def QBF2.itemFm (Φ : QBF2) : Option Nat → Fm
  | some i => Φ.guard i
  | none => Fm.orN (Φ.terms.map fun t => Fm.andN (t.map Φ.litFm))

/-- The condition G ∧ Ψ. -/
def QBF2.cond (Φ : QBF2) : Fm := Fm.andN (Φ.items.map Φ.itemFm)

/-- **The reduction of Theorem 3(b*)**: FA[ rule Permit with condition G ∧ Ψ ; rule Deny ]. -/
def qRoot (Φ : QBF2) : Page :=
  .policy 0 .FA true true .tt [] (slotsOf [.rule 1 .P .tt (some Φ.cond) [], .rule 2 .D .tt none []])

def qIndex (Φ : QBF2) : Index := Index.build .ii (qRoot Φ)

/-- "v ∈ bag(k)" on a world. -/
def has (ρ : Req) (k : Key) (v : Val) : Bool := (ρ k).any (Val.eqv v)

def QBF2.litTrue (Φ : QBF2) (ρ : Req) : QLit → Bool
  | .x i true => has ρ (Φ.pK i) tVal
  | .x i false => has ρ (Φ.nK i) tVal
  | .y j true => has ρ (Φ.qK j) tVal
  | .y j false => !has ρ (Φ.qK j) tVal

def QBF2.itemTrue (Φ : QBF2) (ρ : Req) : Option Nat → Bool
  | some i => !(has ρ (Φ.pK i) cVal && has ρ (Φ.nK i) cVal)
  | none => Φ.terms.any fun t => t.all (Φ.litTrue ρ)

def QBF2.condTrue (Φ : QBF2) (ρ : Req) : Bool := Φ.items.all (Φ.itemTrue ρ)

theorem QBF2.litFm_eval (Φ : QBF2) (ρ : Req) (l : QLit) : (Φ.litFm l).eval ρ = b3 (Φ.litTrue ρ l) := by
  cases l with
  | x i pos => cases pos <;> simp only [QBF2.litFm, QBF2.litTrue, Fm.eval, inAtom_eval, has]
  | y j pos =>
    cases pos
    · simp only [QBF2.litFm, QBF2.litTrue, Fm.eval, inAtom_eval, has, not3_b3]
    · simp only [QBF2.litFm, QBF2.litTrue, Fm.eval, inAtom_eval, has]

theorem QBF2.itemFm_eval (Φ : QBF2) (ρ : Req) (it : Option Nat) :
    (Φ.itemFm it).eval ρ = b3 (Φ.itemTrue ρ it) := by
  cases it with
  | some i =>
    simp only [QBF2.itemFm, QBF2.guard, QBF2.itemTrue, Fm.eval, Fm.andN, List.foldl, inAtom_eval, has]
    rw [show T3.T = b3 true from rfl, and3_b3, and3_b3, not3_b3]
    simp
  | none =>
    simp only [QBF2.itemFm, QBF2.itemTrue]
    exact orN_map_eval ρ _ _ Φ.terms (fun t _ => andN_map_eval ρ _ _ t (fun l _ => Φ.litFm_eval ρ l))

theorem QBF2.cond_eval (Φ : QBF2) (ρ : Req) : Φ.cond.eval ρ = b3 (Φ.condTrue ρ) :=
  andN_map_eval ρ Φ.itemFm (Φ.itemTrue ρ) Φ.items (fun it _ => Φ.itemFm_eval ρ it)

theorem qRoot_skel (Φ : QBF2) : (qRoot Φ).Skel := ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem qIndex_valid (Φ : QBF2) : (qIndex Φ).Valid :=
  Index.canon_valid (m := .ii) (by decide) _ (Index.build_canon .ii _ (qRoot_skel Φ) rfl)

/-- The decision of a world: Permit iff the guards and Ψ hold. -/
theorem qIndex_value (Φ : QBF2) (ρ : Req) : (qIndex Φ).value ρ = pd (Φ.condTrue ρ) := by
  rw [qIndex, Index.build_value]
  unfold qRoot
  rw [value_policy ρ 0 .FA (by decide) true true _ (by simp [Page.isSplit])]
  simp only [List.map, Page.tv, ruleVal, Fm.eval, Φ.cond_eval, f5On_nil, combV_FA, List.foldl]
  cases Φ.condTrue ρ <;> rfl

theorem QBF2.condTrue_none (Φ : QBF2) (ρ : Req) (h : Φ.condTrue ρ = true) : Φ.itemTrue ρ none = true :=
  List.all_eq_true.1 h none (by simp [QBF2.items])

theorem QBF2.condTrue_guard (Φ : QBF2) (ρ : Req) (i : Nat) (hi : i < Φ.n)
    (h : has ρ (Φ.pK i) cVal = true ∧ has ρ (Φ.nK i) cVal = true) : Φ.condTrue ρ = false := by
  cases hc : Φ.condTrue ρ with
  | false => rfl
  | true =>
    have := List.all_eq_true.1 hc (some i) (by simp [QBF2.items, hi])
    simp [QBF2.itemTrue, h.1, h.2] at this

/-- The worlds of an assignment of the x's and the y's: p_i = {t} iff x_i, n_i = {t} iff ¬x_i,
q_j = {t} iff y_j; no bag holds c. -/
def QBF2.world (Φ : QBF2) (x y : Nat → Bool) : Req := fun k =>
  if k < Φ.n then (if x k then [tVal] else [])
  else if k < 2 * Φ.n then (if x (k - Φ.n) then [] else [tVal])
  else if y (k - 2 * Φ.n) then [tVal] else []

theorem eqv_t_t : Val.eqv tVal tVal = true := Val.eqv_refl _
theorem eqv_c_t : Val.eqv cVal tVal = false := by simp [Val.eqv, cVal, tVal, Val.num?]


theorem has_tbag (b : Bool) (k : Key) (ρ : Req) (h : ρ k = if b then [tVal] else []) : has ρ k tVal = b := by
  unfold has; rw [h]; cases b <;> simp [eqv_t_t]

theorem has_t_c (ρ : Req) (k : Key) (h : ρ k = [tVal]) : has ρ k cVal = false := by
  unfold has; rw [h]; simp [eqv_c_t]

theorem any_congr' {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.any_cons]
      rw [h x (by simp), any_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem all_congr' {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.all_cons]
      rw [h x (by simp), all_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- On a world whose literal atoms agree with an assignment, Ψ is ψ of the assignment. -/
theorem QBF2.psi_of_lits (Φ : QBF2) (ρ : Req) (x y : Nat → Bool)
    (h : ∀ t ∈ Φ.terms, ∀ l ∈ t, Φ.litTrue ρ l = QLit.holds x y l) :
    Φ.itemTrue ρ none = Φ.psi x y := by
  unfold QBF2.itemTrue QBF2.psi
  exact any_congr' (fun t ht => all_congr' (fun l hl => h t ht l hl))

theorem QBF2.condTrue_of (Φ : QBF2) (ρ : Req) (hg : ∀ i < Φ.n, Φ.itemTrue ρ (some i) = true)
    (hp : Φ.itemTrue ρ none = true) : Φ.condTrue ρ = true := by
  unfold QBF2.condTrue QBF2.items
  rw [List.all_eq_true]
  intro it hit
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hit
  rcases hit with ⟨i, hi, rfl⟩ | rfl
  · exact hg i hi
  · exact hp

theorem QBF2.world_low (Φ : QBF2) (x y : Nat → Bool) {k : Nat} (hk : k < Φ.n) :
    Φ.world x y k = if x k then [tVal] else [] := by
  unfold QBF2.world; rw [ite_pos' hk]

theorem QBF2.world_mid (Φ : QBF2) (x y : Nat → Bool) {k : Nat} (h1 : Φ.n ≤ k) (h2 : k < 2 * Φ.n) :
    Φ.world x y k = if x (k - Φ.n) then [] else [tVal] := by
  unfold QBF2.world; rw [ite_neg' (show ¬ (k < Φ.n) by omega), ite_pos' h2]

theorem QBF2.world_high (Φ : QBF2) (x y : Nat → Bool) {k : Nat} (h : 2 * Φ.n ≤ k) :
    Φ.world x y k = if y (k - 2 * Φ.n) then [tVal] else [] := by
  unfold QBF2.world; rw [ite_neg' (show ¬ (k < Φ.n) by omega), ite_neg' (show ¬ (k < 2 * Φ.n) by omega)]

theorem QBF2.lits_of_bags (Φ : QBF2) (hWF : Φ.WF) (ρ : Req) (x y : Nat → Bool)
    (hp : ∀ i < Φ.n, ρ (Φ.pK i) = if x i then [tVal] else [])
    (hn : ∀ i < Φ.n, ρ (Φ.nK i) = if !x i then [tVal] else [])
    (hq : ∀ j < Φ.m, ρ (Φ.qK j) = if y j then [tVal] else []) :
    ∀ t ∈ Φ.terms, ∀ l ∈ t, Φ.litTrue ρ l = QLit.holds x y l := by
  intro t ht l hl
  have hw := hWF t ht l hl
  cases l with
  | x i pos =>
    simp only at hw
    cases pos
    · simp only [QBF2.litTrue, QLit.holds]; rw [has_tbag _ _ _ (hn i hw)]; cases x i <;> rfl
    · simp only [QBF2.litTrue, QLit.holds]; rw [has_tbag _ _ _ (hp i hw)]; cases x i <;> rfl
  | y j pos =>
    simp only at hw
    cases pos
    · simp only [QBF2.litTrue, QLit.holds]; rw [has_tbag _ _ _ (hq j hw)]; cases y j <;> rfl
    · simp only [QBF2.litTrue, QLit.holds]; rw [has_tbag _ _ _ (hq j hw)]; cases y j <;> rfl

theorem QBF2.world_bags (Φ : QBF2) (x y : Nat → Bool) :
    (∀ i < Φ.n, Φ.world x y (Φ.pK i) = if x i then [tVal] else []) ∧
    (∀ i < Φ.n, Φ.world x y (Φ.nK i) = if !x i then [tVal] else []) ∧
    (∀ j, Φ.world x y (Φ.qK j) = if y j then [tVal] else []) := by
  refine ⟨fun i hi => Φ.world_low x y (k := i) hi, fun i hi => ?_, fun j => ?_⟩
  · have e := Φ.world_mid x y (k := Φ.n + i) (show Φ.n ≤ Φ.n + i by omega) (show Φ.n + i < 2 * Φ.n by omega)
    rw [Nat.add_sub_cancel_left] at e
    show Φ.world x y (Φ.n + i) = _
    rw [e]; cases x i <;> rfl
  · have e := Φ.world_high x y (k := 2 * Φ.n + j) (show 2 * Φ.n ≤ 2 * Φ.n + j by omega)
    rw [Nat.add_sub_cancel_left] at e
    exact e

theorem QBF2.world_lits (Φ : QBF2) (hWF : Φ.WF) (x y : Nat → Bool) :
    ∀ t ∈ Φ.terms, ∀ l ∈ t, Φ.litTrue (Φ.world x y) l = QLit.holds x y l :=
  let ⟨hp, hn, hq⟩ := Φ.world_bags x y
  Φ.lits_of_bags hWF _ x y hp hn (fun j _ => hq j)

/-! ### Slot sets of the gadget -/

theorem mem_f5Set_nil (K : Known) (vs : List V6) (x : V6) : x ∈ f5Set K [] vs ↔ x ∈ vs := by
  rw [mem_f5Set]
  constructor
  · rintro ⟨v, hv, hx⟩
    cases v <;> simp [f5Choices, f5KnownFail, f5Unread] at hx <;> subst hx <;> exact hv
  · intro hx
    exact ⟨x, hx, by cases x <;> simp [f5Choices, f5KnownFail, f5Unread]⟩

theorem mem_ruleCond (c : Cfg) (a : Alg) (ha : a = .DO ∨ a = .FA) (pid : Nat) (e : Eff) (f : Fm) (x : St) :
    x ∈ Page.contrib c (some a) (.rule pid e .tt (some f) []) ↔
      ∃ cv ∈ f.aset c.K, x = .v (ruleValue .T (some cv) e) := by
  have hg : ∀ v, gV a v = v := fun v => gV_id a v (by rcases ha with rfl | rfl <;> simp)
  simp only [Page.contrib, ruleVT, Fm.aset]
  rw [mem_contribOf]
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    simp only [List.mem_singleton] at ht
    subst ht
    rw [mem_f5Set_nil, mem_img] at hv
    obtain ⟨cv, hcv, rfl⟩ := hv
    refine ⟨cv, hcv, ?_⟩
    simp only [gammaP, valGiven, gamma]
    rcases ha with rfl | rfl <;> rw [hg]
  · rintro ⟨cv, hcv, rfl⟩
    refine ⟨.T, by simp, ruleValue .T (some cv) e, (mem_f5Set_nil _ _ _).2 (mem_img.2 ⟨cv, hcv, rfl⟩), ?_⟩
    simp only [gammaP, valGiven, gamma]
    rcases ha with rfl | rfl <;> rw [hg]

theorem mem_ruleNoCond (c : Cfg) (a : Alg) (ha : a = .DO ∨ a = .FA) (pid : Nat) (e : Eff) (x : St) :
    x ∈ Page.contrib c (some a) (.rule pid e .tt none []) ↔ x = .v e.toV := by
  have hg : ∀ v, gV a v = v := fun v => gV_id a v (by rcases ha with rfl | rfl <;> simp)
  simp only [Page.contrib, ruleVT, Fm.aset]
  rw [mem_contribOf]
  constructor
  · rintro ⟨t, ht, v, hv, rfl⟩
    simp only [List.mem_singleton] at ht
    subst ht
    rw [mem_f5Set_nil, List.mem_singleton] at hv
    subst hv
    simp only [gammaP, valGiven, gamma]
    rcases ha with rfl | rfl <;> rw [hg]
  · rintro rfl
    refine ⟨.T, by simp, e.toV, (mem_f5Set_nil _ _ _).2 (by simp), ?_⟩
    simp only [gammaP, valGiven, gamma]
    rcases ha with rfl | rfl <;> rw [hg]

/-- The pages of the gadget. -/
def qPages (Φ : QBF2) : List Page := [.rule 1 .P .tt (some Φ.cond) [], .rule 2 .D .tt none []]

theorem qPages_TT (Φ : QBF2) : TTRules (qPages Φ) := by
  intro p hp
  simp only [qPages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩

def qRootPage (Φ : QBF2) : Page := .policy 0 .FA true true .tt [] (Slots.canonize .ii .FA (slotsOf (qPages Φ)))

theorem qIndex_V (Φ : QBF2) (c : Cfg) (hn : c.naive = false) :
    (qIndex Φ).V c = if c.o 0 then Page.contrib c none (qRootPage Φ) else Page.contrib staticCfg none (qRootPage Φ) :=
  build_V_TTRules c hn 0 .FA true true _ [_] (qPages_TT Φ)

theorem q_sets (Φ : QBF2) (c : Cfg) (hn : c.naive = false) :
    Slots.sets c .FA (Slots.canonize .ii .FA (slotsOf (qPages Φ))) =
      [if c.o 1 then Page.contrib c (some .FA) (.rule 1 .P .tt (some Φ.cond) [])
        else Page.contrib staticCfg (some .FA) (.rule 1 .P .tt (some Φ.cond) []),
       if c.o 2 then Page.contrib c (some .FA) (.rule 2 .D .tt none [])
        else Page.contrib staticCfg (some .FA) (.rule 2 .D .tt none [])] :=
  sets_TTRules c hn .FA _ (qPages_TT Φ)

theorem mem_foldSets_FA2 (S1 S2 : List St) (x : St) :
    x ∈ foldSets .FA [S1, S2] ↔ ∃ a ∈ S1, ∃ b ∈ S2, x = op .FA (op .FA (unit .FA) a) b := by
  simp only [foldSets, List.foldl, mem_prod2, List.mem_singleton]
  constructor
  · rintro ⟨y, ⟨u, rfl, a, ha, rfl⟩, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨_, ⟨_, rfl, a, ha, rfl⟩, b, hb, rfl⟩

/-- On a world of a cut that opens the policy page and the Permit rule, the abstract value
is the decision of the world. -/
theorem qV_world (Φ : QBF2) (c : Cfg) (hn : c.naive = false) (ρ : Req) (h0 : c.o 0 = true) (h1 : c.o 1 = true) :
    ∀ x ∈ (qIndex Φ).V (c.withReq ρ), x = .v (pd (Φ.condTrue ρ)) := by
  intro x hx
  have h0' : (c.withReq ρ).o 0 = true := h0
  have h1' : (c.withReq ρ).o 1 = true := h1
  rw [qIndex_V Φ (c.withReq ρ) hn, h0'] at hx
  simp only [↓reduceIte] at hx
  rw [qRootPage, mem_rootContrib, q_sets Φ (c.withReq ρ) hn, h1'] at hx
  simp only [↓reduceIte] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rw [mem_foldSets_FA2] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := hs
  rw [mem_ruleCond _ .FA (Or.inr rfl)] at ha
  obtain ⟨cv, hcv, rfl⟩ := ha
  have hb' : b = .v .D := by
    split at hb
    · exact (mem_ruleNoCond _ .FA (Or.inr rfl) 2 .D b).1 hb
    · exact (mem_ruleNoCond _ .FA (Or.inr rfl) 2 .D b).1 hb
  subst hb'
  have hcv' : cv = b3 (Φ.condTrue ρ) := by
    have := (Fm.aset_full Φ.cond ρ).mem_single hcv
    rw [Φ.cond_eval] at this; exact this
  subst hcv'
  cases Φ.condTrue ρ <;> rfl

/-- If some world denies, a sealed policy page or a sealed Permit rule puts Deny in V(C[ρ]). -/
theorem q_D_of_sealed (Φ : QBF2) (c : Cfg) (hn : c.naive = false) (ρ ρ' : Req) (hρ' : Φ.condTrue ρ' = false)
    (h : c.o 0 = false ∨ c.o 1 = false) : St.v .D ∈ (qIndex Φ).V (c.withReq ρ) := by
  have hNA : St.v .NA ∈ Page.contrib staticCfg (some .FA) (.rule 1 .P .tt (some Φ.cond) []) := by
    rw [mem_ruleCond _ .FA (Or.inr rfl)]
    refine ⟨.F, ?_, rfl⟩
    have := Fm.eval_mem_aset Φ.cond (Known.none_le (full ρ'))
    rw [Φ.cond_eval, hρ'] at this
    exact this
  have hDs : ∀ c' : Cfg, St.v .D ∈ Page.contrib c' (some .FA) (.rule 2 .D .tt none []) :=
    fun c' => (mem_ruleNoCond c' .FA (Or.inr rfl) 2 .D _).2 rfl
  have hfold : ∀ (S1 S2 : List St), St.v .NA ∈ S1 → St.v .D ∈ S2 → St.v .D ∈ foldSets .FA [S1, S2] :=
    fun S1 S2 h1 h2 => (mem_foldSets_FA2 S1 S2 _).2 ⟨_, h1, _, h2, rfl⟩
  rw [qIndex_V Φ (c.withReq ρ) hn]
  rcases h with h | h
  · have h' : (c.withReq ρ).o 0 = false := h
    simp only [h', Bool.false_eq_true, ↓reduceIte]
    rw [qRootPage, mem_rootContrib, q_sets Φ staticCfg rfl]
    exact ⟨.v .D, hfold _ _ (by simpa [staticCfg] using hNA) (by simpa [staticCfg] using hDs staticCfg), rfl⟩
  · have h' : (c.withReq ρ).o 1 = false := h
    by_cases h0 : (c.withReq ρ).o 0 = true
    · simp only [h0, ↓reduceIte]
      rw [qRootPage, mem_rootContrib, q_sets Φ (c.withReq ρ) hn, h']
      refine ⟨.v .D, hfold _ _ (by simpa using hNA) ?_, rfl⟩
      split
      · exact hDs _
      · exact hDs _
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rw [qRootPage, mem_rootContrib, q_sets Φ staticCfg rfl]
      exact ⟨.v .D, hfold _ _ (by simpa [staticCfg] using hNA) (by simpa [staticCfg] using hDs staticCfg), rfl⟩

theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
    (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, hnd, hinj => by
      rw [List.map_cons, List.nodup_cons]
      have hnd' := List.nodup_cons.1 hnd
      refine ⟨?_, nodup_map_inj hnd'.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      intro hfa
      rw [List.mem_map] at hfa
      obtain ⟨b, hb, hfb⟩ := hfa
      have := hinj b (List.mem_cons_of_mem _ hb) a (by simp) hfb
      subst this; exact hnd'.1 hb

theorem cutOf_K_mem (r : Req) (L : List CutElem) {k : Key} (h : CutElem.key k ∈ L) :
    (cutOf r [] L).K k = some (r k) := by
  show (if k ∈ ([] : List Key) ∨ CutElem.key k ∈ L then some (r k) else none) = _
  rw [ite_pos' (Or.inr h)]

theorem cutOf_K_some (r : Req) (L : List CutElem) {k : Key} {b : Bag} (h : (cutOf r [] L).K k = some b) :
    CutElem.key k ∈ L := by
  simp only [cutOf] at h
  split at h
  · rename_i hc; simpa using hc
  · cases h

theorem cutOf_o (r : Req) (L : List CutElem) (i : Nat) : (cutOf r [] L).o i = decide (CutElem.page i ∈ L) := rfl

/-- **Theorem 3(b*), SEMANTIC-MIN-CERT is Σ₂ᴾ-hard (the reduction).**  For a well-formed
∃∀-formula Φ and a request with p_i = n_i = {t} (the request of the reduction, whatever its
y-bags): some certificate of at most n + 2 elements has E(C) = {Permit} if and only if
∃x ∀y ψ(x, y).  (Membership in Σ₂ᴾ is `E_iff_small`; the Σ₂ᴾ-completeness of ∃∀-3DNF is cited.) -/
theorem theorem3bStar (Φ : QBF2) (hWF : Φ.WF) (r : Req)
    (hr : ∀ i < Φ.n, r (Φ.pK i) = [tVal] ∧ r (Φ.nK i) = [tVal]) :
    (∃ L : List CutElem, (∀ x, (qIndex Φ).E (cutOf r [] L) x → x = .v .P) ∧ L.length ≤ Φ.n + 2) ↔ Φ.Holds := by
  have hv := qIndex_valid Φ
  constructor
  · rintro ⟨L, hE, hlen⟩
    have hall : ∀ ρ, Agrees (cutOf r [] L).K ρ → Φ.condTrue ρ = true := by
      intro ρ hag
      have := hE _ (value_mem_E _ hv _ rfl ρ hag)
      rw [qIndex_value] at this
      cases h : Φ.condTrue ρ
      · rw [h] at this; cases this
      · rfl
    have hagr : ∀ ρ : Req, (∀ k, CutElem.key k ∈ L → ρ k = r k) → Agrees (cutOf r [] L).K ρ := by
      intro ρ hρ k b hk
      have hkL := cutOf_K_some r L hk
      rw [cutOf_K_mem r L hkL] at hk
      cases hk
      simp [full, hρ k hkL]
    by_cases hD : ∃ ρ', Φ.condTrue ρ' = false
    · obtain ⟨ρ', hρ'⟩ := hD
      have hEr : ∀ x, x ∈ (qIndex Φ).V ((cutOf r [] L).withReq r) → x = .v .P :=
        fun x hx => hE x ⟨r, cutOf_agrees r [] L, hx⟩
      have h0 : CutElem.page 0 ∈ L := by
        by_cases h : CutElem.page 0 ∈ L
        · exact h
        · exfalso
          have := hEr _ (q_D_of_sealed Φ _ rfl r ρ' hρ' (Or.inl (by rw [cutOf_o]; simp [h])))
          cases this
      have h1 : CutElem.page 1 ∈ L := by
        by_cases h : CutElem.page 1 ∈ L
        · exact h
        · exfalso
          have := hEr _ (q_D_of_sealed Φ _ rfl r ρ' hρ' (Or.inr (by rw [cutOf_o]; simp [h])))
          cases this
      have hkl : (L.filterMap CutElem.keyOf).length ≤ Φ.n := by
        have hsplit := cut_length_split L
        have hp := pages_length_ge L 2 (fun i hi => by
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact h0
          · exact h1)
        omega
      -- every pair has a read key
      have hpair : ∀ i < Φ.n, CutElem.key (Φ.pK i) ∈ L ∨ CutElem.key (Φ.nK i) ∈ L := by
        intro i hi
        by_cases hp : CutElem.key (Φ.pK i) ∈ L
        · exact Or.inl hp
        by_cases hq : CutElem.key (Φ.nK i) ∈ L
        · exact Or.inr hq
        exfalso
        let ρ : Req := fun k => if CutElem.key k ∈ L then r k else if k = Φ.pK i ∨ k = Φ.nK i then [cVal] else []
        have hag : Agrees (cutOf r [] L).K ρ := hagr ρ (fun k hk => by simp [ρ, hk])
        have hpc : has ρ (Φ.pK i) cVal = true := by simp [has, ρ, hp, Val.eqv_refl]
        have hnc : has ρ (Φ.nK i) cVal = true := by simp [has, ρ, hq, Val.eqv_refl]
        have := Φ.condTrue_guard ρ i hi ⟨hpc, hnc⟩
        rw [hall ρ hag] at this; cases this
      -- the read keys are exactly one key of every pair
      let f : Nat → Nat := fun i => if CutElem.key (Φ.pK i) ∈ L then Φ.pK i else Φ.nK i
      have hPnd : ((List.range Φ.n).map f).Nodup := by
        apply nodup_map_inj List.nodup_range
        intro a ha b hb hab
        rw [List.mem_range] at ha hb
        simp only [f, QBF2.pK, QBF2.nK] at hab
        by_cases ha' : CutElem.key a ∈ L <;> by_cases hb' : CutElem.key b ∈ L <;>
          simp only [ha', hb', ↓reduceIte] at hab <;> omega
      have hPsub : ∀ k ∈ (List.range Φ.n).map f, k ∈ L.filterMap CutElem.keyOf := by
        intro k hk
        rw [List.mem_map] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        rw [mem_keys]
        simp only [f]
        split
        · assumption
        · rename_i hp
          exact (hpair i (List.mem_range.1 hi)).resolve_left hp
      have honly : ∀ k : Nat, CutElem.key k ∈ L → k ∈ (List.range Φ.n).map f := by
        intro k hk
        by_cases hkP : k ∈ (List.range Φ.n).map f
        · exact hkP
        · exfalso
          have := nodup_subset_length_le (A := k :: (List.range Φ.n).map f) (B := L.filterMap CutElem.keyOf)
            (List.nodup_cons.2 ⟨hkP, hPnd⟩) (by
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · exact mem_keys.2 hk
              · exact hPsub x hx)
          simp only [List.length_cons, List.length_map, List.length_range] at this
          omega
      have hnoq : ∀ j, CutElem.key (Φ.qK j) ∉ L := by
        intro j hj
        have := honly _ hj
        rw [List.mem_map] at this
        obtain ⟨i, hi, he⟩ := this
        rw [List.mem_range] at hi
        simp only [f, QBF2.pK, QBF2.nK, QBF2.qK] at he
        by_cases hi' : CutElem.key i ∈ L <;> simp only [hi', ↓reduceIte] at he <;> omega
      have hnotboth : ∀ i < Φ.n, CutElem.key (Φ.pK i) ∈ L → CutElem.key (Φ.nK i) ∉ L := by
        intro i hi hp hn
        have := honly _ hn
        rw [List.mem_map] at this
        obtain ⟨i', hi', he⟩ := this
        rw [List.mem_range] at hi'
        simp only [f, QBF2.pK, QBF2.nK] at he
        by_cases hp' : CutElem.key i' ∈ L
        · simp only [hp', ↓reduceIte] at he; omega
        · simp only [hp', ↓reduceIte] at he
          have : i' = i := by omega
          subst this
          exact hp' hp
      -- the witness
      let xs : Nat → Bool := fun i => decide (CutElem.key (Φ.pK i) ∈ L)
      refine ⟨xs, fun β => ?_⟩
      let ρ : Req := fun k => if CutElem.key k ∈ L then r k else Φ.world xs β k
      have hag : Agrees (cutOf r [] L).K ρ := hagr ρ (fun k hk => by simp [ρ, hk])
      obtain ⟨wp, wn, wq⟩ := Φ.world_bags xs β
      have hpb : ∀ i < Φ.n, ρ (Φ.pK i) = if xs i then [tVal] else [] := by
        intro i hi
        by_cases hp : CutElem.key (Φ.pK i) ∈ L
        · simp [ρ, hp, xs, (hr i hi).1]
        · simp only [ρ, hp, ↓reduceIte]; rw [wp i hi]
      have hnb : ∀ i < Φ.n, ρ (Φ.nK i) = if !xs i then [tVal] else [] := by
        intro i hi
        by_cases hn : CutElem.key (Φ.nK i) ∈ L
        · have hp : CutElem.key (Φ.pK i) ∉ L := fun hp => hnotboth i hi hp hn
          simp [ρ, hn, xs, hp, (hr i hi).2]
        · simp only [ρ, hn, ↓reduceIte]; rw [wn i hi]
      have hqb : ∀ j < Φ.m, ρ (Φ.qK j) = if β j then [tVal] else [] := by
        intro j _
        simp only [ρ, hnoq j, ↓reduceIte]; rw [wq j]
      have hct := hall ρ hag
      have := Φ.condTrue_none ρ hct
      rw [Φ.psi_of_lits ρ xs β (Φ.lits_of_bags hWF ρ xs β hpb hnb hqb)] at this
      exact this
    · -- no world denies
      refine ⟨fun _ => true, fun β => ?_⟩
      have hct : Φ.condTrue (Φ.world (fun _ => true) β) = true := by
        cases h : Φ.condTrue (Φ.world (fun _ => true) β)
        · exact absurd ⟨_, h⟩ hD
        · rfl
      have := Φ.condTrue_none _ hct
      rw [Φ.psi_of_lits _ _ β (Φ.world_lits hWF _ β)] at this
      exact this
  · rintro ⟨xs, hx⟩
    let L : List CutElem :=
      [.page 0, .page 1] ++ (List.range Φ.n).map (fun i => .key (if xs i then Φ.pK i else Φ.nK i))
    refine ⟨L, ?_, by simp [L]⟩
    rintro z ⟨ρ, hag, hz⟩
    have hz' := qV_world Φ (cutOf r [] L) rfl ρ (by rw [cutOf_o]; simp [L]) (by rw [cutOf_o]; simp [L]) z hz
    rw [hz']
    have hread : ∀ i < Φ.n, ρ (if xs i then Φ.pK i else Φ.nK i) = [tVal] := by
      intro i hi
      have hmem : CutElem.key (if xs i then Φ.pK i else Φ.nK i) ∈ L :=
        List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
      rw [hag.eq (cutOf_K_mem r L hmem)]
      cases xs i
      · exact (hr i hi).2
      · exact (hr i hi).1
    have hct : Φ.condTrue ρ = true := by
      apply Φ.condTrue_of
      · intro i hi
        have h := hread i hi
        simp only [QBF2.itemTrue]
        cases hxi : xs i
        · rw [hxi] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [has_t_c ρ _ h]; simp
        · rw [hxi] at h; simp only [↓reduceIte] at h
          rw [has_t_c ρ _ h]; simp
      · let β : Nat → Bool := fun j => has ρ (Φ.qK j) tVal
        have hψ := hx β
        unfold QBF2.psi at hψ
        unfold QBF2.itemTrue
        obtain ⟨t, ht, hall⟩ := List.any_eq_true.1 hψ
        refine List.any_eq_true.2 ⟨t, ht, List.all_eq_true.2 fun l hl => ?_⟩
        have hh := List.all_eq_true.1 hall l hl
        have hw := hWF t ht l hl
        cases l with
        | x i pos =>
          simp only at hw
          simp only [QLit.holds, beq_iff_eq] at hh
          have h := hread i hw
          cases pos
          · rw [hh] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp [QBF2.litTrue, has, h, eqv_t_t]
          · rw [hh] at h; simp only [↓reduceIte] at h
            simp [QBF2.litTrue, has, h, eqv_t_t]
        | y j pos =>
          simp only [QLit.holds, beq_iff_eq] at hh
          cases pos
          · simp only [QBF2.litTrue]; simp only [β] at hh; rw [hh]; rfl
          · simp only [QBF2.litTrue]; simp only [β] at hh; exact hh
    rw [hct]; rfl

/-- The request of the reduction, from a term without a complementary pair of y-literals:
p_i = n_i = {t}, and q_j = {t} exactly when y_j is a literal of the term. -/
def QBF2.req (Φ : QBF2) (tm : List QLit) : Req := fun k =>
  if k < 2 * Φ.n then [tVal] else if QLit.y (k - 2 * Φ.n) true ∈ tm then [tVal] else []

theorem QBF2.req_pairs (Φ : QBF2) (tm : List QLit) : ∀ i < Φ.n, Φ.req tm (Φ.pK i) = [tVal] ∧ Φ.req tm (Φ.nK i) = [tVal] := by
  intro i hi
  constructor
  · show Φ.req tm i = [tVal]
    unfold QBF2.req; rw [ite_pos' (show i < 2 * Φ.n by omega)]
  · show Φ.req tm (Φ.n + i) = [tVal]
    unfold QBF2.req; rw [ite_pos' (show Φ.n + i < 2 * Φ.n by omega)]

/-- The decision of that request is Permit: the reduction yields an instance of
SEMANTIC-MIN-CERT for d = ⟦root⟧(r). -/
theorem QBF2.req_value (Φ : QBF2) (hWF : Φ.WF) (tm : List QLit) (htm : tm ∈ Φ.terms)
    (hcons : ∀ j, QLit.y j true ∈ tm → QLit.y j false ∉ tm) : (qIndex Φ).value (Φ.req tm) = .P := by
  rw [qIndex_value]
  have hct : Φ.condTrue (Φ.req tm) = true := by
    apply Φ.condTrue_of
    · intro i hi
      simp only [QBF2.itemTrue]
      rw [has_t_c _ _ (Φ.req_pairs tm i hi).1]; simp
    · unfold QBF2.itemTrue
      refine List.any_eq_true.2 ⟨tm, htm, List.all_eq_true.2 fun l hl => ?_⟩
      have hw := hWF tm htm l hl
      cases l with
      | x i pos =>
        simp only at hw
        cases pos
        · simp [QBF2.litTrue, has, (Φ.req_pairs tm i hw).2, eqv_t_t]
        · simp [QBF2.litTrue, has, (Φ.req_pairs tm i hw).1, eqv_t_t]
      | y j pos =>
        have hq : ∀ b : Bool, Φ.req tm (Φ.qK j) = if QLit.y j true ∈ tm then [tVal] else [] := by
          intro _
          show Φ.req tm (2 * Φ.n + j) = _
          unfold QBF2.req
          rw [ite_neg' (show ¬ (2 * Φ.n + j < 2 * Φ.n) by omega), Nat.add_sub_cancel_left]
        cases pos
        · have hnt : QLit.y j true ∉ tm := fun h => hcons j h hl
          simp only [QBF2.litTrue, has]
          rw [hq true, ite_neg' hnt]; rfl
        · simp only [QBF2.litTrue, has]
          rw [hq true, ite_pos' hl]; simp [eqv_t_t]
  rw [hct]; rfl

/-- A formula all of whose terms hold a complementary pair of y-literals is false: the
reduction maps it to a fixed negative instance. -/
theorem QBF2.not_holds_of_inconsistent (Φ : QBF2)
    (h : ∀ t ∈ Φ.terms, ∃ j, QLit.y j true ∈ t ∧ QLit.y j false ∈ t) : ¬ Φ.Holds := by
  rintro ⟨x, hx⟩
  have := hx (fun _ => false)
  unfold QBF2.psi at this
  obtain ⟨t, ht, hall⟩ := List.any_eq_true.1 this
  obtain ⟨j, hj, _⟩ := h t ht
  have := List.all_eq_true.1 hall _ hj
  simp [QLit.holds] at this

/-! ## Theorem 3(c): the tree programme for a fixed key set

For a fixed knowledge K the fewest opened index pages with V(O, K) = {d} are found bottom-up,
as `u1_search._dp` does: an option of a slot is a pair (set of contributions, opened pages
below and at the slot); the options of a page fold the options of its slots left to right;
an option is pruned when another one has a subset of its set at no larger cost, which is
safe because every later step is monotone in the set. -/

/-- An option: a set of states and the list of opened pages that attains it. -/
abbrev Opt := List St × List Nat

/-- (X′, P′) dominates (X, P): a smaller set at no larger cost. -/
def Opt.dom (a b : Opt) : Bool := a.1.all (fun x => decide (x ∈ b.1)) && decide (a.2.length ≤ b.2.length)

theorem Opt.dom_iff {a b : Opt} : a.dom b = true ↔ (a.1 ⊆ b.1 ∧ a.2.length ≤ b.2.length) := by
  unfold Opt.dom
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun x hx => h1 x hx, h2⟩, fun ⟨h1, h2⟩ => ⟨fun x hx => h1 hx, h2⟩⟩

theorem Opt.dom_refl (a : Opt) : a.dom a = true := Opt.dom_iff.2 ⟨fun _ h => h, Nat.le_refl _⟩

theorem Opt.dom_trans {a b c : Opt} (h1 : a.dom b = true) (h2 : b.dom c = true) : a.dom c = true := by
  rw [Opt.dom_iff] at *
  exact ⟨fun x hx => h2.1 (h1.1 hx), Nat.le_trans h1.2 h2.2⟩

/-- Keep an option unless an option already kept dominates it. -/
def pruneStep (kept : List Opt) (o : Opt) : List Opt := if kept.any (·.dom o) then kept else kept ++ [o]

def prune (L : List Opt) : List Opt := L.foldl pruneStep []

theorem prune_sound_aux : ∀ (L kept : List Opt), ∀ o ∈ L.foldl pruneStep kept, o ∈ kept ∨ o ∈ L
  | [], kept, o, h => Or.inl h
  | x :: L, kept, o, h => by
      simp only [List.foldl_cons] at h
      rcases prune_sound_aux L _ o h with h | h
      · unfold pruneStep at h
        split at h
        · exact Or.inl h
        · rw [List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact Or.inl h
          · exact Or.inr (by simp)
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem prune_sound {L : List Opt} {o : Opt} (h : o ∈ prune L) : o ∈ L := by
  rcases prune_sound_aux L [] o h with h | h
  · cases h
  · exact h

theorem prune_complete_aux : ∀ (L kept : List Opt),
    (∀ o ∈ kept, ∃ o' ∈ L.foldl pruneStep kept, o'.dom o = true) ∧
    (∀ o ∈ L, ∃ o' ∈ L.foldl pruneStep kept, o'.dom o = true)
  | [], kept => ⟨fun o ho => ⟨o, ho, Opt.dom_refl o⟩, fun o ho => by cases ho⟩
  | x :: L, kept => by
      obtain ⟨ih1, ih2⟩ := prune_complete_aux L (pruneStep kept x)
      simp only [List.foldl_cons]
      have hx : ∃ o' ∈ pruneStep kept x, o'.dom x = true := by
        unfold pruneStep
        split
        · rename_i h
          obtain ⟨o', ho', hd⟩ := List.any_eq_true.1 h
          exact ⟨o', ho', hd⟩
        · exact ⟨x, by simp, Opt.dom_refl x⟩
      have hkept : ∀ o ∈ kept, o ∈ pruneStep kept x := by
        intro o ho; unfold pruneStep; split
        · exact ho
        · exact List.mem_append_left _ ho
      refine ⟨fun o ho => ih1 o (hkept o ho), fun o ho => ?_⟩
      rw [List.mem_cons] at ho
      rcases ho with rfl | ho
      · obtain ⟨o', ho', hd⟩ := hx
        obtain ⟨o'', ho'', hd'⟩ := ih1 o' ho'
        exact ⟨o'', ho'', Opt.dom_trans hd' hd⟩
      · exact ih2 o ho

/-- Pruning keeps, for every option, an option that dominates it. -/
theorem prune_complete {L : List Opt} {o : Opt} (h : o ∈ L) : ∃ o' ∈ prune L, o'.dom o = true :=
  (prune_complete_aux L []).2 o h

mutual
/-- The pages of a subtree, the page itself first. -/
def Page.pids : Page → List Nat
  | .rule pid .. => [pid]
  | .policy pid _ _ _ _ _ slots => pid :: Slots.pids slots
  | .split pid _ slots => pid :: Slots.pids slots
def Slots.pids : Slots → List Nat
  | .nil => []
  | .cons _ ch rest => Page.pids ch ++ Slots.pids rest
end

/-- The cut with knowledge K that opens the pages marked by o. -/
def cutKO (K : Known) (o : Nat → Bool) : Cfg := { K := K, o := o, naive := false }

/-- The set a sealed slot offers, (H1)–(H3). -/
def sealedSet (K : Known) (p : Option Alg) (h : Hdr) : List St :=
  if violated K h.own then [unitP p]
  else if (!h.lift.isEmpty && violated K h.lift) then h.lmask else h.mask

mutual
/-- The options of an opened page: its contribution sets with the opened pages that give them. -/
def Page.opts (K : Known) (p : Option Alg) : Page → List Opt
  | .rule pid e tg cond obs =>
      [(contribOf p (pairsOf (some e) (tg.aset K) (ruleVT K e cond obs)), [pid])]
  | .policy pid a _ _ tg obs slots =>
      prune ((Slots.opts K a [([unit a], [])] slots).map fun xp =>
        (contribOf p (pairsOf none (tg.aset K) (policyVT K a obs xp.1)), pid :: xp.2))
  | .split pid a slots =>
      prune ((Slots.opts K a [([unit a], [])] slots).map fun xp => (xp.1, pid :: xp.2))
/-- The fold of the options of the slots, left to right, from the options `cur`. -/
def Slots.opts (K : Known) (a : Alg) (cur : List Opt) : Slots → List Opt
  | .nil => cur
  | .cons h ch rest =>
      Slots.opts K a
        (prune (cur.flatMap fun xp =>
          ((if violated K h.own then [([unitP (some a)], [])]
            else (sealedSet K (some a) h, []) :: Page.opts K (some a) ch).map fun sq =>
              (prod2 (op a) xp.1 sq.1, xp.2 ++ sq.2))))
        rest
end

/-- The options of a slot. -/
def slotOpts (K : Known) (p : Option Alg) (h : Hdr) (ch : Page) : List Opt :=
  if violated K h.own then [([unitP p], [])] else (sealedSet K p h, []) :: Page.opts K p ch

/-- The options of the root slot. -/
def rootOpts (ix : Index) (K : Known) : List Opt := slotOpts K none ix.rootHdr ix.root

def minOpt : List Nat → Option Nat
  | [] => none
  | x :: xs => match minOpt xs with
    | none => some x
    | some y => some (min x y)

/-- **The tree programme of Theorem 3(c).**  The fewest opened index pages that certify d under
the knowledge K, or `none` when no cut over these keys certifies d. -/
def optPages (ix : Index) (K : Known) (d : V6) : Option Nat :=
  minOpt (((rootOpts ix K).filter fun o => o.1.all (· == St.v d)).map (·.2.length))

/-! ### Correctness of the tree programme -/

/-- The pages strictly below a page. -/
def Page.pidsBelow : Page → List Nat
  | .rule .. => []
  | .policy _ _ _ _ _ _ slots => Slots.pids slots
  | .split _ _ slots => Slots.pids slots

theorem Page.pids_eq (pg : Page) : Page.pids pg = pg.pid :: pg.pidsBelow := by
  cases pg <;> rfl

theorem SubL.refl : ∀ As : List (List St), SubL As As
  | [] => SubL.nil
  | _ :: As => SubL.cons (fun _ h => h) (SubL.refl As)

/-- o agrees with the list P on the pages of a list. -/
def AgreeOn (o : Nat → Bool) (pids P : List Nat) : Prop := ∀ i ∈ pids, o i = decide (i ∈ P)

mutual
theorem Page.contrib_o_congr (K : Known) (p : Option Alg) {o o' : Nat → Bool} :
    (pg : Page) → (∀ i ∈ Page.pidsBelow pg, o i = o' i) →
      Page.contrib (cutKO K o) p pg = Page.contrib (cutKO K o') p pg
  | .rule .., _ => rfl
  | .policy _ a _ _ tg obs slots, h => by
      simp only [Page.contrib]
      rw [Slots.sets_o_congr K a slots h]; rfl
  | .split _ a slots, h => by
      simp only [Page.contrib]
      rw [Slots.sets_o_congr K a slots h]
theorem Slots.sets_o_congr (K : Known) (a : Alg) {o o' : Nat → Bool} :
    (ss : Slots) → (∀ i ∈ Slots.pids ss, o i = o' i) →
      Slots.sets (cutKO K o) a ss = Slots.sets (cutKO K o') a ss
  | .nil, _ => rfl
  | .cons h ch rest, hag => by
      rw [Slots.sets_cons, Slots.sets_cons]
      have hch : ∀ i ∈ Page.pids ch, o i = o' i := fun i hi => hag i (by simp [Slots.pids, hi])
      have hrest : ∀ i ∈ Slots.pids rest, o i = o' i := fun i hi => hag i (by simp [Slots.pids, hi])
      congr 1
      · unfold slotSet
        have h1 : o ch.pid = o' ch.pid := hch _ (by rw [Page.pids_eq]; simp)
        have h2 := Page.contrib_o_congr K (some a) ch (fun i hi => hch i (by rw [Page.pids_eq]; simp [hi]))
        show headerSet (cutKO K o) (some a) h (o ch.pid) (fun _ => Page.contrib (cutKO K o) (some a) ch) =
          headerSet (cutKO K o') (some a) h (o' ch.pid) (fun _ => Page.contrib (cutKO K o') (some a) ch)
        rw [h1, h2]; rfl
      · exact Slots.sets_o_congr K a rest hrest
end

theorem slotSet_cutKO_sealed (K : Known) (o : Nat → Bool) (p : Option Alg) (h : Hdr) (ch : Page)
    (hop : o ch.pid = false) : slotSet (cutKO K o) p h ch = sealedSet K p h :=
  slotSet_sealed (cutKO K o) rfl p h ch hop

theorem slotSet_cutKO_opened (K : Known) (o : Nat → Bool) (p : Option Alg) (h : Hdr) (ch : Page)
    (hop : o ch.pid = true) (hv : violated K h.own = false) :
    slotSet (cutKO K o) p h ch = Page.contrib (cutKO K o) p ch := by
  rw [slotSet_opened (cutKO K o) rfl p h ch hop]
  show (if violated K h.own = true then _ else _) = _
  rw [hv]; rfl

theorem slotSet_cutKO_own (K : Known) (o : Nat → Bool) (p : Option Alg) (h : Hdr) (ch : Page)
    (hv : violated K h.own = true) : slotSet (cutKO K o) p h ch = [unitP p] :=
  slotSet_own (cutKO K o) p h ch hv

theorem agreeOn_append {o : Nat → Bool} {A B P Q : List Nat} (hdis : ∀ i ∈ A, i ∉ B)
    (hP : ∀ i ∈ P, i ∈ A) (hQ : ∀ i ∈ Q, i ∈ B) (h : AgreeOn o (A ++ B) (P ++ Q)) :
    AgreeOn o A P ∧ AgreeOn o B Q := by
  constructor
  · intro i hi
    rw [h i (List.mem_append_left _ hi)]
    simp only [List.mem_append, decide_eq_decide]
    exact ⟨fun h' => h'.elim id (fun hq => absurd (hQ i hq) (hdis i hi)), Or.inl⟩
  · intro i hi
    rw [h i (List.mem_append_right _ hi)]
    simp only [List.mem_append, decide_eq_decide]
    exact ⟨fun h' => h'.elim (fun hp => absurd hi (hdis i (hP i hp))) id, Or.inr⟩

/-- Soundness of the options of one slot, given that of the options of its page. -/
theorem slotOpts_sound (K : Known) (p : Option Alg) (h : Hdr) (ch : Page)
    (ihp : ∀ sq ∈ Page.opts K p ch, ch.pid ∈ sq.2 ∧ (∀ i ∈ sq.2, i ∈ Page.pids ch) ∧ sq.2.Nodup ∧
      ∀ o, AgreeOn o (Page.pids ch) sq.2 → SetEq (Page.contrib (cutKO K o) p ch) sq.1) :
    ∀ sq ∈ slotOpts K p h ch, (∀ i ∈ sq.2, i ∈ Page.pids ch) ∧ sq.2.Nodup ∧
      ∀ o, AgreeOn o (Page.pids ch) sq.2 → SetEq (slotSet (cutKO K o) p h ch) sq.1 := by
  intro sq hsq
  unfold slotOpts at hsq
  by_cases hv : violated K h.own = true
  · simp only [hv, ↓reduceIte, List.mem_singleton] at hsq
    subst hsq
    exact ⟨(fun _ hx => by cases hx), List.nodup_nil, (fun o _ => by rw [slotSet_cutKO_own K o p h ch hv]; exact SetEq.refl _)⟩
  · have hv' : violated K h.own = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hsq
    rcases hsq with rfl | hsq
    · refine ⟨(fun _ hx => by cases hx), List.nodup_nil, fun o hag => ?_⟩
      have hop : o ch.pid = false := by
        have := hag ch.pid (by rw [Page.pids_eq]; simp); simpa using this
      rw [slotSet_cutKO_sealed K o p h ch hop]; exact SetEq.refl _
    · obtain ⟨hpid, hsub, hnd, hset⟩ := ihp sq hsq
      refine ⟨hsub, hnd, fun o hag => ?_⟩
      have hop : o ch.pid = true := by
        have := hag ch.pid (by rw [Page.pids_eq]; simp); simpa [hpid] using this
      rw [slotSet_cutKO_opened K o p h ch hop hv']
      exact hset o hag

theorem foldl_prod_setEq (a : Alg) (As : List (List St)) {X Y : List St} (h : SetEq X Y) :
    SetEq (As.foldl (prod2 (op a)) X) (As.foldl (prod2 (op a)) Y) :=
  SetEq.of_subsets (foldl_prod_mono a (SubL.refl As) h.subset) (foldl_prod_mono a (SubL.refl As) h.superset)

theorem prod2_setEq (a : Alg) {X X' S S' : List St} (hX : SetEq X X') (hS : SetEq S S') :
    SetEq (prod2 (op a) X S) (prod2 (op a) X' S') :=
  SetEq.of_subsets (prod2_mono hX.subset hS.subset) (prod2_mono hX.superset hS.superset)

mutual
/-- **Soundness of the tree programme**: every option of an opened page is attained by opening
exactly its pages (on distinct page numbers). -/
theorem Page.opts_sound (K : Known) (p : Option Alg) :
    (pg : Page) → (Page.pids pg).Nodup → ∀ sq ∈ Page.opts K p pg,
      pg.pid ∈ sq.2 ∧ (∀ i ∈ sq.2, i ∈ Page.pids pg) ∧ sq.2.Nodup ∧
      ∀ o, AgreeOn o (Page.pids pg) sq.2 → SetEq (Page.contrib (cutKO K o) p pg) sq.1
  | .rule pid e tg cond obs, _, sq, hsq => by
      simp only [Page.opts, List.mem_singleton] at hsq
      subst hsq
      exact ⟨by simp [Page.pid], fun i hi => hi, by simp, fun o _ => SetEq.refl _⟩
  | .policy pid a ord rc tg obs slots, hnd, sq, hsq => by
      have hnd' : pid ∉ Slots.pids slots ∧ (Slots.pids slots).Nodup := List.nodup_cons.1 hnd
      simp only [Page.opts] at hsq
      have := prune_sound hsq
      rw [List.mem_map] at this
      obtain ⟨xp, hxp, rfl⟩ := this
      obtain ⟨x0, hx0, P1, hP, hsub, hnd1, hset⟩ := Slots.opts_sound K a slots hnd'.2 _ xp hxp
      simp only [List.mem_singleton] at hx0
      subst hx0
      simp only [List.nil_append] at hP
      refine ⟨by simp [Page.pid], fun i hi => ?_, ?_, fun o hag => ?_⟩
      · simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · simp [Page.pids]
        · rw [hP] at hi; simp [Page.pids, hsub i hi]
      · rw [hP, List.nodup_cons]
        exact ⟨fun h => hnd'.1 (hsub _ h), hnd1⟩
      · have hag' : AgreeOn o (Slots.pids slots) P1 := by
          intro i hi
          rw [hag i (by simp [Page.pids, hi]), hP]
          simp only [List.mem_cons, decide_eq_decide]
          exact ⟨fun h => h.elim (fun he => absurd (he ▸ hi) hnd'.1) id, Or.inr⟩
        show SetEq (contribOf p (pairsOf none (tg.aset K) (policyVT K a obs (foldSets a (Slots.sets (cutKO K o) a slots)))))
          (contribOf p (pairsOf none (tg.aset K) (policyVT K a obs xp.1)))
        exact contribOf_pairs_congr p none _ (f5Set_congr _ obs (img_congr (hset o hag')))
  | .split pid a slots, hnd, sq, hsq => by
      have hnd' : pid ∉ Slots.pids slots ∧ (Slots.pids slots).Nodup := List.nodup_cons.1 hnd
      simp only [Page.opts] at hsq
      have := prune_sound hsq
      rw [List.mem_map] at this
      obtain ⟨xp, hxp, rfl⟩ := this
      obtain ⟨x0, hx0, P1, hP, hsub, hnd1, hset⟩ := Slots.opts_sound K a slots hnd'.2 _ xp hxp
      simp only [List.mem_singleton] at hx0
      subst hx0
      simp only [List.nil_append] at hP
      refine ⟨by simp [Page.pid], fun i hi => ?_, ?_, fun o hag => ?_⟩
      · simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · simp [Page.pids]
        · rw [hP] at hi; simp [Page.pids, hsub i hi]
      · rw [hP, List.nodup_cons]
        exact ⟨fun h => hnd'.1 (hsub _ h), hnd1⟩
      · have hag' : AgreeOn o (Slots.pids slots) P1 := by
          intro i hi
          rw [hag i (by simp [Page.pids, hi]), hP]
          simp only [List.mem_cons, decide_eq_decide]
          exact ⟨fun h => h.elim (fun he => absurd (he ▸ hi) hnd'.1) id, Or.inr⟩
        exact hset o hag'
theorem Slots.opts_sound (K : Known) (a : Alg) :
    (ss : Slots) → (Slots.pids ss).Nodup → ∀ (cur : List Opt), ∀ xp ∈ Slots.opts K a cur ss,
      ∃ x0 ∈ cur, ∃ P1, xp.2 = x0.2 ++ P1 ∧ (∀ i ∈ P1, i ∈ Slots.pids ss) ∧ P1.Nodup ∧
        ∀ o, AgreeOn o (Slots.pids ss) P1 →
          SetEq ((Slots.sets (cutKO K o) a ss).foldl (prod2 (op a)) x0.1) xp.1
  | .nil, _, cur, xp, hxp => by
      simp only [Slots.opts] at hxp
      exact ⟨xp, hxp, [], by simp, (fun _ hx => by cases hx), List.nodup_nil, (fun o _ => SetEq.refl _)⟩
  | .cons h ch rest, hnd, cur, xp, hxp => by
      have hnd' : (Page.pids ch ++ Slots.pids rest).Nodup := hnd
      rw [List.nodup_append] at hnd'
      obtain ⟨hndc, hndr, hdis⟩ := hnd'
      simp only [Slots.opts] at hxp
      obtain ⟨x1, hx1, P2, hP2, hsub2, hnd2, hset2⟩ := Slots.opts_sound K a rest hndr _ xp hxp
      have hx1' := prune_sound hx1
      rw [List.mem_flatMap] at hx1'
      obtain ⟨x0, hx0, hx1''⟩ := hx1'
      rw [List.mem_map] at hx1''
      obtain ⟨sq, hsq, rfl⟩ := hx1''
      obtain ⟨hsubq, hndq, hsetq⟩ := slotOpts_sound K (some a) h ch
        (Page.opts_sound K (some a) ch hndc) sq hsq
      refine ⟨x0, hx0, sq.2 ++ P2, by rw [hP2, List.append_assoc], fun i hi => ?_, ?_, fun o hag => ?_⟩
      · rw [List.mem_append] at hi
        show i ∈ Page.pids ch ++ Slots.pids rest
        rcases hi with hi | hi
        · exact List.mem_append_left _ (hsubq i hi)
        · exact List.mem_append_right _ (hsub2 i hi)
      · rw [List.nodup_append]
        exact ⟨hndq, hnd2, fun i hi j hj hij => hdis i (hsubq i hi) j (hsub2 j hj) hij⟩
      · have hag' : AgreeOn o (Page.pids ch ++ Slots.pids rest) (sq.2 ++ P2) := hag
        obtain ⟨hagc, hagr⟩ := agreeOn_append (fun i hi hr => hdis i hi i hr rfl) hsubq hsub2 hag'
        rw [Slots.sets_cons, List.foldl_cons]
        exact (foldl_prod_setEq a _ (prod2_setEq a (SetEq.refl _) (hsetq o hagc))).trans (hset2 o hagr)
end

/-- Completeness of the options of one slot, given that of the options of its page. -/
theorem slotOpts_complete (K : Known) (p : Option Alg) (h : Hdr) (ch : Page) (o : Nat → Bool)
    (ihp : ∃ sq ∈ Page.opts K p ch, sq.1 ⊆ Page.contrib (cutKO K o) p ch ∧
      sq.2.length ≤ 1 + (Page.pidsBelow ch).countP o) :
    ∃ sq ∈ slotOpts K p h ch, sq.1 ⊆ slotSet (cutKO K o) p h ch ∧ sq.2.length ≤ (Page.pids ch).countP o := by
  unfold slotOpts
  by_cases hv : violated K h.own = true
  · simp only [hv, ↓reduceIte]
    exact ⟨_, List.mem_singleton.2 rfl, by rw [slotSet_cutKO_own K o p h ch hv]; exact fun _ h => h,
      Nat.zero_le _⟩
  · have hv' : violated K h.own = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, ↓reduceIte]
    cases hop : o ch.pid with
    | false =>
      exact ⟨_, List.mem_cons_self .., by rw [slotSet_cutKO_sealed K o p h ch hop]; exact fun _ h => h, Nat.zero_le _⟩
    | true =>
      obtain ⟨sq, hsq, hset, hlen⟩ := ihp
      refine ⟨sq, List.mem_cons_of_mem _ hsq, by rw [slotSet_cutKO_opened K o p h ch hop hv']; exact hset, ?_⟩
      rw [Page.pids_eq, List.countP_cons]
      simp [hop]; omega

mutual
/-- **Completeness of the tree programme**: whatever pages a cut opens below a page, some option
of the page has a smaller set at no larger cost. -/
theorem Page.opts_complete (K : Known) (p : Option Alg) (o : Nat → Bool) :
    (pg : Page) → ∃ sq ∈ Page.opts K p pg, sq.1 ⊆ Page.contrib (cutKO K o) p pg ∧
      sq.2.length ≤ 1 + (Page.pidsBelow pg).countP o
  | .rule pid e tg cond obs => ⟨_, List.mem_singleton.2 rfl, fun _ h => h, by simp [Page.pidsBelow]⟩
  | .policy pid a ord rc tg obs slots => by
      obtain ⟨xp, hxp, hset, hlen⟩ := Slots.opts_complete K a o slots [([unit a], [])] _ (List.mem_singleton.2 rfl)
      have hm : (contribOf p (pairsOf none (tg.aset K) (policyVT K a obs xp.1)), pid :: xp.2) ∈
          (Slots.opts K a [([unit a], [])] slots).map fun xp =>
            (contribOf p (pairsOf none (tg.aset K) (policyVT K a obs xp.1)), pid :: xp.2) :=
        List.mem_map.2 ⟨xp, hxp, rfl⟩
      obtain ⟨sq, hsq, hdom⟩ := prune_complete hm
      rw [Opt.dom_iff] at hdom
      refine ⟨sq, hsq, fun x hx => ?_, ?_⟩
      · have hx' := hdom.1 hx
        show x ∈ contribOf p (pairsOf none (tg.aset K) (policyVT K a obs (foldSets a (Slots.sets (cutKO K o) a slots))))
        exact contribOf_mono p (pairsOf_mono _ (fun _ h => h) (f5Set_mono (Known.le_refl K) obs (img_mono hset))) hx'
      · simp only [List.length_cons] at hdom; simp only [Page.pidsBelow]; simp at hlen; omega
  | .split pid a slots => by
      obtain ⟨xp, hxp, hset, hlen⟩ := Slots.opts_complete K a o slots [([unit a], [])] _ (List.mem_singleton.2 rfl)
      have hm : (xp.1, pid :: xp.2) ∈ (Slots.opts K a [([unit a], [])] slots).map fun xp => (xp.1, pid :: xp.2) :=
        List.mem_map.2 ⟨xp, hxp, rfl⟩
      obtain ⟨sq, hsq, hdom⟩ := prune_complete hm
      rw [Opt.dom_iff] at hdom
      refine ⟨sq, hsq, fun x hx => hset (hdom.1 hx), ?_⟩
      simp only [List.length_cons] at hdom; simp only [Page.pidsBelow]; simp at hlen; omega
theorem Slots.opts_complete (K : Known) (a : Alg) (o : Nat → Bool) :
    (ss : Slots) → ∀ (cur : List Opt), ∀ x0 ∈ cur, ∃ xp ∈ Slots.opts K a cur ss,
      xp.1 ⊆ (Slots.sets (cutKO K o) a ss).foldl (prod2 (op a)) x0.1 ∧
      xp.2.length ≤ x0.2.length + (Slots.pids ss).countP o
  | .nil, cur, x0, hx0 => ⟨x0, hx0, fun _ h => h, by simp [Slots.pids]⟩
  | .cons h ch rest, cur, x0, hx0 => by
      obtain ⟨sq, hsq, hsetq, hlenq⟩ := slotOpts_complete K (some a) h ch o (Page.opts_complete K (some a) o ch)
      have hm : (prod2 (op a) x0.1 sq.1, x0.2 ++ sq.2) ∈ cur.flatMap fun xp =>
          ((if violated K h.own then [([unitP (some a)], [])]
            else (sealedSet K (some a) h, []) :: Page.opts K (some a) ch).map fun sq =>
              (prod2 (op a) xp.1 sq.1, xp.2 ++ sq.2)) :=
        List.mem_flatMap.2 ⟨x0, hx0, List.mem_map.2 ⟨sq, hsq, rfl⟩⟩
      obtain ⟨x1, hx1, hdom⟩ := prune_complete hm
      rw [Opt.dom_iff] at hdom
      obtain ⟨xp, hxp, hset, hlen⟩ := Slots.opts_complete K a o rest _ x1 hx1
      refine ⟨xp, hxp, fun x hx => ?_, ?_⟩
      · rw [Slots.sets_cons, List.foldl_cons]
        exact foldl_prod_mono a (SubL.refl _) (fun y hy => prod2_mono (fun _ h => h) hsetq (hdom.1 hy)) (hset hx)
      · simp only [Slots.pids, List.countP_append]
        simp only [List.length_append] at hdom
        omega
end

theorem minOpt_some : ∀ {xs : List Nat} {k : Nat}, minOpt xs = some k ↔ (k ∈ xs ∧ ∀ y ∈ xs, k ≤ y)
  | [], k => by simp [minOpt]
  | x :: xs, k => by
      simp only [minOpt]
      cases h : minOpt xs with
      | none =>
        have : xs = [] := by
          cases xs with
          | nil => rfl
          | cons y ys => cases h' : minOpt ys <;> simp [minOpt, h'] at h
        subst this
        simp only [Option.some.injEq, List.mem_singleton, forall_eq]
        constructor
        · rintro rfl; exact ⟨rfl, Nat.le_refl _⟩
        · rintro ⟨rfl, _⟩; rfl
      | some m =>
        have ih := (minOpt_some (xs := xs) (k := m)).1 h
        simp only [Option.some.injEq, List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro rfl
          refine ⟨?_, Nat.min_le_left _ _, fun y hy => Nat.le_trans (Nat.min_le_right _ _) (ih.2 y hy)⟩
          by_cases hxm : x ≤ m
          · left; omega
          · right; rw [show min x m = m by omega]; exact ih.1
        · rintro ⟨hk, hkx, hky⟩
          have := hky m ih.1
          rcases hk with rfl | hk
          · omega
          · have := ih.2 k hk; omega

theorem minOpt_none : ∀ {xs : List Nat}, minOpt xs = none ↔ xs = []
  | [] => by simp [minOpt]
  | x :: xs => by simp only [minOpt]; cases minOpt xs <;> simp

theorem rootOpts_sound (ix : Index) (hnd : (Page.pids ix.root).Nodup) (K : Known) :
    ∀ sq ∈ rootOpts ix K, (∀ i ∈ sq.2, i ∈ Page.pids ix.root) ∧ sq.2.Nodup ∧
      ∀ o, AgreeOn o (Page.pids ix.root) sq.2 → SetEq (ix.V (cutKO K o)) sq.1 :=
  slotOpts_sound K none ix.rootHdr ix.root (Page.opts_sound K none ix.root hnd)

theorem rootOpts_complete (ix : Index) (K : Known) (o : Nat → Bool) :
    ∃ sq ∈ rootOpts ix K, sq.1 ⊆ ix.V (cutKO K o) ∧ sq.2.length ≤ (Page.pids ix.root).countP o :=
  slotOpts_complete K none ix.rootHdr ix.root o (Page.opts_complete K none o ix.root)

theorem V_nonempty (ix : Index) (hv : ix.Valid) (c : Cfg) (hn : c.naive = false) : ∃ x, x ∈ ix.V c :=
  ⟨_, ix.value_mem_V hv c hn c.K.completion c.K.agrees_completion⟩

/-- An option whose set is {d} gives a cut that certifies d, at most as many pages. -/
theorem option_achieves (ix : Index) (hv : ix.Valid) (hnd : (Page.pids ix.root).Nodup) (K : Known) (d : V6)
    (sq : Opt) (hsq : sq ∈ rootOpts ix K) (hd : sq.1.all (· == St.v d) = true) :
    ix.accepts (cutKO K fun i => decide (i ∈ sq.2)) d ∧
      (Page.pids ix.root).countP (fun i => decide (i ∈ sq.2)) ≤ sq.2.length := by
  obtain ⟨_, _, hset⟩ := rootOpts_sound ix hnd K sq hsq
  have hV := hset (fun i => decide (i ∈ sq.2)) (fun _ _ => rfl)
  refine ⟨?_, ?_⟩
  · unfold Index.accepts
    rw [setEq_singleton]
    have hall : ∀ x ∈ ix.V (cutKO K fun i => decide (i ∈ sq.2)), x = .v d := by
      intro x hx
      have := List.all_eq_true.1 hd x (hV.subset hx)
      simpa using this
    obtain ⟨x, hx⟩ := V_nonempty ix hv (cutKO K fun i => decide (i ∈ sq.2)) rfl
    exact ⟨by rw [← hall x hx]; exact hx, hall⟩
  · rw [List.countP_eq_length_filter]
    apply nodup_subset_length_le ((hnd.sublist List.filter_sublist))
    intro i hi
    rw [List.mem_filter] at hi
    simpa using hi.2

/-- A cut that certifies d is dominated by an option whose set is {d}. -/
theorem option_dominates (ix : Index) (K : Known) (d : V6) (o : Nat → Bool) (hacc : ix.accepts (cutKO K o) d) :
    ∃ sq ∈ rootOpts ix K, sq.1.all (· == St.v d) = true ∧ sq.2.length ≤ (Page.pids ix.root).countP o := by
  obtain ⟨sq, hsq, hsub, hlen⟩ := rootOpts_complete ix K o
  refine ⟨sq, hsq, List.all_eq_true.2 fun x hx => ?_, hlen⟩
  have := hacc.mem_single (hsub hx)
  simp [this]

/-- **Theorem 3(c).**  On a valid index with distinct page numbers and for a fixed knowledge K,
the tree programme returns k exactly when k is the fewest opened index pages of a cut that
certifies d under K. -/
theorem theorem3c (ix : Index) (hv : ix.Valid) (hnd : (Page.pids ix.root).Nodup) (K : Known) (d : V6) (k : Nat) :
    optPages ix K d = some k ↔
      ((∃ o, ix.accepts (cutKO K o) d ∧ (Page.pids ix.root).countP o = k) ∧
        ∀ o, ix.accepts (cutKO K o) d → k ≤ (Page.pids ix.root).countP o) := by
  unfold optPages
  rw [minOpt_some]
  constructor
  · rintro ⟨hk, hmin⟩
    rw [List.mem_map] at hk
    obtain ⟨sq, hsq, rfl⟩ := hk
    rw [List.mem_filter] at hsq
    have hopt : ∀ o, ix.accepts (cutKO K o) d → sq.2.length ≤ (Page.pids ix.root).countP o := by
      intro o hacc
      obtain ⟨sq', hsq', hd', hlen'⟩ := option_dominates ix K d o hacc
      exact Nat.le_trans (hmin _ (List.mem_map.2 ⟨sq', List.mem_filter.2 ⟨hsq', hd'⟩, rfl⟩)) hlen'
    obtain ⟨hacc, hcount⟩ := option_achieves ix hv hnd K d sq hsq.1 hsq.2
    exact ⟨⟨_, hacc, Nat.le_antisymm hcount (hopt _ hacc)⟩, hopt⟩
  · rintro ⟨⟨o, hacc, hcount⟩, hopt⟩
    obtain ⟨sq, hsq, hd, hlen⟩ := option_dominates ix K d o hacc
    refine ⟨List.mem_map.2 ⟨sq, List.mem_filter.2 ⟨hsq, hd⟩, Nat.le_antisymm (hcount ▸ hlen) ?_⟩, ?_⟩
    · obtain ⟨hacc', hcount'⟩ := option_achieves ix hv hnd K d sq hsq hd
      exact Nat.le_trans (hopt _ hacc') hcount'
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨sq', hsq', rfl⟩ := hy
      rw [List.mem_filter] at hsq'
      obtain ⟨hacc', hcount'⟩ := option_achieves ix hv hnd K d sq' hsq'.1 hsq'.2
      exact Nat.le_trans (hopt _ hacc') hcount'

/-- **Theorem 3(c), the negative answer.**  The programme returns `none` exactly when no cut
over the knowledge K certifies d. -/
theorem theorem3c_none (ix : Index) (hv : ix.Valid) (hnd : (Page.pids ix.root).Nodup) (K : Known) (d : V6) :
    optPages ix K d = none ↔ ∀ o, ¬ ix.accepts (cutKO K o) d := by
  unfold optPages
  rw [minOpt_none]
  constructor
  · intro h o hacc
    obtain ⟨sq, hsq, hd, _⟩ := option_dominates ix K d o hacc
    have : sq.2.length ∈ ((rootOpts ix K).filter fun o => o.1.all (· == St.v d)).map (·.2.length) :=
      List.mem_map.2 ⟨sq, List.mem_filter.2 ⟨hsq, hd⟩, rfl⟩
    rw [h] at this; cases this
  · intro h
    cases hl : ((rootOpts ix K).filter fun o => o.1.all (· == St.v d)).map (·.2.length) with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hy : y ∈ ((rootOpts ix K).filter fun o => o.1.all (· == St.v d)).map (·.2.length) := by rw [hl]; simp
      rw [List.mem_map] at hy
      obtain ⟨sq, hsq, _⟩ := hy
      rw [List.mem_filter] at hsq
      exact h _ (option_achieves ix hv hnd K d sq hsq.1 hsq.2).1

/-! ## Proposition 9: the lower bound and its two parts -/

/-- The knowledge of the keys of a list on the request r. -/
def knowQ (r : Req) (Q : List Key) : Known := fun k => if k ∈ Q then some (r k) else none

theorem knowQ_agrees (r : Req) (Q : List Key) : Agrees (knowQ r Q) r := by
  intro k b hk
  unfold knowQ at hk
  split at hk
  · cases hk; rfl
  · cases hk

/-- lb_idx: the optimum of Theorem 3(c) when every key is read. -/
def lbIdx (ix : Index) (r : Req) (d : V6) : Option Nat := optPages ix (full r) d

/-- The bags of the keys of Q fix the decision over every completion of the other keys. -/
def FixesDecision (ix : Index) (r : Req) (Q : List Key) (d : V6) : Prop :=
  ∀ ρ : Req, (∀ k ∈ Q, ρ k = r k) → ix.value ρ = d

/-- **Proposition 9.**  Every certificate (O, Q) of d for r — O the opened pages, Q the keys
read, the request attributes ξ included — satisfies |O| ≥ lb_idx (by `Index.V_mono` and
Theorem 3(c)) and the keys ξ ∪ Q fix the decision (by Theorem 1); hence |Q| ≥ lb_sup for the
least size lb_sup of a key set that, with ξ, fixes the decision. -/
theorem proposition9 (ix : Index) (hv : ix.Valid) (hnd : (Page.pids ix.root).Nodup) (r : Req)
    (xi Q : List Key) (o : Nat → Bool) (d : V6) (hacc : ix.accepts (cutKO (knowQ r (xi ++ Q)) o) d) :
    (∃ k, lbIdx ix r d = some k ∧ k ≤ (Page.pids ix.root).countP o) ∧ FixesDecision ix r (xi ++ Q) d := by
  constructor
  · have hle : (cutKO (knowQ r (xi ++ Q)) o).le (cutKO (full r) o) :=
      ⟨knowQ_agrees r _, fun _ h => h, rfl, rfl⟩
    have hmono := ix.V_mono hv hle
    have hacc' : ix.accepts (cutKO (full r) o) d := by
      unfold Index.accepts
      rw [setEq_singleton]
      have hall : ∀ x ∈ ix.V (cutKO (full r) o), x = .v d := fun x hx => hacc.mem_single (hmono hx)
      obtain ⟨x, hx⟩ := V_nonempty ix hv (cutKO (full r) o) rfl
      exact ⟨by rw [← hall x hx]; exact hx, hall⟩
    cases h : lbIdx ix r d with
    | none => exact absurd hacc' ((theorem3c_none ix hv hnd (full r) d).1 h o)
    | some k => exact ⟨k, rfl, ((theorem3c ix hv hnd (full r) d k).1 h).2 o hacc'⟩
  · intro ρ hρ
    have hag : Agrees (knowQ r (xi ++ Q)) ρ := by
      intro k b hk
      unfold knowQ at hk
      split at hk
      · rename_i hkq; cases hk; simp [full, hρ k hkq]
      · cases hk
    exact certificate_sound ix hv (cutKO (knowQ r (xi ++ Q)) o) rfl ρ hag d hacc

/-- **Proposition 9, the bound.**  With lb_sup any lower bound on the sizes of the key sets that,
with ξ, fix the decision: |O| ≥ lb_idx, |Q| ≥ lb_sup, and |O| + |Q| ≥ lb_idx + lb_sup. -/
theorem proposition9_bound (ix : Index) (hv : ix.Valid) (hnd : (Page.pids ix.root).Nodup) (r : Req)
    (xi Q : List Key) (o : Nat → Bool) (d : V6) (hacc : ix.accepts (cutKO (knowQ r (xi ++ Q)) o) d)
    (lbSup : Nat) (hlb : ∀ Q' : List Key, FixesDecision ix r (xi ++ Q') d → lbSup ≤ Q'.length) :
    ∃ k, lbIdx ix r d = some k ∧ k ≤ (Page.pids ix.root).countP o ∧ lbSup ≤ Q.length ∧
      k + lbSup ≤ (Page.pids ix.root).countP o + Q.length := by
  obtain ⟨⟨k, hk, hko⟩, hfix⟩ := proposition9 ix hv hnd r xi Q o d hacc
  have := hlb Q hfix
  exact ⟨k, hk, hko, this, by omega⟩

end CertHier
