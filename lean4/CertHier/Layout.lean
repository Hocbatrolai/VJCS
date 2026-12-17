/-
  CertHier.Layout — two closing links.

  1. Layout independence on the real index.  The standard value of a vertex is defined on
     the page tree through the states of its slots, split pages included.  It is the XACML
     value of the vertex over its children in document order, whatever the split layout
     (the statement of Section 1.4, "by (F1) the fold of the slot states of a page, taken
     in order, is the state of the vertex").

  2. The hypotheses of the main theorems are met by concrete indexes: an index built by
     `Index.build` is canonical, valid and ready for Theorem 7, and a cut in which two rules
     test the same unread attribute against different constants is bag-free by (B3).
-/
import CertHier.ObligationsProof
import CertHier.Exactness

namespace CertHier

/-! ## Layout independence -/

mutual
/-- The contributions of the children of a vertex below a slot, in document order, looking
through every split page. -/
def Page.memberCsts (ρ : Req) (a : Alg) : Page → List St
  | .split _ _ slots => Slots.memberCsts ρ a slots
  | .rule pid e tg cond obs => [Page.cst ρ (some a) (.rule pid e tg cond obs)]
  | .policy pid a' ord rc tg obs slots => [Page.cst ρ (some a) (.policy pid a' ord rc tg obs slots)]
def Slots.memberCsts (ρ : Req) (a : Alg) : Slots → List St
  | .nil => []
  | .cons _ ch rest => Page.memberCsts ρ a ch ++ Slots.memberCsts ρ a rest
end

mutual
theorem Page.cst_members (ρ : Req) (a : Alg) :
    (pg : Page) → pg.splitOk a → pg.Valid → foldSt a (Page.memberCsts ρ a pg) = pg.cst ρ (some a)
  | .rule pid e tg cond obs, hs, _ => by
      simp only [Page.memberCsts]
      exact foldSt_singleton a _ (Page.cst_carrier ρ a _ hs)
  | .policy pid a' ord rc tg obs slots, hs, _ => by
      simp only [Page.memberCsts]
      exact foldSt_singleton a _ (Page.cst_carrier ρ a _ hs)
  | .split _ a' inner, hs, hv => by
      simp only [Page.splitOk] at hs
      subst hs
      simp only [Page.memberCsts, Page.cst]
      exact Slots.csts_members ρ a' inner hv
/-- **Layout independence of the index.**  The fold of the slot states of a page — split
pages nested in any way — is the fold of the contributions of the children of the vertex
in document order. -/
theorem Slots.csts_members (ρ : Req) (a : Alg) :
    (ss : Slots) → ss.Valid a → foldSt a (Slots.memberCsts ρ a ss) = foldSt a (Slots.csts ρ a ss)
  | .nil, _ => rfl
  | .cons h ch rest, hv => by
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      simp only [Slots.memberCsts, Slots.csts]
      rw [foldSt_append, Page.cst_members ρ a ch hv'.2.1 hv'.2.2.1,
        Slots.csts_members ρ a rest hv'.2.2.2, foldSt_cons a _ _ (Page.cst_carrier ρ a ch hv'.2.1)]
end

/-- The value of a policy vertex of the index is T7(τ, F5(φ(γ(c₁) ⊕ … ⊕ γ(c_m)))) over its
children c₁, …, c_m in document order: the XACML semantics of Section 1.2, for every split
layout. -/
theorem Page.value_layout_free (ρ : Req) (pid : Nat) (a : Alg) (ord rc : Bool) (tg : Fm)
    (obs : List ObExpr) (slots : Slots) (hv : Slots.Valid a slots) :
    (Page.policy pid a ord rc tg obs slots).value ρ =
      table7 (tg.eval ρ) (f5On ρ obs (final a (foldSt a (Slots.memberCsts ρ a slots)))) := by
  simp only [Page.value, Page.tv, policyVal, valGiven_policy]
  rw [Slots.csts_members ρ a slots hv]

/-! ## The hypotheses are satisfiable -/

/-- The golden trap tree compiles to an index that is canonical, valid and ready for
Theorem 7 in mode (ii). -/
theorem trap_index_ready :
    (Index.build .ii Trap.golden).Canon .ii ∧ (Index.build .ii Trap.golden).Valid ∧
    (Index.build .ii Trap.golden).ObReady := by
  have hs : Trap.golden.Skel :=
    ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  have hw : Trap.golden.SkelOb :=
    ⟨(fun h => Bool.noConfusion h),
      ⟨(fun _ => rfl), trivial, trivial⟩,
      ⟨(fun _ => rfl), trivial, trivial⟩, trivial⟩
  exact ⟨Index.build_canon .ii _ hs rfl, Index.canon_valid (by decide) _ (Index.build_canon .ii _ hs rfl),
    Index.build_obReady (by decide) _ hs rfl hw⟩

namespace FreeExample

/-- Every page of the vertex `Trap.vertex` open, the key `role` unread: two rules test the
same unread attribute against the constants 1 and 2. -/
def cut : Cfg := { K := noKnowledge, o := fun _ => true, naive := false }

def m1 : Atom := { kind := .match, fn := .eq, consts := [.int 1], k0 := 0, k1 := 0,
                   mbp0 := false, mbp1 := false, cf := false }
def m2 : Atom := { kind := .match, fn := .eq, consts := [.int 2], k0 := 0, k1 := 0,
                   mbp0 := false, mbp1 := false, cf := false }

theorem occs : (Index.build .ii (Trap.vertex .DUP .P)).occs cut = [Occ.atom m1, Occ.atom m2] := by decide

/-- The two occurrences are free in the sense of (B3): each constant is a private witness. -/
theorem free : Free [Occ.atom m1, Occ.atom m2] where
  noAsg := by intro x h; simp at h
  exist := by
    intro a h
    simp only [List.mem_cons, Occ.atom.injEq, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  nodup := by decide
  priv := by
    intro a h
    simp only [List.mem_cons, Occ.atom.injEq, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine ⟨.int 1, by decide, ?_⟩
      intro a' h' hne
      simp only [List.mem_cons, Occ.atom.injEq, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl
      · exact absurd rfl hne
      · decide
    · refine ⟨.int 2, by decide, ?_⟩
      intro a' h' hne
      simp only [List.mem_cons, Occ.atom.injEq, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl
      · decide
      · exact absurd rfl hne
  tol := by intro c h; simp at h
  conNe := by intro c h; simp at h

/-- The cut is bag-free. -/
theorem bagFree : BagFreeCut (Index.build .ii (Trap.vertex .DUP .P)) cut := by
  apply bagFreeCut_of_oneKey
  · rw [occs]; decide
  intro k
  rw [occs]
  by_cases hk : k = 0
  · subst hk
    exact KeyBagFree.free free
  · have : ([Occ.atom m1, Occ.atom m2].filter fun o => o.key == k) = [] := by
      have h0 : (0 : Nat) ≠ k := fun h => hk h.symm
      simp [Occ.key, m1, m2, h0]
    rw [this]
    exact KeyBagFree.free Free.nil

end FreeExample

/-- **Theorem 4 on a (B3) cut.**  With two rules that test the same unread attribute against
different constants — the typical cut that is bag-free but not key-read-once — the exact
and the abstract value sets coincide. -/
theorem theorem4_example_B3 :
    ∀ x, (Index.build .ii (Trap.vertex .DUP .P)).E FreeExample.cut x ↔
      x ∈ (Index.build .ii (Trap.vertex .DUP .P)).V FreeExample.cut :=
  theorem4 (m := .ii) (by decide) _
    (Index.build_canon .ii _ (Trap.vertex_skel .DUP .P) rfl) FreeExample.cut rfl FreeExample.bagFree

namespace PairExample

/-- any-of-any(=)(key 0, key 1): a two-key atom, no MustBePresent. -/
def pa : Atom := { kind := .anyOfAny, fn := .eq, consts := [], k0 := 0, k1 := 1,
                   mbp0 := false, mbp1 := false, cf := false }

/-- first-applicable[ Permit if any-of-any(key 0, key 1) ; Deny ]. -/
def tree : Page :=
  .policy 0 .FA true true .tt []
    (.cons default (.rule 1 .P .tt (some (.atom pa)) [])
    (.cons default (.rule 2 .D .tt none []) .nil))

/-- Every page open, both keys unread. -/
def cut : Cfg := { K := noKnowledge, o := fun _ => true, naive := false }

theorem skel : tree.Skel := ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- The two keys have one occurrence between them: the two-key atom. -/
theorem occs : (Index.build .ii tree).occs cut = [Occ.atom pa] := by decide

/-- The atom is a pair in the sense of (B1). -/
theorem pairOK : PairOK cut [Occ.atom pa] pa where
  ne := by decide
  un0 := rfl
  un1 := rfl
  alone := by decide
  rich := rich2_any_of_any pa rfl

/-- The cut is bag-free by (B1) alone. -/
theorem bagFree : BagFreeCut (Index.build .ii tree) cut := by
  unfold BagFreeCut
  rw [occs]
  refine ⟨fun a ha _ => ?_, fun k => ?_⟩
  · simp only [List.mem_singleton, Occ.atom.injEq] at ha
    subst ha
    exact pairOK
  · have : ([Occ.atom pa].filter fun o => o.oneKey && o.key == k) = [] := by
      simp [Occ.oneKey, pa, Atom.two]
    rw [this]
    exact KeyBagFree.free Free.nil

theorem V : (Index.build .ii tree).V cut = [.v .P, .v .D] := by decide

/-! ### One key of the pair read

Key 0 is read and its bag is empty; key 1 is unread and the two-key atom is its only
occurrence: the cut is *key-read-once*.  The abstract evaluator keeps the static set {T, F}
of the atom, so V(C) = {P, D}; but no bag of key 1 can match an empty bag, so E(C) = {D}. -/

/-- Every page open, key 0 read (the empty bag), key 1 unread. -/
def halfCut : Cfg := { K := fun k => if k = 0 then some [] else none, o := fun _ => true, naive := false }

theorem halfOccs : (Index.build .ii tree).occs halfCut = [Occ.atom pa] := by decide

theorem halfV : (Index.build .ii tree).V halfCut = [.v .P, .v .D] := by decide

/-- With an empty bag for key 0 the atom is false whatever key 1 holds. -/
theorem halfEval (ρ : Req) (h : ρ 0 = []) : pa.eval ρ = .F := by
  show pa.evalB (ρ 0) (ρ 1) = .F
  rw [h]
  simp [Atom.evalB, pa]

theorem halfValue (ρ : Req) (h : ρ 0 = []) : (Index.build .ii tree).value ρ = .D := by
  rw [Index.build_value]
  simp only [tree, Page.value, Page.tv, policyVal, Slots.csts, Page.cst, ruleVal, Fm.eval, halfEval ρ h]
  rfl

/-- Permit is not the decision of any request that agrees with the cut. -/
theorem halfNotE : ¬ (Index.build .ii tree).E halfCut (.v .P) := by
  rintro ⟨ρ, hag, hx⟩
  have h0 : ρ 0 = [] := hag.eq (k := 0) (b := []) rfl
  have hv := Index.canon_valid (m := .ii) (by decide) _ (Index.build_canon .ii tree skel rfl)
  have hfull := slotSet_full ρ hv.slot (Page.contrib_full ρ none _ hv.pages)
  have hx' : St.v .P ∈ slotSet (Cfg.fullOpen ρ) none (Index.build .ii tree).rootHdr
      (Index.build .ii tree).root := hx
  have h := hfull.mem_single hx'
  rw [Index.cst_root _ hv ρ, halfValue ρ h0] at h
  cases h

end PairExample

/-- **Theorem 4 on a (B1) cut.**  With a two-key atom on two unread keys the abstract value
set {P, D} is exact: each of the two decisions is the decision of some request. -/
theorem theorem4_example_B1 :
    (∀ x, (Index.build .ii PairExample.tree).E PairExample.cut x ↔
      x ∈ (Index.build .ii PairExample.tree).V PairExample.cut) ∧
    (Index.build .ii PairExample.tree).E PairExample.cut (.v .P) ∧
    (Index.build .ii PairExample.tree).E PairExample.cut (.v .D) := by
  have h4 := theorem4 (m := .ii) (by decide) _
    (Index.build_canon .ii _ PairExample.skel rfl) PairExample.cut rfl PairExample.bagFree
  refine ⟨h4, (h4 _).2 ?_, (h4 _).2 ?_⟩
  · rw [PairExample.V]; simp
  · rw [PairExample.V]; simp

/-- **(B1) needs both keys unread: key-read-once is not enough.**  There is a cut of a
compiled index in which the only occurrence of the only unread key is a two-key atom with
different keys and attainable static values — the cut is key-read-once — whose other key is
read, and E(C) ≠ V(C).  The remark of U1 that key-read-once implies (B1) or (B2) fails for a
two-key atom with one key read; the hypothesis `PairOK.un0` / `un1` cannot be dropped. -/
theorem theorem4_pair_needs_both_keys_unread :
    ∃ (root : Page) (c : Cfg) (a : Atom), root.Skel ∧ root.isSplit = false ∧ c.naive = false ∧
      (Index.build .ii root).occs c = [Occ.atom a] ∧ a.two = true ∧ a.k0 ≠ a.k1 ∧ Rich2 a ∧
      c.K a.k0 = some [] ∧ c.K a.k1 = none ∧
      ¬ (∀ x, x ∈ (Index.build .ii root).V c → (Index.build .ii root).E c x) := by
  refine ⟨PairExample.tree, PairExample.halfCut, PairExample.pa, PairExample.skel, rfl, rfl,
    PairExample.halfOccs, rfl, by decide, rich2_any_of_any _ rfl, rfl, rfl, ?_⟩
  intro h
  exact PairExample.halfNotE (h _ (by rw [PairExample.halfV]; simp))

end CertHier
