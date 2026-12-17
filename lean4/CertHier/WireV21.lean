/-
  CertHier.WireV21 — the first-applicable patch of WIRE v2.1, machine-checked (U5b.2).

  U5 found that Theorem 7 under the semantics `all` needs a first-applicable vertex to be
  walked in document order, while the page format of v2.0 left that to a flag.  WIRE v2.1
  closes the gap twice over:

    layer 1 (page test)   a disclosed first-applicable page without the `ordered` flag is
                          rejected (`Page.faCheck`, `Index.pageCheck21`);
    layer 2 (walk)        the obligation walk treats a first-applicable vertex as ordered
                          whatever the flag says (`obProc`, `kindOf`).

  This module proves that
    * layer 2 alone gives Theorem 7 and Theorem 7′ with no hypothesis on the flag
      (`theorem7_v21`, `theorem7'_v21`);
    * layer 1 alone gives the same for the unchanged walk of v2.0 (`theorem7_v21_page_test`);
    * where layer 1 passes the two walks return the same list (`Index.obligations20_eq`), and
      on a store whose first-applicable pages all carry the flag — every store the compiler
      writes — walk, page test and semantics are those of v2.0 (`v21_no_regression`);
    * the gap of v2.0 is real: `theorem7_v20_needs_ordered_FA` is a five-rule
      first-applicable store on which the v2.0 walk certifies a list that no reading of the
      policy yields.
-/
import CertHier.ObligationsProof

namespace CertHier

/-! ## The two readings agree where the flag is set -/

theorem kindOf20_eq (μ : ObMode) (a : Alg) (ord rc : Bool) (d : Eff) (h : a = .FA → ord = true) :
    kindOf20 μ a ord rc d = kindOf μ a ord rc d := by
  unfold kindOf20 kindOf
  by_cases ha : a = .FA
  · subst ha
    simp [h rfl]
  · have hb : (a == Alg.FA) = false := by simpa using ha
    simp [hb]

mutual
theorem Page.walkStep20_eq (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (pg : Page) → pg.FAOrd → ∀ st, Page.walkStep20 ρ μ d a k pg st = Page.walkStep ρ μ d a k pg st
  | .split _ _ inner, h, st => by
      simp only [Page.walkStep20, Page.walkStep]
      exact Slots.walk20_eq ρ μ d a k inner h st
  | .rule .., _, _ => rfl
  | .policy pid a' ord rc tg obs slots, h, st => by
      have h' : (a' = .FA → ord = true) ∧ Slots.FAOrd slots := h
      simp only [Page.walkStep20, Page.walkStep]
      rw [kindOf20_eq μ a' ord rc d h'.1, Slots.walk20_eq ρ μ d a' _ slots h'.2 false]
theorem Slots.walk20_eq (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    (ss : Slots) → ss.FAOrd → ∀ st, Slots.walk20 ρ μ d a k ss st = Slots.walk ρ μ d a k ss st
  | .nil, _, _ => rfl
  | .cons _ ch rest, h, st => by
      have h' : Page.FAOrd ch ∧ Slots.FAOrd rest := h
      simp only [Slots.walk20, Slots.walk]
      rw [Page.walkStep20_eq ρ μ d a k ch h'.1 st, Slots.walk20_eq ρ μ d a k rest h'.2]
end

/-- On a tree whose first-applicable pages carry the flag, W_μ is the same under both
readings. -/
theorem Page.W20_eq (ρ : Req) (μ : ObMode) (d : Eff) : (pg : Page) → pg.FAOrd → pg.W20 ρ μ d = pg.W ρ μ d
  | .rule .., _ => rfl
  | .split .., _ => rfl
  | .policy pid a ord rc tg obs slots, h => by
      have h' : (a = .FA → ord = true) ∧ Slots.FAOrd slots := h
      simp only [Page.W20, Page.W]
      rw [kindOf20_eq μ a ord rc d h'.1, Slots.walk20_eq ρ μ d a _ slots h'.2 false]

/-! ## Layer 1: the page test -/

mutual
/-- A tree whose first-applicable pages carry the flag passes the page test on every cut. -/
theorem Page.faCheck_of_faOrd (c : Cfg) : (pg : Page) → pg.FAOrd → pg.faCheck c = true
  | .rule .., _ => rfl
  | .policy pid a ord rc tg obs slots, h => by
      have h' : (a = .FA → ord = true) ∧ Slots.FAOrd slots := h
      have hfa : (a != .FA || ord) = true := by
        by_cases ha : a = .FA
        · simp [h'.1 ha]
        · simp [ha]
      simp only [Page.faCheck]
      rw [Slots.faCheck_of_faOrd c slots h'.2, hfa]
      simp
  | .split pid a slots, h => by
      simp only [Page.faCheck]
      rw [Slots.faCheck_of_faOrd c slots h]
      simp
theorem Slots.faCheck_of_faOrd (c : Cfg) : (ss : Slots) → ss.FAOrd → ss.faCheck c = true
  | .nil, _ => rfl
  | .cons _ ch rest, h => by
      have h' : Page.FAOrd ch ∧ Slots.FAOrd rest := h
      simp only [Slots.faCheck]
      rw [Page.faCheck_of_faOrd c ch h'.1, Slots.faCheck_of_faOrd c rest h'.2]
      rfl
end

mutual
/-- The units of a page that passes the page test pass it. -/
theorem Page.unitsOf_faCheck (c : Cfg) :
    (h : Hdr) → (pg : Page) → pg.faCheck c = true → ∀ u ∈ Page.unitsOf c h pg, u.2.faCheck c = true
  | h, .rule pid e tg cond obs, hf, u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu
      subst hu; exact hf
  | h, .policy pid a ord rc tg obs slots, hf, u, hu => by
      simp only [Page.unitsOf, List.mem_singleton] at hu
      subst hu; exact hf
  | h, .split pid a inner, hf, u, hu => by
      simp only [Page.unitsOf] at hu
      by_cases hviol : violated c.K h.own = true
      · simp [hviol] at hu
      · simp only [hviol, Bool.false_eq_true, ite_false] at hu
        by_cases hop : c.o pid = true
        · simp only [hop, ite_true] at hu
          have hf' : Slots.faCheck c inner = true := by simpa [Page.faCheck, hop] using hf
          exact Slots.units_faCheck c inner hf' u hu
        · simp only [hop, Bool.false_eq_true, ite_false, List.mem_singleton] at hu
          subst hu; exact hf
theorem Slots.units_faCheck (c : Cfg) :
    (ss : Slots) → ss.faCheck c = true → ∀ u ∈ Slots.units c ss, u.2.faCheck c = true
  | .nil, _, u, hu => by simp [Slots.units] at hu
  | .cons h ch rest, hf, u, hu => by
      have hf' : Page.faCheck c ch = true ∧ Slots.faCheck c rest = true := by
        simpa [Slots.faCheck] using hf
      simp only [Slots.units, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Page.unitsOf_faCheck c h ch hf'.1 u hu
      · exact Slots.units_faCheck c rest hf'.2 u hu
end

/-- The walk over the units depends on the recursive call only at the units it walks. -/
theorem walkUnits_congr (ruleL : Bool) (c : Cfg) (a : Alg) (d : Eff) (first fc : Bool)
    (rec rec' : Hdr → Page → Option (List Inst)) :
    ∀ us : List (Hdr × Page), (∀ u ∈ us, rec u.1 u.2 = rec' u.1 u.2) →
      walkUnits ruleL c a d first fc rec us = walkUnits ruleL c a d first fc rec' us := by
  intro us
  induction us with
  | nil => intro _; rfl
  | cons u us ih =>
    intro h
    have ih' := ih (fun v hv => h v (by simp [hv]))
    simp only [walkUnits]
    rw [h u (by simp), ih']

/-- **The two layers agree.**  On a page that passes the page test of v2.1 the walk of v2.0
and the walk of v2.1 return the same result, failure included. -/
theorem obProc20_eq (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) :
    ∀ (fuel : Nat) (h : Hdr) (pg : Page), pg.faCheck c = true →
      obProc20 ruleL μ d c fuel h pg = obProc ruleL μ d c fuel h pg := by
  intro fuel
  induction fuel with
  | zero => intro h pg _; rfl
  | succ n ih =>
    intro h pg hf
    cases pg with
    | rule pid e tg cond obs => rfl
    | split pid a inner => rfl
    | policy pid a ord rc tg obs slots =>
      simp only [obProc20, obProc]
      by_cases hop : c.o pid = true
      · have hf' : (a != .FA || ord) = true ∧ Slots.faCheck c slots = true := by
          simpa [Page.faCheck, hop] using hf
        have hfirst : (μ != .all || ord || a == .FA) = (μ != .all || ord) := by
          by_cases ha : a = .FA
          · subst ha
            have hord : ord = true := by simpa using hf'.1
            simp [hord]
          · have hb : (a == Alg.FA) = false := by simpa using ha
            simp [hb]
        rw [hfirst, walkUnits_congr ruleL c a d _ _ (obProc20 ruleL μ d c n) (obProc ruleL μ d c n)
          (Slots.units c slots) (fun u hu => ih u.1 u.2 (Slots.units_faCheck c slots hf'.2 u hu))]
      · simp [Page.pid, hop]

theorem Index.obligations20_eq (ix : Index) (c : Cfg) (hpage : ix.pageCheck21 c = true)
    (ruleL : Bool) (μ : ObMode) (d : Eff) :
    ix.obligations20 ruleL μ d c = ix.obligations ruleL μ d c :=
  obProc20_eq ruleL μ d c _ _ _ hpage

/-! ## Theorems 7 and 7′ under WIRE v2.1 -/

/-- **Theorem 7 under WIRE v2.1.**  Let C be a cut with V(C) = {d}, d ∈ {P, D}.  If the
obligation test returns L, then on every request that agrees with the known keys the
decision is d and W_μ(root) = L, for μ ∈ {first, all, fc} — with no hypothesis on the
`ordered` flag of any page.  Moreover, where the page test passes, the walk of v2.0 returns
the same L: the patch changes nothing on a store that passes it. -/
theorem theorem7_v21 (ix : Index) (hr : ix.ObReady) (c : Cfg) (hn : c.naive = false) (d : Eff)
    (hacc : ix.accepts c d.toV) (μ : ObMode) (L : List Inst)
    (hproc : ix.obligations false μ d c = some L) (ρ : Req) (hag : Agrees c.K ρ) :
    ix.value ρ = d.toV ∧ ix.root.W ρ μ d = L ∧
      (ix.pageCheck21 c = true → ix.obligations20 false μ d c = some L) :=
  ⟨(theorem7 ix hr c hn d hacc μ L hproc ρ hag).1, (theorem7 ix hr c hn d hacc μ L hproc ρ hag).2,
   fun hpage => by rw [Index.obligations20_eq ix c hpage]; exact hproc⟩

/-- **Theorem 7′ under WIRE v2.1** (rule L): as `theorem7_v21`, for the walk with the
suffix look-ahead of U3. -/
theorem theorem7'_v21 (ix : Index) (hr : ix.ObReady) (c : Cfg) (hn : c.naive = false) (d : Eff)
    (hacc : ix.accepts c d.toV) (μ : ObMode) (L : List Inst)
    (hproc : ix.obligations true μ d c = some L) (ρ : Req) (hag : Agrees c.K ρ) :
    ix.value ρ = d.toV ∧ ix.root.W ρ μ d = L ∧
      (ix.pageCheck21 c = true → ix.obligations20 true μ d c = some L) :=
  ⟨(theorem7' ix hr c hn d hacc μ L hproc ρ hag).1, (theorem7' ix hr c hn d hacc μ L hproc ρ hag).2,
   fun hpage => by rw [Index.obligations20_eq ix c hpage]; exact hproc⟩

/-- **Layer 1 alone is enough.**  A verifier that keeps the walk of v2.0 and adds the page
test is sound as well, with or without rule L. -/
theorem theorem7_v21_page_test (ix : Index) (hr : ix.ObReady) (c : Cfg) (hn : c.naive = false)
    (d : Eff) (hacc : ix.accepts c d.toV) (hpage : ix.pageCheck21 c = true) (ruleL : Bool)
    (μ : ObMode) (L : List Inst) (hproc : ix.obligations20 ruleL μ d c = some L) (ρ : Req)
    (hag : Agrees c.K ρ) : ix.value ρ = d.toV ∧ ix.root.W ρ μ d = L := by
  rw [Index.obligations20_eq ix c hpage] at hproc
  exact ⟨certificate_sound ix hr.valid c hn ρ hag d.toV hacc,
    theorem7_sound ix hr c hn d hacc ruleL μ L hproc ρ hag⟩

/-- **No regression.**  On a store whose first-applicable pages all carry the flag, every
cut passes the page test, the two walks return the same result, and W_μ is the same under
both readings: an honest certificate of v2.0 is a certificate of v2.1 with the same list. -/
theorem v21_no_regression (ix : Index) (hfa : ix.root.FAOrd) (c : Cfg) (ruleL : Bool) (μ : ObMode)
    (d : Eff) :
    ix.pageCheck21 c = true ∧ ix.obligations ruleL μ d c = ix.obligations20 ruleL μ d c ∧
      ∀ ρ, ix.root.W ρ μ d = ix.root.W20 ρ μ d :=
  ⟨Page.faCheck_of_faOrd c ix.root hfa,
   (Index.obligations20_eq ix c (Page.faCheck_of_faOrd c ix.root hfa) ruleL μ d).symm,
   fun ρ => (Page.W20_eq ρ μ d ix.root hfa).symm⟩

/-- **Theorem 7 of U5 (WIRE v2.0), as a corollary.**  On a store whose first-applicable
pages carry the flag, the walk of v2.0 is sound for the reading of v2.0. -/
theorem theorem7_v20 (ix : Index) (hr : ix.ObReady) (hfa : ix.root.FAOrd) (c : Cfg)
    (hn : c.naive = false) (d : Eff) (hacc : ix.accepts c d.toV) (ruleL : Bool) (μ : ObMode)
    (L : List Inst) (hproc : ix.obligations20 ruleL μ d c = some L) (ρ : Req) (hag : Agrees c.K ρ) :
    ix.value ρ = d.toV ∧ ix.root.W20 ρ μ d = L := by
  have h := theorem7_v21_page_test ix hr c hn d hacc (Page.faCheck_of_faOrd c ix.root hfa) ruleL μ L
    hproc ρ hag
  exact ⟨h.1, by rw [Page.W20_eq ρ μ d ix.root hfa]; exact h.2⟩

/-! ## The gap of WIRE v2.0

`FAExploit.tree false` is first-applicable[R1: Deny + obligation, R2: Permit, R3: Deny +
obligation, split[R4: Permit, R5: Deny + obligation]] WITHOUT the `ordered` flag.  The cut
opens the vertex and its first three rules and leaves the split page sealed.  The header of
the split page is {P} (R4 applies first) with the hasOb bit for Deny set (R5).

  V(C) = {D}                                    the decision is certified, correctly;
  v2.0 walk, semantics `all`                    returns the obligations of R1 and R3: the
                                                sealed page "cannot contribute", its state
                                                being P — but a first-applicable fold hides
                                                R5 behind R4;
  W_all as v2.0 reads the page (no stop)        R1, R3 and R5: three instances;
  W_all of the policy (first-applicable stops)  R1 alone: one instance.

The list of two instances is neither.  Under v2.1 the page test rejects the page, and the
walk on its own returns R1. -/

namespace FAExploit

/-- An obligation on Deny without assignments. -/
def ob : ObExpr := { advice := false, oid := "ob", eff := .D, assigns := [] }

/-- The five-rule first-applicable policy, the last two rules on a split page. -/
def tree (ord : Bool) : Page :=
  .policy 0 .FA ord true .tt []
    (.cons default (.rule 1 .D .tt none [ob])
    (.cons default (.rule 2 .P .tt none [])
    (.cons default (.rule 3 .D .tt none [ob])
    (.cons default (.split 4 .FA
        (.cons default (.rule 5 .P .tt none [])
        (.cons default (.rule 6 .D .tt none [ob]) .nil))) .nil))))

/-- The vertex and its first three rules are open; the split page is sealed. -/
def cut : Cfg := { K := noKnowledge, o := fun pid => decide (pid ≤ 3), naive := false }

theorem skel (ord : Bool) : (tree ord).Skel :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, rfl,
    ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩

theorem skelOb (ord : Bool) : (tree ord).SkelOb :=
  ⟨fun _ => rfl, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩

/-- The index of the store without the flag meets every hypothesis of Theorem 7. -/
theorem ready : (Index.build .ii (tree false)).ObReady :=
  Index.build_obReady (by decide) _ (skel false) rfl (skelOb false)

/-- The cut certifies Deny. -/
theorem V : (Index.build .ii (tree false)).V cut = [.v .D] := by decide

theorem accepts : (Index.build .ii (tree false)).accepts cut .D := by
  unfold Index.accepts
  rw [V]
  exact fun _ => Iff.rfl

/-- The walk of v2.0 under `all` returns two instances. -/
theorem walk20 :
    ((Index.build .ii (tree false)).obligations20 false .all .D cut).map List.length = some 2 := by
  decide

/-- So does the walk of v2.0 with rule L. -/
theorem walk20L :
    ((Index.build .ii (tree false)).obligations20 true .all .D cut).map List.length = some 2 := by
  decide

/-- W_all as v2.0 reads the page has three instances, on every request. -/
theorem w20 (ρ : Req) : ((Index.build .ii (tree false)).root.W20 ρ .all .D).length = 3 := rfl

/-- W_all of the first-applicable policy has one instance, on every request. -/
theorem w21 (ρ : Req) : ((Index.build .ii (tree false)).root.W ρ .all .D).length = 1 := rfl

/-- Layer 1: the page test of v2.1 rejects the cut. -/
theorem pageTest : (Index.build .ii (tree false)).pageCheck21 cut = false := by decide

/-- Layer 2: the walk of v2.1 returns one instance. -/
theorem walk21 :
    ((Index.build .ii (tree false)).obligations false .all .D cut).map List.length = some 1 := by
  decide

/-- With the flag, as the compiler writes the page, the walk of v2.0 returns one instance
as well. -/
theorem walk20_flag :
    ((Index.build .ii (tree true)).obligations20 false .all .D cut).map List.length = some 1 := by
  decide

end FAExploit

/-- **Theorem 7 of WIRE v2.0 needs the flag.**  There is a compiled index that meets every
hypothesis of Theorem 7 but the `ordered` flag on a first-applicable page, and a cut that
certifies Deny, on which the obligation walk of v2.0 under the semantics `all` returns a
list L that is wrong for every request and under both readings of the page: L has two
instances, W_all as v2.0 reads the page has three, W_all of the policy has one.  Under
v2.1 the page test rejects the cut, and the walk returns exactly W_all of the policy. -/
theorem theorem7_v20_needs_ordered_FA :
    ∃ (root : Page) (c : Cfg), root.Skel ∧ root.isSplit = false ∧ root.SkelOb ∧ c.naive = false ∧
      (Index.build .ii root).ObReady ∧ (Index.build .ii root).accepts c .D ∧
      (∃ L, (Index.build .ii root).obligations20 false .all .D c = some L ∧ L.length = 2 ∧
        ∀ ρ, Agrees c.K ρ → (Index.build .ii root).root.W20 ρ .all .D ≠ L ∧
          (Index.build .ii root).root.W ρ .all .D ≠ L) ∧
      (Index.build .ii root).pageCheck21 c = false ∧
      (∃ L', (Index.build .ii root).obligations false .all .D c = some L' ∧
        ∀ ρ, Agrees c.K ρ → (Index.build .ii root).root.W ρ .all .D = L') := by
  refine ⟨FAExploit.tree false, FAExploit.cut, FAExploit.skel false, rfl, FAExploit.skelOb false, rfl,
    FAExploit.ready, FAExploit.accepts, ?_, FAExploit.pageTest, ?_⟩
  · cases h : (Index.build .ii (FAExploit.tree false)).obligations20 false .all .D FAExploit.cut with
    | none =>
      have := FAExploit.walk20
      rw [h] at this
      cases this
    | some L =>
      have hlen : L.length = 2 := by
        have := FAExploit.walk20
        rw [h] at this
        simpa using this
      refine ⟨L, rfl, hlen, fun ρ _ => ⟨?_, ?_⟩⟩
      · intro e
        have := FAExploit.w20 ρ
        rw [e, hlen] at this
        cases this
      · intro e
        have := FAExploit.w21 ρ
        rw [e, hlen] at this
        cases this
  · cases h : (Index.build .ii (FAExploit.tree false)).obligations false .all .D FAExploit.cut with
    | none =>
      have := FAExploit.walk21
      rw [h] at this
      cases this
    | some L' =>
      exact ⟨L', rfl, fun ρ hag =>
        (theorem7 _ FAExploit.ready FAExploit.cut rfl .D FAExploit.accepts .all L' h ρ hag).2⟩

end CertHier
