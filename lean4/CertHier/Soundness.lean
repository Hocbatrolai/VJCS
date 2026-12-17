/-
  CertHier.Soundness — Theorem 1 (two-step cut soundness) and Proposition 8 (monotonicity
  and greedy inclusion-minimality), for every index with valid headers (U1, Section 3).

      ⟦root⟧(r) ∈ E(C) ⊆ V(C)          for every request r and every cut C for r.

  The proof is one antitonicity theorem (more knowledge and more opened pages give a
  smaller header set at every slot) and one exactness theorem (with every key known and
  every page open the header set is the singleton of the standard contribution).  Split
  pages are ordinary vertices of the induction; (F1) enters through `foldSt`.
-/
import CertHier.Index

namespace CertHier

/-! ## Folds of sets -/

/-- Pointwise inclusion of two lists of sets. -/
inductive SubL : List (List St) → List (List St) → Prop
  | nil : SubL [] []
  | cons {A B : List St} {As Bs : List (List St)} : A ⊆ B → SubL As Bs → SubL (A :: As) (B :: Bs)

theorem foldl_prod_mono (a : Alg) {As Bs : List (List St)} (h : SubL As Bs) {X Y : List St}
    (hXY : X ⊆ Y) : As.foldl (prod2 (op a)) X ⊆ Bs.foldl (prod2 (op a)) Y := by
  induction h generalizing X Y with
  | nil => exact hXY
  | cons hAB _ ih => exact ih (prod2_mono hXY hAB)

/-- The abstract fold is monotone in every slot set. -/
theorem foldSets_mono (a : Alg) {As Bs : List (List St)} (h : SubL As Bs) :
    foldSets a As ⊆ foldSets a Bs :=
  foldl_prod_mono a h (fun _ h => h)

/-- A list of sets that are the singletons of a list of states. -/
inductive SingL : List (List St) → List St → Prop
  | nil : SingL [] []
  | cons {A : List St} {x : St} {As : List (List St)} {xs : List St} :
      SetEq A [x] → SingL As xs → SingL (A :: As) (x :: xs)

theorem foldl_prod_single (a : Alg) {As : List (List St)} {xs : List St} (h : SingL As xs)
    {X : List St} {x : St} (hX : SetEq X [x]) :
    SetEq (As.foldl (prod2 (op a)) X) [xs.foldl (op a) x] := by
  induction h generalizing X x with
  | nil => exact hX
  | cons hA _ ih => exact ih (prod2_single hX hA)

/-- The abstract fold of singletons is the singleton of the fold. -/
theorem foldSets_single (a : Alg) {As : List (List St)} {xs : List St} (h : SingL As xs) :
    SetEq (foldSets a As) [foldSt a xs] :=
  foldl_prod_single a h (SetEq.refl _)

/-! ## The order on cuts -/

/-- `c ≤ c'`: c' knows more keys and has more pages opened (both under the sound header
rule). -/
structure Cfg.le (c c' : Cfg) : Prop where
  K : c.K.le c'.K
  o : ∀ i, c.o i = true → c'.o i = true
  n : c.naive = false
  n' : c'.naive = false

theorem Cfg.le_refl (c : Cfg) (h : c.naive = false) : c.le c :=
  ⟨Known.le_refl _, fun _ h => h, h, h⟩

/-- Every key read and every page opened. -/
def Cfg.fullOpen (ρ : Req) : Cfg := { K := full ρ, o := fun _ => true, naive := false }

theorem Cfg.le_fullOpen (c : Cfg) (hn : c.naive = false) {ρ : Req} (h : Agrees c.K ρ) :
    c.le (Cfg.fullOpen ρ) :=
  ⟨h, fun _ _ => rfl, hn, rfl⟩

theorem Cfg.le_withReq (c : Cfg) (hn : c.naive = false) {ρ : Req} (h : Agrees c.K ρ) :
    c.le (c.withReq ρ) :=
  ⟨h, fun _ h => h, hn, hn⟩

/-! ## The four cases of a header set -/

/-- Rules (H1)–(H4) under the sound header rule, as a case distinction. -/
theorem headerSet_cases (c : Cfg) (hn : c.naive = false) (p : Option Alg) (h : Hdr) (opened : Bool)
    (contrib : Unit → List St) :
    (violated c.K h.own = true ∧ headerSet c p h opened contrib = [unitP p]) ∨
    (violated c.K h.own = false ∧ opened = false ∧ h.lift ≠ [] ∧ violated c.K h.lift = true ∧
        headerSet c p h opened contrib = h.lmask) ∨
    (violated c.K h.own = false ∧ opened = false ∧ ¬(h.lift ≠ [] ∧ violated c.K h.lift = true) ∧
        headerSet c p h opened contrib = h.mask) ∨
    (violated c.K h.own = false ∧ opened = true ∧ headerSet c p h opened contrib = contrib ()) := by
  unfold headerSet
  cases ho : violated c.K h.own
  · cases hop : opened
    · cases hl : violated c.K h.lift
      · right; right; left
        simp [hn]
      · by_cases hne : h.lift = []
        · right; right; left
          simp [hn, hne]
        · right; left
          simp [hn, hne]
    · right; right; right
      simp [hn]
  · left; simp

/-! ## Antitonicity -/

/-- One slot: if the opened page can only shrink, so can the header set. -/
theorem slotSet_mono {c c' : Cfg} (hle : c.le c') {p : Option Alg} {h : Hdr} {ch : Page}
    (hv : SlotValid p h ch) (ih : Page.contrib c' p ch ⊆ Page.contrib c p ch) :
    slotSet c' p h ch ⊆ slotSet c p h ch := by
  unfold slotSet
  rcases headerSet_cases c' hle.n' p h (c'.o ch.pid) (fun _ => Page.contrib c' p ch) with
    ⟨ho', e'⟩ | ⟨ho', hop', hne', hl', e'⟩ | ⟨ho', hop', hnl', e'⟩ | ⟨ho', hop', e'⟩ <;>
  rcases headerSet_cases c hle.n p h (c.o ch.pid) (fun _ => Page.contrib c p ch) with
    ⟨ho, e⟩ | ⟨ho, hop, hne, hl, e⟩ | ⟨ho, hop, hnl, e⟩ | ⟨ho, hop, e⟩ <;>
  rw [e', e]
  -- new: own violated
  · exact fun _ hx => hx
  · intro x hx
    have hu := hv.own c' hle.n' ho'
    simp at hx; subst hx
    exact hv.lift c' hle.n' (violated_mono hle.K hl) hu
  · intro x hx
    simp at hx; subst hx
    exact hv.mask c' hle.n' (hv.own c' hle.n' ho')
  · intro x hx
    simp at hx; subst hx
    exact ih (hv.own c' hle.n' ho')
  -- new: sealed, lifted constraint violated
  · rw [violated_mono hle.K ho] at ho'; cases ho'
  · exact fun _ hx => hx
  · exact hv.lsub hne'
  · rw [hle.o _ hop] at hop'; cases hop'
  -- new: sealed, mask
  · rw [violated_mono hle.K ho] at ho'; cases ho'
  · exact absurd ⟨hne, violated_mono hle.K hl⟩ hnl'
  · exact fun _ hx => hx
  · rw [hle.o _ hop] at hop'; cases hop'
  -- new: opened
  · rw [violated_mono hle.K ho] at ho'; cases ho'
  · exact hv.lift c' hle.n' (violated_mono hle.K hl)
  · exact hv.mask c' hle.n'
  · exact ih

theorem ruleVT_mono {K K' : Known} (h : K.le K') (e : Eff) (cond : Option Fm) (obs : List ObExpr) :
    ruleVT K' e cond obs ⊆ ruleVT K e cond obs := by
  unfold ruleVT
  apply f5Set_mono h
  cases cond with
  | none => exact fun _ hx => hx
  | some f => exact img_mono (Fm.aset_mono f h)

theorem contribOf_mono (p : Option Alg) {A B : List (T3 × V6)} (h : A ⊆ B) :
    contribOf p A ⊆ contribOf p B := img_mono h

theorem pairsOf_mono (r : Option Eff) {A A' : List T3} {B B' : List V6} (hA : A ⊆ A') (hB : B ⊆ B') :
    pairsOf r A B ⊆ pairsOf r A' B' := prod2_mono hA hB

mutual
/-- **Antitonicity of the abstract evaluation** (the engine of Theorem 1 and
Proposition 8): on a valid page, reading keys and opening pages only shrinks the
contribution set. -/
theorem Page.contrib_mono {c c' : Cfg} (hle : c.le c') (p : Option Alg) :
    (pg : Page) → pg.Valid → Page.contrib c' p pg ⊆ Page.contrib c p pg
  | .rule _ e tg cond obs, _ => by
      simp only [Page.contrib]
      exact contribOf_mono p (pairsOf_mono _ (Fm.aset_mono tg hle.K) (ruleVT_mono hle.K e cond obs))
  | .policy _ a _ _ tg obs slots, hv => by
      simp only [Page.contrib]
      have hs := Slots.sets_mono hle a slots hv
      exact contribOf_mono p (pairsOf_mono _ (Fm.aset_mono tg hle.K)
        (f5Set_mono hle.K obs (img_mono (foldSets_mono a hs))))
  | .split _ a slots, hv => by
      simp only [Page.contrib]
      exact foldSets_mono a (Slots.sets_mono hle a slots hv)
theorem Slots.sets_mono {c c' : Cfg} (hle : c.le c') (a : Alg) :
    (ss : Slots) → ss.Valid a → SubL (Slots.sets c' a ss) (Slots.sets c a ss)
  | .nil, _ => SubL.nil
  | .cons h ch rest, hv => by
      rw [Slots.sets_cons, Slots.sets_cons]
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      exact SubL.cons (slotSet_mono hle hv'.1 (Page.contrib_mono hle (some a) ch hv'.2.2.1))
        (Slots.sets_mono hle a rest hv'.2.2.2)
end

/-! ## Exactness on the full cut -/

theorem f5Set_full_single (ρ : Req) (obs : List ObExpr) {vT : List V6} {v : V6}
    (h : SetEq vT [v]) : SetEq (f5Set (full ρ) obs vT) [f5On ρ obs v] := by
  intro x
  rw [mem_f5Set]
  simp only [f5Choices_full, List.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩; rw [h.mem_single hw]
  · rintro rfl; exact ⟨v, h.single_mem, rfl⟩

theorem ruleVT_full (ρ : Req) (e : Eff) (cond : Option Fm) (obs : List ObExpr) :
    SetEq (ruleVT (full ρ) e cond obs)
      [f5On ρ obs (match cond with
        | none => e.toV
        | some f => ruleValue .T (some (f.eval ρ)) e)] := by
  unfold ruleVT
  apply f5Set_full_single
  cases cond with
  | none => exact SetEq.refl _
  | some f => exact img_single (Fm.aset_full f ρ)

/-- One slot on the full cut: its header set is the singleton of the contribution of its
page. -/
theorem slotSet_full (ρ : Req) {p : Option Alg} {h : Hdr} {ch : Page} (hv : SlotValid p h ch)
    (ih : SetEq (Page.contrib (Cfg.fullOpen ρ) p ch) [ch.cst ρ p]) :
    SetEq (slotSet (Cfg.fullOpen ρ) p h ch) [ch.cst ρ p] := by
  unfold slotSet
  rcases headerSet_cases (Cfg.fullOpen ρ) rfl p h ((Cfg.fullOpen ρ).o ch.pid)
      (fun _ => Page.contrib (Cfg.fullOpen ρ) p ch) with
    ⟨ho, e⟩ | ⟨_, hop, _⟩ | ⟨_, hop, _⟩ | ⟨_, _, e⟩
  · rw [e]
    have hu := hv.own (Cfg.fullOpen ρ) rfl ho
    rw [ih.mem_single hu]
    exact SetEq.refl _
  · simp [Cfg.fullOpen] at hop
  · simp [Cfg.fullOpen] at hop
  · rw [e]; exact ih

mutual
/-- **Exactness on the full cut**: with every key known and every page open the abstract
evaluation returns the singleton of the standard contribution. -/
theorem Page.contrib_full (ρ : Req) (p : Option Alg) :
    (pg : Page) → pg.Valid → SetEq (Page.contrib (Cfg.fullOpen ρ) p pg) [pg.cst ρ p]
  | .rule _ e tg cond obs, _ => by
      simp only [Page.contrib, Page.cst, ruleVal]
      exact img_single (prod2_single (Fm.aset_full tg ρ) (ruleVT_full ρ e cond obs))
  | .policy _ a _ _ tg obs slots, hv => by
      simp only [Page.contrib, Page.cst, policyVal]
      have hs := Slots.sets_full ρ a slots hv
      exact img_single (prod2_single (Fm.aset_full tg ρ)
        (f5Set_full_single ρ obs (img_single (foldSets_single a hs))))
  | .split _ a slots, hv => by
      simp only [Page.contrib, Page.cst]
      exact foldSets_single a (Slots.sets_full ρ a slots hv)
theorem Slots.sets_full (ρ : Req) (a : Alg) :
    (ss : Slots) → ss.Valid a → SingL (Slots.sets (Cfg.fullOpen ρ) a ss) (Slots.csts ρ a ss)
  | .nil, _ => SingL.nil
  | .cons h ch rest, hv => by
      rw [Slots.sets_cons]
      simp only [Slots.csts]
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      exact SingL.cons (slotSet_full ρ hv'.1 (Page.contrib_full ρ (some a) ch hv'.2.2.1))
        (Slots.sets_full ρ a rest hv'.2.2.2)
end

/-! ## Theorem 1 -/

/-- The standard contribution of a page lies in its abstract contribution set on every cut
whose known keys agree with the request. -/
theorem Page.cst_mem_contrib (c : Cfg) (hn : c.naive = false) {ρ : Req} (hag : Agrees c.K ρ)
    (p : Option Alg) (pg : Page) (hv : pg.Valid) : pg.cst ρ p ∈ Page.contrib c p pg :=
  Page.contrib_mono (c.le_fullOpen hn hag) p pg hv (Page.contrib_full ρ p pg hv).single_mem

/-- Abstract contribution sets of valid pages are never empty. -/
theorem Page.contrib_nonempty (c : Cfg) (hn : c.naive = false) (p : Option Alg) (pg : Page)
    (hv : pg.Valid) : ∃ s, s ∈ Page.contrib c p pg :=
  ⟨_, Page.cst_mem_contrib c hn c.K.agrees_completion p pg hv⟩

/-- The standard contribution lies in the header set of the slot (cases (H1)–(H4)). -/
theorem cst_mem_slotSet (c : Cfg) (hn : c.naive = false) {ρ : Req} (hag : Agrees c.K ρ)
    {p : Option Alg} {h : Hdr} {ch : Page} (hs : SlotValid p h ch) (hv : ch.Valid) :
    ch.cst ρ p ∈ slotSet c p h ch :=
  slotSet_mono (c.le_fullOpen hn hag) hs (Page.contrib_mono (c.le_fullOpen hn hag) p ch hv)
    (slotSet_full ρ hs (Page.contrib_full ρ p ch hv)).single_mem

theorem Index.cst_root (ix : Index) (hv : ix.Valid) (ρ : Req) :
    ix.root.cst ρ none = .v (ix.value ρ) := by
  rw [Page.cst_eq ρ none ix.root hv.root]
  rfl

/-- **Proposition 8, first part (monotonicity).**  If C ⊆ C′ (more pages opened, more keys
read) then V(C′) ⊆ V(C). -/
theorem Index.V_mono (ix : Index) (hv : ix.Valid) {c c' : Cfg} (hle : c.le c') :
    ix.V c' ⊆ ix.V c :=
  slotSet_mono hle hv.slot (Page.contrib_mono hle none ix.root hv.pages)

/-- **Theorem 1 (soundness for every fold).**  For every request r and every cut C for r,
        ⟦root⟧(r) ∈ E(C) ⊆ V(C). -/
theorem theorem1 (ix : Index) (hv : ix.Valid) (c : Cfg) (hn : c.naive = false) (r : Req)
    (hr : Agrees c.K r) :
    ix.E c (.v (ix.value r)) ∧ (∀ x, ix.E c x → x ∈ ix.V c) := by
  constructor
  · refine ⟨r, hr, ?_⟩
    rw [← ix.cst_root hv r]
    exact cst_mem_slotSet (c.withReq r) hn (agrees_full r) hv.slot hv.pages
  · rintro x ⟨ρ, hρ, hx⟩
    exact ix.V_mono hv (c.le_withReq hn hρ) hx

/-- The standard value is among the abstract values of every cut for the request. -/
theorem Index.value_mem_V (ix : Index) (hv : ix.Valid) (c : Cfg) (hn : c.naive = false) (r : Req)
    (hr : Agrees c.K r) : .v (ix.value r) ∈ ix.V c :=
  let ⟨h1, h2⟩ := theorem1 ix hv c hn r hr
  h2 _ h1

/-- **Corollary of Theorem 1.**  A certificate accepted by the checker carries the
decision of the standard: V(C) = {d} implies ⟦root⟧(r) = d. -/
theorem certificate_sound (ix : Index) (hv : ix.Valid) (c : Cfg) (hn : c.naive = false) (r : Req)
    (hr : Agrees c.K r) (d : V6) (hacc : ix.accepts c d) : ix.value r = d := by
  have := hacc.mem_single (ix.value_mem_V hv c hn r hr)
  exact St.v.inj this

/-- The exact value set is contained in the abstract one, and an exactly decided cut is
decided by the standard value. -/
theorem E_decided (ix : Index) (hv : ix.Valid) (c : Cfg) (hn : c.naive = false) (r : Req)
    (hr : Agrees c.K r) (d : V6) (h : ∀ x, ix.E c x → x = .v d) : ix.value r = d :=
  St.v.inj (h _ (theorem1 ix hv c hn r hr).1)

/-! ## Proposition 8, second part: greedy deletion returns an inclusion-minimal certificate -/

section Greedy
variable {α : Type} [DecidableEq α]

/-- One pass of greedy deletion.  `kept` holds the elements already examined that could not
be deleted, `todo` the elements still to examine; the current cut is `kept ++ todo`. -/
def greedy (acc : List α → Bool) : List α → List α → List α
  | kept, [] => kept
  | kept, x :: todo =>
      if acc (kept ++ todo) then greedy acc kept todo else greedy acc (kept ++ [x]) todo

/-- The acceptance test is monotone: a superset of an accepted cut is accepted. -/
def MonoAcc (acc : List α → Bool) : Prop := ∀ A B : List α, A ⊆ B → acc A = true → acc B = true

theorem greedy_invariant (acc : List α → Bool) (hm : MonoAcc acc) :
    ∀ (todo kept : List α), acc (kept ++ todo) = true →
      (∀ y ∈ kept, acc ((kept ++ todo).filter (· ≠ y)) = false) →
      acc (greedy acc kept todo) = true ∧
      (∀ y ∈ greedy acc kept todo, acc ((greedy acc kept todo).filter (· ≠ y)) = false) ∧
      greedy acc kept todo ⊆ kept ++ todo := by
  intro todo
  induction todo with
  | nil =>
    intro kept hacc hmin
    simp only [greedy, List.append_nil] at *
    exact ⟨hacc, hmin, fun _ h => h⟩
  | cons x todo ih =>
    intro kept hacc hmin
    simp only [greedy]
    by_cases hdel : acc (kept ++ todo) = true
    · simp only [hdel, ite_true]
      have hsub : kept ++ todo ⊆ kept ++ x :: todo := by
        intro z hz; simp at hz ⊢; rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      obtain ⟨h1, h2, h3⟩ := ih kept hdel (by
        intro y hy
        cases hc : acc ((kept ++ todo).filter (· ≠ y)) with
        | false => rfl
        | true =>
          have hsub' : (kept ++ todo).filter (· ≠ y) ⊆ (kept ++ x :: todo).filter (· ≠ y) := by
            intro z hz
            simp only [List.mem_filter] at hz ⊢
            exact ⟨hsub hz.1, hz.2⟩
          have := hm _ _ hsub' hc
          rw [hmin y hy] at this; cases this)
      exact ⟨h1, h2, fun z hz => hsub (h3 hz)⟩
    · have hdel' : acc (kept ++ todo) = false := by simpa using hdel
      simp only [hdel', Bool.false_eq_true, ite_false]
      have heq : (kept ++ [x]) ++ todo = kept ++ x :: todo := by simp
      obtain ⟨h1, h2, h3⟩ := ih (kept ++ [x]) (by rw [heq]; exact hacc) (by
        intro y hy
        rw [heq]
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact hmin y hy
        · subst hy
          cases hc : acc ((kept ++ y :: todo).filter (· ≠ y)) with
          | false => rfl
          | true =>
            have hsub' : (kept ++ y :: todo).filter (· ≠ y) ⊆ kept ++ todo := by
              intro z hz
              simp only [List.mem_filter, List.mem_append, List.mem_cons, decide_eq_true_eq] at hz
              simp only [List.mem_append]
              rcases hz with ⟨h | h | h, hne⟩
              · exact Or.inl h
              · exact absurd h hne
              · exact Or.inr h
            have := hm _ _ hsub' hc
            rw [hdel'] at this; cases this)
      exact ⟨h1, h2, fun z hz => by rw [← heq]; exact h3 hz⟩

/-- **Greedy minimality (abstract form).**  For a monotone acceptance test, one pass of
greedy deletion over an accepted cut, in any order, returns an accepted cut from which no
single element can be removed — and therefore no accepted proper sub-cut exists. -/
theorem greedy_minimal (acc : List α → Bool) (hm : MonoAcc acc) (xs : List α)
    (hacc : acc xs = true) :
    acc (greedy acc [] xs) = true ∧ greedy acc [] xs ⊆ xs ∧
    (∀ B : List α, B ⊆ greedy acc [] xs → acc B = true → greedy acc [] xs ⊆ B) := by
  obtain ⟨h1, h2, h3⟩ := greedy_invariant acc hm xs [] (by simpa using hacc) (by simp)
  refine ⟨h1, by simpa using h3, ?_⟩
  intro B hB hBacc y hy
  cases hyB : decide (y ∈ B) with
  | true => simpa using hyB
  | false =>
    exfalso
    have hyB' : y ∉ B := by simpa using hyB
    have hsub : B ⊆ (greedy acc [] xs).filter (· ≠ y) := by
      intro z hz
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hB hz, fun h => hyB' (h ▸ hz)⟩
    have := hm _ _ hsub hBacc
    rw [h2 y hy] at this; cases this

end Greedy

/-! ### Instance: certificates as lists of opened pages and read keys -/

/-- An element of a certificate: an opened index page or a read support key. -/
inductive CutElem | page (pid : Nat) | key (k : Key)
  deriving DecidableEq, Repr

/-- The cut described by a list of elements, for the request r with attributes ξ. -/
def cutOf (r : Req) (xi : List Key) (L : List CutElem) : Cfg where
  K := fun k => if k ∈ xi ∨ CutElem.key k ∈ L then some (r k) else none
  o := fun i => decide (CutElem.page i ∈ L)
  naive := false

theorem cutOf_agrees (r : Req) (xi : List Key) (L : List CutElem) : Agrees (cutOf r xi L).K r := by
  intro k b h
  simp only [cutOf] at h
  split at h
  · simpa [full] using h
  · cases h

theorem cutOf_mono (r : Req) (xi : List Key) {L L' : List CutElem} (h : L ⊆ L') :
    (cutOf r xi L).le (cutOf r xi L') := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro k b hk
    simp only [cutOf] at hk ⊢
    split at hk
    · rename_i hc
      have : k ∈ xi ∨ CutElem.key k ∈ L' := hc.elim Or.inl (fun h' => Or.inr (h h'))
      simpa [this] using hk
    · cases hk
  · intro i hi
    simp only [cutOf, decide_eq_true_eq] at hi ⊢
    exact h hi

/-- Decidable form of V(C) = {d}. -/
def acceptsB (ix : Index) (c : Cfg) (d : V6) : Bool :=
  (ix.V c).all (· == St.v d) && (ix.V c).contains (St.v d)

theorem acceptsB_iff (ix : Index) (c : Cfg) (d : V6) : acceptsB ix c d = true ↔ ix.accepts c d := by
  unfold acceptsB Index.accepts
  rw [setEq_singleton]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩

/-- The stopping test V(C) = {d} is monotone in the cut. -/
theorem accepts_mono (ix : Index) (hv : ix.Valid) (r : Req) (xi : List Key) (d : V6) :
    MonoAcc (fun L => acceptsB ix (cutOf r xi L) d) := by
  intro A B hAB hA
  rw [acceptsB_iff] at hA ⊢
  rw [Index.accepts, setEq_singleton] at hA ⊢
  have hmono := ix.V_mono hv (cutOf_mono r xi hAB)
  have hd : ix.value r = d :=
    certificate_sound ix hv (cutOf r xi A) rfl r (cutOf_agrees r xi A) d
      (by rw [Index.accepts, setEq_singleton]; exact hA)
  refine ⟨?_, fun x hx => hA.2 x (hmono hx)⟩
  rw [← hd]
  exact ix.value_mem_V hv (cutOf r xi B) rfl r (cutOf_agrees r xi B)

/-- **Proposition 8, second part (CERT\*).**  One pass of greedy deletion over a
certificate (in any order of its pages and keys; the reference prover goes from the
deepest page upwards) returns a certificate that is inclusion-minimal: it is accepted, it
is contained in the original one, and every accepted sub-list contains all of it. -/
theorem certStar_minimal (ix : Index) (hv : ix.Valid) (r : Req) (xi : List Key) (d : V6)
    (L : List CutElem) (hL : ix.accepts (cutOf r xi L) d) :
    let L' := greedy (fun L => acceptsB ix (cutOf r xi L) d) [] L
    ix.accepts (cutOf r xi L') d ∧ L' ⊆ L ∧
    (∀ B : List CutElem, B ⊆ L' → ix.accepts (cutOf r xi B) d → L' ⊆ B) := by
  intro L'
  obtain ⟨h1, h2, h3⟩ := greedy_minimal (fun L => acceptsB ix (cutOf r xi L) d)
    (accepts_mono ix hv r xi d) L ((acceptsB_iff _ _ _).2 hL)
  exact ⟨(acceptsB_iff _ _ _).1 h1, h2, fun B hB hacc => h3 B hB ((acceptsB_iff _ _ _).2 hacc)⟩

end CertHier
