/-
  CertHier.Header — the headers the compiler builds, and why they are valid
  (U1, Sections 1.4 and 2): Lemma 2 (own constraints), Lemma 3 (header invariants),
  Lemma 5 (NA-strictness and the lifting of constraints), Corollary 5.1 (the trap),
  the permissions-boundary counterexample of U2, and Proposition 5.2.

  `HdrCanon m p h ch` says that the header `h` of a slot is the one Section 1.4 prescribes
  for the page `ch` under the parent fold `p` in header mode `m`.  The main theorem,
  `Page.canon_valid`, shows that canonical headers in modes (i) and (ii) are valid in the
  sense of `CertHier.Index`, which is all that Theorem 1 asks.
-/
import CertHier.Soundness

namespace CertHier

/-! ## Con_own: the constraints of a target -/

/-- An equality match on one key against a constant. -/
def Atom.isEqMatch (a : Atom) : Bool := a.kind == .match && a.fn == .eq

/-- Is the formula an n-ary conjunction of the page format (a left fold from `tt`)? -/
def Fm.isAndSpine : Fm → Bool
  | .tt => true
  | .and f _ => f.isAndSpine
  | _ => false

/-- The parts of an n-ary conjunction, in order. -/
def Fm.andParts : Fm → List Fm
  | .and f g => f.andParts ++ [g]
  | _ => []

/-- The conjuncts of a formula: the parts of an n-ary conjunction, or the formula itself.
Only one level is opened, as in `target_constraints` of the compiler. -/
def Fm.conjuncts (f : Fm) : List Fm := if f.isAndSpine then f.andParts else [f]

/-- Is the formula an n-ary disjunction (a left fold from `ff`)? -/
def Fm.isOrSpine : Fm → Bool
  | .ff => true
  | .or f _ => f.isOrSpine
  | _ => false

def Fm.orParts : Fm → List Fm
  | .or f g => f.orParts ++ [g]
  | _ => []

/-- The disjuncts of a formula: the parts of an n-ary disjunction, or the formula itself. -/
def Fm.disjuncts (f : Fm) : List Fm := if f.isOrSpine then f.orParts else [f]

/-- The constants of the equality matches on key k among a list of terms. -/
def eqConsts (k : Key) (terms : List Fm) : List Val :=
  terms.filterMap fun t => match t with
    | .atom a => if a.isEqMatch && a.k0 == k then a.consts.head? else none
    | _ => none

/-- The keys that have an equality match among a list of terms. -/
def eqKeys (terms : List Fm) : List Key :=
  terms.filterMap fun t => match t with
    | .atom a => if a.isEqMatch && a.consts.head?.isSome then some a.k0 else none
    | _ => none

/-- The constraints of one conjunct: a key that has an equality match in every disjunct,
with the set of the matched constants. -/
def conOfConjunct (c : Fm) : List Con :=
  match c.disjuncts.map Fm.conjuncts with
  | [] => []
  | d0 :: ds =>
    ((dedup (eqKeys d0)).filter fun k => (d0 :: ds).all fun d => !(eqConsts k d).isEmpty).map
      fun k => { key := k, vals := dedup ((d0 :: ds).flatMap (eqConsts k)) }

/-- Con_own(v): the constraints read off the target of a rule or policy. -/
def conOwn (target : Fm) : List Con := target.conjuncts.flatMap conOfConjunct

theorem prod2_F_left {B : List T3} {A : List T3} (hA : SetEq A [.F]) (hB : ∃ t, t ∈ B) :
    SetEq (prod2 and3 A B) [.F] := by
  intro z
  simp only [mem_prod2, List.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, _, rfl⟩
    rw [hA.mem_single ha]; cases b <;> rfl
  · rintro rfl
    obtain ⟨t, ht⟩ := hB
    exact ⟨.F, hA.single_mem, t, ht, by cases t <;> rfl⟩

theorem prod2_F_right {B : List T3} {A : List T3} (hB : SetEq B [.F]) (hA : ∃ t, t ∈ A) :
    SetEq (prod2 and3 A B) [.F] := by
  intro z
  simp only [mem_prod2, List.mem_singleton]
  constructor
  · rintro ⟨a, _, b, hb, rfl⟩
    rw [hB.mem_single hb]; cases a <;> rfl
  · rintro rfl
    obtain ⟨t, ht⟩ := hA
    exact ⟨t, ht, .F, hB.single_mem, by cases t <;> rfl⟩

theorem Fm.aset_F_of_andPart (K : Known) (f : Fm) (hs : f.isAndSpine = true) :
    (∃ c ∈ f.andParts, SetEq (c.aset K) [.F]) → SetEq (f.aset K) [.F] := by
  induction f with
  | tt => rintro ⟨c, hc, _⟩; simp [Fm.andParts] at hc
  | ff => simp [Fm.isAndSpine] at hs
  | atom a => simp [Fm.isAndSpine] at hs
  | not f _ => simp [Fm.isAndSpine] at hs
  | or f g _ _ => simp [Fm.isAndSpine] at hs
  | and f g ihf _ =>
    rintro ⟨c, hc, h⟩
    simp only [Fm.andParts, List.mem_append, List.mem_singleton] at hc
    simp only [Fm.aset]
    rcases hc with hc | hc
    · exact prod2_F_left (ihf (by simpa [Fm.isAndSpine] using hs) ⟨c, hc, h⟩) (g.aset_nonempty K)
    · subst hc; exact prod2_F_right h (f.aset_nonempty K)

/-- A conjunction with a conjunct that is certainly false is certainly false. -/
theorem Fm.aset_F_of_conjunct (K : Known) (f : Fm) :
    (∃ c ∈ f.conjuncts, SetEq (c.aset K) [.F]) → SetEq (f.aset K) [.F] := by
  unfold Fm.conjuncts
  by_cases hs : f.isAndSpine = true
  · simp only [hs, ite_true]; exact Fm.aset_F_of_andPart K f hs
  · simp only [hs, Bool.false_eq_true, ite_false]
    rintro ⟨c, hc, h⟩
    simp only [List.mem_singleton] at hc
    subst hc; exact h

theorem Fm.aset_F_of_orParts (K : Known) (f : Fm) (hs : f.isOrSpine = true) :
    (∀ d ∈ f.orParts, SetEq (d.aset K) [.F]) → SetEq (f.aset K) [.F] := by
  induction f with
  | ff => intro _; exact SetEq.refl _
  | tt => simp [Fm.isOrSpine] at hs
  | atom a => simp [Fm.isOrSpine] at hs
  | not f _ => simp [Fm.isOrSpine] at hs
  | and f g _ _ => simp [Fm.isOrSpine] at hs
  | or f g ihf _ =>
    intro h
    simp only [Fm.orParts, List.mem_append, List.mem_singleton] at h
    simp only [Fm.aset]
    exact prod2_single (f := or3) (ihf (by simpa [Fm.isOrSpine] using hs) fun d hd => h d (Or.inl hd))
      (h g (Or.inr rfl))

/-- A disjunction whose disjuncts are all certainly false is certainly false. -/
theorem Fm.aset_F_of_disjuncts (K : Known) (f : Fm) :
    (∀ d ∈ f.disjuncts, SetEq (d.aset K) [.F]) → SetEq (f.aset K) [.F] := by
  unfold Fm.disjuncts
  by_cases hs : f.isOrSpine = true
  · simp only [hs, ite_true]; exact Fm.aset_F_of_orParts K f hs
  · simp only [hs, Bool.false_eq_true, ite_false]
    intro h; exact h f (by simp)

/-- An equality match is false on a known non-empty bag that misses its constant. -/
theorem Atom.eqMatch_false (a : Atom) (K : Known) (cst : Val) (b : Bag)
    (hm : a.isEqMatch = true) (hc : a.consts.head? = some cst) (hK : K a.k0 = some b)
    (hne : b.isEmpty = false) (hmiss : ∀ x ∈ b, Val.eqv cst x = false) :
    a.aset K = [.F] := by
  unfold Atom.isEqMatch at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  have htwo : a.two = false := by simp [Atom.two, hm.1]
  have hknown : a.known K = true := by simp [Atom.known, Atom.keys, htwo, hK]
  unfold Atom.aset
  simp only [hknown, ite_true]
  congr 1
  unfold Atom.eval Atom.evalB
  have hb : K.completion a.k0 = b := by simp [Known.completion, hK]
  simp only [hm.1, hb, hne, hc, hm.2, Fn.app]
  have : (b.any fun x => Val.eqv cst x) = false := by
    rw [List.any_eq_false]; intro x hx; simp [hmiss x hx]
  simp [this]

theorem mem_eqConsts {k : Key} {terms : List Fm} {cst : Val} (h : cst ∈ eqConsts k terms) :
    ∃ a, Fm.atom a ∈ terms ∧ a.isEqMatch = true ∧ a.k0 = k ∧ a.consts.head? = some cst := by
  unfold eqConsts at h
  rw [List.mem_filterMap] at h
  obtain ⟨t, ht, hx⟩ := h
  cases t with
  | atom a =>
    simp only at hx
    split at hx
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨a, ht, hcond.1, hcond.2, hx⟩
    · cases hx
  | tt => cases hx
  | ff => cases hx
  | not f => cases hx
  | and f g => cases hx
  | or f g => cases hx

theorem Con.violatedBy_iff {c : Con} {b : Bag} :
    c.violatedBy b = true ↔ (b.isEmpty = false ∧ ∀ x ∈ b, ∀ s ∈ c.vals, Val.eqv s x = false) := by
  unfold Con.violatedBy
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]

/-- **Lemma 2, abstract form.**  When the known bags violate a constraint of Con_own(τ),
the abstract value set of τ is {F}. -/
theorem conOwn_sound (K : Known) (f : Fm) (hv : violated K (conOwn f) = true) :
    SetEq (f.aset K) [.F] := by
  rw [violated_iff] at hv
  obtain ⟨con, hcon, b, hK, hb⟩ := hv
  unfold conOwn at hcon
  rw [List.mem_flatMap] at hcon
  obtain ⟨c, hc, hcon⟩ := hcon
  apply Fm.aset_F_of_conjunct K f
  refine ⟨c, hc, ?_⟩
  apply Fm.aset_F_of_disjuncts
  intro d hd
  unfold conOfConjunct at hcon
  have hdm : d.conjuncts ∈ c.disjuncts.map Fm.conjuncts := List.mem_map.2 ⟨d, hd, rfl⟩
  cases hds : c.disjuncts.map Fm.conjuncts with
  | nil => rw [hds] at hdm; cases hdm
  | cons d0 ds =>
    rw [hds] at hcon hdm
    simp only [List.mem_map, List.mem_filter] at hcon
    obtain ⟨k, ⟨_, hall⟩, rfl⟩ := hcon
    rw [List.all_eq_true] at hall
    have hne := hall _ hdm
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hne
    obtain ⟨cst, hcst⟩ := hne
    obtain ⟨a, hat, hm, hk0, hhead⟩ := mem_eqConsts hcst
    rw [Con.violatedBy_iff] at hb
    apply Fm.aset_F_of_conjunct K d
    refine ⟨.atom a, hat, ?_⟩
    simp only [Fm.aset]
    have hmem : cst ∈ dedup ((d0 :: ds).flatMap (eqConsts k)) := by
      rw [mem_dedup, List.mem_flatMap]; exact ⟨_, hdm, hcst⟩
    rw [Atom.eqMatch_false a K cst b hm hhead (by rw [hk0]; exact hK) hb.1
      (fun x hx => hb.2 x hx cst hmem)]
    exact SetEq.refl _

/-- **Lemma 2 (own constraints).**  If r violates a constraint of Con_own(τ) then τ(r) = F. -/
theorem lemma2_target (ρ : Req) (f : Fm) (hv : violated (full ρ) (conOwn f) = true) :
    f.eval ρ = .F := by
  have h1 := conOwn_sound (full ρ) f hv
  have h2 := Fm.aset_full f ρ
  exact h1.mem_single h2.single_mem

/-- **Lemma 2, for a rule.**  Its value is NA and it contributes the unit to any parent
fold. -/
theorem lemma2_rule (ρ : Req) (pid : Nat) (e : Eff) (tg : Fm) (cond : Option Fm) (obs : List ObExpr)
    (hv : violated (full ρ) (conOwn tg) = true) (p : Option Alg) :
    (Page.rule pid e tg cond obs).value ρ = .NA ∧
    (Page.rule pid e tg cond obs).cst ρ p = unitP p := by
  have ht := lemma2_target ρ tg hv
  constructor
  · simp [Page.value, Page.tv, ruleVal, ht, valGiven]
  · simp only [Page.cst, ruleVal, ht, valGiven]; exact gammaP_F_NA p

/-- **Lemma 2, for a policy or policy set.** -/
theorem lemma2_policy (ρ : Req) (pid : Nat) (a : Alg) (ord rc : Bool) (tg : Fm) (obs : List ObExpr)
    (slots : Slots) (hv : violated (full ρ) (conOwn tg) = true) (p : Option Alg) :
    (Page.policy pid a ord rc tg obs slots).value ρ = .NA ∧
    (Page.policy pid a ord rc tg obs slots).cst ρ p = unitP p := by
  have ht := lemma2_target ρ tg hv
  constructor
  · simp [Page.value, Page.tv, policyVal, ht, valGiven]
  · simp only [Page.cst, policyVal, ht, valGiven]; exact gammaP_F_NA p

/-! ## Merge

`Merge` keeps the keys constrained in every member and takes the union of one value set
per member (the smallest one when a member constrains a key twice, as
`_merge_children` does). -/

/-- The first value set of smallest size. -/
def smallest : List (List Val) → Option (List Val)
  | [] => none
  | s :: rest => match smallest rest with
    | none => some s
    | some t => if (dedup t).length < (dedup s).length then some t else some s

theorem smallest_mem : ∀ {l : List (List Val)} {s : List Val}, smallest l = some s → s ∈ l
  | [], _, h => by simp [smallest] at h
  | x :: rest, s, h => by
    simp only [smallest] at h
    cases hr : smallest rest with
    | none => simp [hr] at h; simp [h]
    | some t =>
      simp only [hr] at h
      split at h
      · simp at h; subst h; exact List.mem_cons_of_mem _ (smallest_mem hr)
      · simp at h; simp [h]

/-- The value set a member contributes for key k. -/
def pickCon (k : Key) (cons : List Con) : Option (List Val) :=
  smallest ((cons.filter (·.key == k)).map (·.vals))

theorem pickCon_mem {k : Key} {cons : List Con} {s : List Val} (h : pickCon k cons = some s) :
    ∃ c ∈ cons, c.key = k ∧ c.vals = s := by
  have := smallest_mem h
  rw [List.mem_map] at this
  obtain ⟨c, hc, rfl⟩ := this
  rw [List.mem_filter] at hc
  exact ⟨c, hc.1, by simpa using hc.2, rfl⟩

/-- Merge of the constraint lists of the members of a range. -/
def mergeCons (lists : List (List Con)) : List Con :=
  match lists with
  | [] => []
  | l0 :: ls =>
    ((dedup (l0.map (·.key))).filter fun k => (l0 :: ls).all fun l => (pickCon k l).isSome).map
      fun k => { key := k, vals := dedup ((l0 :: ls).flatMap fun l => (pickCon k l).getD []) }

/-- Every merged constraint dominates one constraint of every member. -/
theorem mergeCons_sub {lists : List (List Con)} {con : Con} (h : con ∈ mergeCons lists) :
    ∀ l ∈ lists, ∃ c ∈ l, c.key = con.key ∧ c.vals ⊆ con.vals := by
  cases lists with
  | nil => simp [mergeCons] at h
  | cons l0 ls =>
    simp only [mergeCons, List.mem_map, List.mem_filter] at h
    obtain ⟨k, ⟨_, hall⟩, rfl⟩ := h
    rw [List.all_eq_true] at hall
    intro l hl
    have hsome := hall l hl
    cases hp : pickCon k l with
    | none => simp [hp] at hsome
    | some s =>
      obtain ⟨c, hc, hk, hvals⟩ := pickCon_mem hp
      refine ⟨c, hc, hk, ?_⟩
      intro x hx
      simp only [mem_dedup, List.mem_flatMap]
      exact ⟨l, hl, by simp [hp, ← hvals, hx]⟩

theorem violatedBy_sub {c c' : Con} {b : Bag} (hs : c'.vals ⊆ c.vals) (h : c.violatedBy b = true) :
    c'.violatedBy b = true := by
  rw [Con.violatedBy_iff] at *
  exact ⟨h.1, fun x hx s hs' => h.2 x hx s (hs hs')⟩

/-- A violated merged constraint is violated in every member. -/
theorem mergeCons_violated {K : Known} {lists : List (List Con)}
    (h : violated K (mergeCons lists) = true) : ∀ l ∈ lists, violated K l = true := by
  rw [violated_iff] at h
  obtain ⟨con, hcon, b, hK, hb⟩ := h
  intro l hl
  obtain ⟨c, hc, hk, hvals⟩ := mergeCons_sub hcon l hl
  rw [violated_iff]
  exact ⟨c, hc, b, by rw [hk]; exact hK, violatedBy_sub hvals hb⟩

theorem violated_append {K : Known} {A B : List Con} (h : violated K (A ++ B) = true) :
    violated K A = true ∨ violated K B = true := by
  rw [violated_iff] at h
  obtain ⟨c, hc, b, hK, hb⟩ := h
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl (violated_iff.2 ⟨c, hc, b, hK, hb⟩)
  · exact Or.inr (violated_iff.2 ⟨c, hc, b, hK, hb⟩)

theorem violated_subset {K : Known} {A B : List Con} (hs : A ⊆ B) (h : violated K A = true) :
    violated K B = true := by
  rw [violated_iff] at *
  obtain ⟨c, hc, b, hK, hb⟩ := h
  exact ⟨c, hs hc, b, hK, hb⟩

theorem violated_ne_nil {K : Known} {A : List Con} (h : violated K A = true) : A ≠ [] := by
  intro hA; rw [hA] at h; cases h

/-! ### Every constraint can be violated (a fragment of Assumption R)

For a finite value set there is a value outside it: an integer above every number of the
set.  This is the only place where the richness of the value domain is used before
Theorem 4. -/

def freshBound : List Val → Int
  | [] => 2
  | s :: S => match s.num? with
    | some i => if i < freshBound S then freshBound S else i + 1
    | none => freshBound S

theorem freshBound_gt : ∀ (S : List Val) (s : Val), s ∈ S → ∀ i, s.num? = some i → i < freshBound S
  | [], s, hs, _, _ => by cases hs
  | x :: S, s, hs, i, hi => by
    simp only [freshBound]
    rw [List.mem_cons] at hs
    rcases hs with rfl | hs
    · rw [hi]; simp only; split <;> omega
    · have ih := freshBound_gt S s hs i hi
      cases hx : x.num? with
      | none => simpa using ih
      | some j => simp only; split <;> omega

/-- A value that no element of S equals. -/
def freshVal (S : List Val) : Val := .int (freshBound S)

theorem freshVal_spec (S : List Val) : ∀ s ∈ S, Val.eqv s (freshVal S) = false := by
  intro s hs
  unfold Val.eqv freshVal
  cases hn : s.num? with
  | none => simp [Val.num?]
  | some i =>
    have := freshBound_gt S s hs i hn
    simp only [Val.num?, beq_eq_false_iff_ne, ne_eq]
    omega

/-- The knowledge that reads one key with a bag that violates the constraint. -/
def violK (con : Con) : Known := fun k => if k = con.key then some [freshVal con.vals] else none

theorem violK_violates {con : Con} {cons : List Con} (h : con ∈ cons) :
    violated (violK con) cons = true := by
  rw [violated_iff]
  refine ⟨con, h, [freshVal con.vals], by simp [violK], ?_⟩
  rw [Con.violatedBy_iff]
  refine ⟨rfl, ?_⟩
  intro x hx s hs
  simp only [List.mem_singleton] at hx
  subst hx
  exact freshVal_spec con.vals s hs

/-! ## The canonical headers of Section 1.4 -/

/-- The three header modes. -/
inductive Mode | naive | i | ii
  deriving DecidableEq, Repr

/-- The algorithm of a policy page. -/
def Page.polAlg : Page → Option Alg
  | .policy _ a .. => some a
  | _ => none

/-- cc(p, c), read off the header of the slot of c: its own constraints, together with its
lifted ones when c is an inner vertex, a_c is NA-strict (or the mode is naive) and
p ≠ OOA. -/
def ccSlot (m : Mode) (a : Alg) (h : Hdr) (ch : Page) : List Con :=
  match ch.polAlg with
  | some a' => if a != .OOA && (m == .naive || naStrict a') then h.own ++ h.lift else h.own
  | none => h.own

def Slots.ccs (m : Mode) (a : Alg) : Slots → List (List Con)
  | .nil => []
  | .cons h ch rest => ccSlot m a h ch :: Slots.ccs m a rest

/-- The own constraints of a slot: Con_own of the target for a rule or policy, the merge of
cc over the members for a split page. -/
def canonOwn (m : Mode) : Page → List Con
  | .rule _ _ tg _ _ => conOwn tg
  | .policy _ _ _ _ tg _ _ => conOwn tg
  | .split _ a slots => mergeCons (Slots.ccs m a slots)

/-- Con_lift(v) = Merge{ cc(a_v, c) : c a child of v }. -/
def conLift (m : Mode) : Page → List Con
  | .policy _ a _ _ _ _ slots => mergeCons (Slots.ccs m a slots)
  | _ => []

/-- The lifted constraints that are not own constraints already. -/
def rawLift (m : Mode) (ch : Page) : List Con :=
  (conLift m ch).filter fun x => !(canonOwn m ch).contains x

/-- The static cut: no key known, no page opened. -/
def staticCfg : Cfg := { K := noKnowledge, o := fun _ => false, naive := false }

/-- The lifted mask LM_p(v): the γ_p-image of { T7(t, c) : t ∈ τ̂_v, c ∈ F̂5_v(φ(1)) }. -/
def liftedMask (p : Option Alg) : Page → List St
  | .policy _ a _ _ tg obs _ =>
      contribOf p (pairsOf none (tg.aset noKnowledge) (f5Set noKnowledge obs [final a (unit a)]))
  | _ => []

/-- Does the header keep its lifted constraints in this mode? -/
def liftKept (m : Mode) (p : Option Alg) (ch : Page) : Bool :=
  !(rawLift m ch).isEmpty && match m, ch.polAlg with
    | .ii, some _ => true
    | .i, some a' => p != some .OOA && naStrict a'
    | .naive, some _ => p != some .OOA
    | _, none => false

def canonLiftCons (m : Mode) (p : Option Alg) (ch : Page) : List Con :=
  if liftKept m p ch then rawLift m ch else []

def canonLMask (m : Mode) (p : Option Alg) (ch : Page) : List St :=
  if liftKept m p ch then (match m with
    | .ii => liftedMask p ch
    | _ => [unitP p]) else []

/-- The header of a slot is the one Section 1.4 prescribes. -/
structure HdrCanon (m : Mode) (p : Option Alg) (h : Hdr) (ch : Page) : Prop where
  mask : SetEq h.mask (Page.contrib staticCfg p ch)
  own : h.own = canonOwn m ch
  lift : h.lift = canonLiftCons m p ch
  lmask : h.lmask = canonLMask m p ch

mutual
/-- Every header below the page is canonical. -/
def Page.Canon (m : Mode) : Page → Prop
  | .rule .. => True
  | .policy _ a _ _ _ _ slots => Slots.Canon m a slots
  | .split _ a slots => Slots.Canon m a slots
def Slots.Canon (m : Mode) (a : Alg) : Slots → Prop
  | .nil => True
  | .cons h ch rest => HdrCanon m (some a) h ch ∧ Page.splitOk a ch ∧ Page.Canon m ch ∧ Slots.Canon m a rest
end

/-- An index built by the compiler in mode m. -/
structure Index.Canon (m : Mode) (ix : Index) : Prop where
  slot : HdrCanon m none ix.rootHdr ix.root
  pages : ix.root.Canon m
  root : ix.root.isSplit = false

/-! ### Folds of unit sets -/

theorem foldl_prod_unit (a : Alg) (sets : List (List St)) (h : ∀ S ∈ sets, SetEq S [unit a])
    (X : List St) (hX : SetEq X [unit a]) : SetEq (sets.foldl (prod2 (op a)) X) [unit a] := by
  induction sets generalizing X with
  | nil => exact hX
  | cons S rest ih =>
    simp only [List.foldl_cons]
    apply ih (fun S' hS' => h S' (List.mem_cons_of_mem _ hS'))
    have := prod2_single (f := op a) hX (h S (by simp))
    rwa [op_unit_left a (unit a) (carrier_unit a)] at this

/-- If every slot set is {1}, so is the fold. -/
theorem foldSets_unit (a : Alg) (sets : List (List St)) (h : ∀ S ∈ sets, SetEq S [unit a]) :
    SetEq (foldSets a sets) [unit a] :=
  foldl_prod_unit a sets h _ (SetEq.refl _)

theorem staticCfg_le (c : Cfg) (hn : c.naive = false) : staticCfg.le c :=
  ⟨Known.none_le _, fun _ h => by simp [staticCfg] at h, rfl, hn⟩

/-! ### The lifted mask of an NA-strict vertex -/

theorem gammaP_NA (p : Option Alg) (hp : p ≠ some .OOA) (t : T3) : gammaP p t .NA = unitP p := by
  cases p with
  | none => rfl
  | some a => exact gamma_NA_unit a t (fun h => hp (by rw [h]))

theorem valGiven_NA (t : T3) : valGiven none t .NA = .NA := by cases t <;> rfl

theorem mem_contribOf {p : Option Alg} {r : Option Eff} {tvs : List T3} {vT : List V6} {x : St} :
    x ∈ contribOf p (pairsOf r tvs vT) ↔ ∃ t ∈ tvs, ∃ v ∈ vT, gammaP p t (valGiven r t v) = x := by
  unfold contribOf pairsOf
  simp only [mem_img, mem_prod2]
  constructor
  · rintro ⟨tv, ⟨t, ht, v, hv, rfl⟩, rfl⟩; exact ⟨t, ht, v, hv, rfl⟩
  · rintro ⟨t, ht, v, hv, rfl⟩; exact ⟨_, ⟨t, ht, v, hv, rfl⟩, rfl⟩

/-- Under an NA-strict family and a parent other than OOA the lifted mask is {1_p}. -/
theorem liftedMask_strict (p : Option Alg) (hp : p ≠ some .OOA) (pid : Nat) (a : Alg) (ord rc : Bool)
    (tg : Fm) (obs : List ObExpr) (slots : Slots) (hs : naStrict a = true) :
    SetEq (liftedMask p (.policy pid a ord rc tg obs slots)) [unitP p] := by
  have hNA : final a (unit a) = .NA := by simpa [naStrict] using hs
  rw [setEq_singleton]
  simp only [liftedMask, hNA]
  constructor
  · obtain ⟨t, ht⟩ := tg.aset_nonempty noKnowledge
    rw [mem_contribOf]
    refine ⟨t, ht, .NA, ?_, ?_⟩
    · rw [mem_f5Set]; exact ⟨.NA, by simp, by simp [f5Choices]⟩
    · rw [valGiven_NA]; exact gammaP_NA p hp t
  · intro x hx
    rw [mem_contribOf] at hx
    obtain ⟨t, _, v, hv, rfl⟩ := hx
    rw [mem_f5Set] at hv
    obtain ⟨w, hw, hv⟩ := hv
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [f5Choices, List.mem_singleton] at hv
    subst hv
    rw [valGiven_NA]; exact gammaP_NA p hp t

/-- If every slot of a policy page contributes only the unit, the page contributes inside
its lifted mask. -/
theorem contrib_sub_liftedMask (c : Cfg) (p : Option Alg) (pid : Nat) (a : Alg) (ord rc : Bool)
    (tg : Fm) (obs : List ObExpr) (slots : Slots)
    (h : ∀ S ∈ Slots.sets c a slots, SetEq S [unit a]) :
    Page.contrib c p (.policy pid a ord rc tg obs slots)
      ⊆ liftedMask p (.policy pid a ord rc tg obs slots) := by
  simp only [Page.contrib, liftedMask, policyVT]
  apply contribOf_mono
  apply pairsOf_mono _ (Fm.aset_mono tg (Known.none_le _))
  apply f5Set_mono (Known.none_le _)
  intro v hv
  rw [mem_img] at hv
  obtain ⟨s, hs, rfl⟩ := hv
  rw [(foldSets_unit a _ h).mem_single hs]
  simp

/-! ### cc forces the unit -/

theorem canonLift_kept {m : Mode} {p : Option Alg} {h : Hdr} {ch : Page} (hh : HdrCanon m p h ch)
    (hne : h.lift ≠ []) : liftKept m p ch = true ∧ h.lift = rawLift m ch := by
  have := hh.lift
  unfold canonLiftCons at this
  by_cases hk : liftKept m p ch = true
  · simp only [hk, ite_true] at this; exact ⟨hk, this⟩
  · simp only [hk, Bool.false_eq_true, ite_false] at this; exact absurd this hne

theorem rawLift_sub (m : Mode) (ch : Page) : rawLift m ch ⊆ conLift m ch := by
  intro x hx
  unfold rawLift at hx
  exact (List.mem_filter.1 hx).1

/-- In modes (i) and (ii), a kept lifted mask of an NA-strict vertex under a parent other
than OOA is {1_p}. -/
theorem lmask_strict {m : Mode} (hm : m ≠ .naive) {p : Option Alg} (hp : p ≠ some .OOA) {h : Hdr}
    {pid : Nat} {a : Alg} {ord rc : Bool} {tg : Fm} {obs : List ObExpr} {slots : Slots}
    (hh : HdrCanon m p h (.policy pid a ord rc tg obs slots)) (hne : h.lift ≠ [])
    (hs : naStrict a = true) : SetEq h.lmask [unitP p] := by
  obtain ⟨hk, _⟩ := canonLift_kept hh hne
  rw [hh.lmask]
  unfold canonLMask
  simp only [hk, ite_true]
  cases m with
  | naive => exact absurd rfl hm
  | i => exact SetEq.refl _
  | ii => exact liftedMask_strict p hp pid a ord rc tg obs slots hs

/-- **Lemma 5, abstract core.**  In modes (i) and (ii), when the known bags violate a
constraint of cc(a, c), the slot of c has the header set {1_a}: by (H1) for an own
constraint, by (H2) with its lifted mask when the slot is sealed, and by the valid lifted
constraint when it is opened. -/
theorem slot_unit_of_cc {m : Mode} (hm : m ≠ .naive) {a : Alg} {h : Hdr} {ch : Page}
    (hh : HdrCanon m (some a) h ch) (hs : SlotValid (some a) h ch) (hval : ch.Valid)
    (c : Cfg) (hn : c.naive = false) (hviol : violated c.K (ccSlot m a h ch) = true) :
    SetEq (slotSet c (some a) h ch) [unit a] := by
  unfold slotSet
  rcases headerSet_cases c hn (some a) h (c.o ch.pid) (fun _ => Page.contrib c (some a) ch) with
    ⟨_, e⟩ | ⟨ho, hop, hne, hl, e⟩ | ⟨ho, hop, hnl, e⟩ | ⟨ho, hop, e⟩
  · rw [e]; exact SetEq.refl _
  all_goals
    -- the violated constraint is a lifted one
    have hlift : violated c.K h.lift = true ∧ ∃ a', ch.polAlg = some a' ∧ a ≠ .OOA ∧ naStrict a' = true := by
      unfold ccSlot at hviol
      cases hpa : ch.polAlg with
      | none => rw [hpa] at hviol; simp only at hviol; rw [ho] at hviol; cases hviol
      | some a' =>
        rw [hpa] at hviol
        simp only at hviol
        split at hviol
        · rename_i hcond
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at hcond
          rcases violated_append hviol with h1 | h1
          · rw [ho] at h1; cases h1
          · exact ⟨h1, a', rfl, hcond.1, hcond.2.resolve_left hm⟩
        · rw [ho] at hviol; cases hviol
    obtain ⟨hl', a', hpa, haO, hstr⟩ := hlift
    have hlm : SetEq h.lmask [unit a] := by
      cases ch with
      | rule => simp [Page.polAlg] at hpa
      | split => simp [Page.polAlg] at hpa
      | policy pid a'' ord rc tg obs slots =>
        simp only [Page.polAlg, Option.some.injEq] at hpa
        subst hpa
        exact lmask_strict hm (by simpa using haO) hh (violated_ne_nil hl') hstr
  · rw [e]; exact hlm
  · exact absurd ⟨violated_ne_nil hl', hl'⟩ hnl
  · rw [e]
    obtain ⟨s, hs'⟩ := Page.contrib_nonempty c hn (some a) ch hval
    have hsub := hs.lift c hn hl'
    rw [setEq_singleton]
    refine ⟨?_, fun x hx => hlm.mem_single (hsub hx)⟩
    have := hlm.mem_single (hsub hs')
    rw [← this]; exact hs'

/-- If the known bags violate a constraint of Merge{cc(a, c)}, every slot of the page has
the header set {1_a}. -/
theorem Slots.sets_unit {m : Mode} (hm : m ≠ .naive) (a : Alg) (c : Cfg) (hn : c.naive = false) :
    (ss : Slots) → ss.Canon m a → ss.Valid a →
      (∀ l ∈ Slots.ccs m a ss, violated c.K l = true) →
      ∀ S ∈ Slots.sets c a ss, SetEq S [unit a]
  | .nil, _, _, _ => by intro S hS; simp [Slots.sets] at hS
  | .cons h ch rest, hc, hv, hall => by
      have hc' : HdrCanon m (some a) h ch ∧ Page.splitOk a ch ∧ Page.Canon m ch ∧ Slots.Canon m a rest := hc
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      intro S hS
      rw [Slots.sets_cons, List.mem_cons] at hS
      rcases hS with rfl | hS
      · exact slot_unit_of_cc hm hc'.1 hv'.1 hv'.2.2.1 c hn (hall _ (by simp [Slots.ccs]))
      · exact Slots.sets_unit hm a c hn rest hc'.2.2.2 hv'.2.2.2
          (fun l hl => hall l (by simp [Slots.ccs, hl])) S hS

theorem unit_mem_contribOf {p : Option Alg} {r : Option Eff} {tvs : List T3} {vT : List V6}
    (hF : T3.F ∈ tvs) (hv : ∃ v, v ∈ vT) : unitP p ∈ contribOf p (pairsOf r tvs vT) := by
  obtain ⟨v, hv⟩ := hv
  rw [mem_contribOf]
  exact ⟨.F, hF, v, hv, by simp only [valGiven]; exact gammaP_F_NA p⟩

/-! ## Canonical headers are valid (Lemmas 2, 3 and 5 for the compiler's index) -/

/-- **Lemma 3 and Lemma 5(5) for one slot.**  A canonical header in mode (i) or (ii), over a
page whose own slots are canonical and valid, is valid: (a) the mask contains every
contribution, (Lemma 2 / split case) a violated own constraint leaves the unit, (5) a
violated lifted constraint leaves the lifted mask, and (c) the lifted mask lies in the
mask. -/
theorem slotValid_of_canon {m : Mode} (hm : m ≠ .naive) (p : Option Alg) (h : Hdr) (ch : Page)
    (hh : HdrCanon m p h ch) (hsp : ∀ pid a sl, ch = .split pid a sl → p = some a)
    (hcan : ch.Canon m) (hval : ch.Valid) : SlotValid p h ch := by
  have hmask : ∀ c : Cfg, c.naive = false → Page.contrib c p ch ⊆ h.mask := fun c hn x hx =>
    hh.mask.superset (Page.contrib_mono (staticCfg_le c hn) p ch hval hx)
  cases ch with
  | rule pid e tg cond obs =>
    refine ⟨hmask, ?_, ?_, ?_⟩
    · intro c hn hv
      rw [hh.own] at hv
      have hF := (conOwn_sound c.K tg hv).single_mem
      obtain ⟨x, hx⟩ := Page.contrib_nonempty c hn p (.rule pid e tg cond obs) trivial
      simp only [Page.contrib] at hx ⊢
      rw [mem_contribOf] at hx
      obtain ⟨_, _, v, hv', _⟩ := hx
      exact unit_mem_contribOf hF ⟨v, hv'⟩
    · intro c _ hv
      have : h.lift = [] := by rw [hh.lift]; simp [canonLiftCons, liftKept, Page.polAlg]
      rw [this] at hv; cases hv
    · intro hne
      have : h.lift = [] := by rw [hh.lift]; simp [canonLiftCons, liftKept, Page.polAlg]
      exact absurd this hne
  | split pid a slots =>
    have hp : p = some a := hsp pid a slots rfl
    subst hp
    have hcan' : Slots.Canon m a slots := hcan
    have hval' : Slots.Valid a slots := hval
    refine ⟨hmask, ?_, ?_, ?_⟩
    · intro c hn hv
      rw [hh.own] at hv
      have hall := mergeCons_violated hv
      have := foldSets_unit a _ (Slots.sets_unit hm a c hn slots hcan' hval' hall)
      simp only [Page.contrib]
      exact this.single_mem
    · intro c _ hv
      have : h.lift = [] := by rw [hh.lift]; simp [canonLiftCons, liftKept, Page.polAlg]
      rw [this] at hv; cases hv
    · intro hne
      have : h.lift = [] := by rw [hh.lift]; simp [canonLiftCons, liftKept, Page.polAlg]
      exact absurd this hne
  | policy pid a ord rc tg obs slots =>
    have hcan' : Slots.Canon m a slots := hcan
    have hval' : Slots.Valid a slots := hval
    -- facts about a kept lifted constraint list
    have hkept : h.lift ≠ [] → liftKept m p (.policy pid a ord rc tg obs slots) = true ∧
        h.lift ⊆ mergeCons (Slots.ccs m a slots) := by
      intro hne
      obtain ⟨hk, he⟩ := canonLift_kept hh hne
      exact ⟨hk, by rw [he]; exact rawLift_sub m _⟩
    have hlm : h.lift ≠ [] → h.lmask ⊆ liftedMask p (.policy pid a ord rc tg obs slots) ∧
        liftedMask p (.policy pid a ord rc tg obs slots) ⊆ h.lmask := by
      intro hne
      obtain ⟨hk, _⟩ := hkept hne
      rw [hh.lmask]
      unfold canonLMask
      simp only [hk, ite_true]
      cases m with
      | naive => exact absurd rfl hm
      | ii => exact ⟨fun _ h => h, fun _ h => h⟩
      | i =>
        simp only [liftKept, Page.polAlg, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
        have := liftedMask_strict p hk.2.1 pid a ord rc tg obs slots hk.2.2
        exact ⟨this.superset, this.subset⟩
    refine ⟨hmask, ?_, ?_, ?_⟩
    · intro c hn hv
      rw [hh.own] at hv
      have hF := (conOwn_sound c.K tg hv).single_mem
      obtain ⟨x, hx⟩ := Page.contrib_nonempty c hn p (.policy pid a ord rc tg obs slots) hval
      simp only [Page.contrib] at hx ⊢
      rw [mem_contribOf] at hx
      obtain ⟨_, _, v, hv', _⟩ := hx
      exact unit_mem_contribOf hF ⟨v, hv'⟩
    · intro c hn hv
      have hne := violated_ne_nil hv
      have hall := mergeCons_violated (violated_subset (hkept hne).2 hv)
      have hunit := Slots.sets_unit hm a c hn slots hcan' hval' hall
      exact fun x hx => (hlm hne).2 (contrib_sub_liftedMask c p pid a ord rc tg obs slots hunit hx)
    · intro hne x hx
      have hx' := (hlm hne).1 hx
      -- some constraint of Con_lift can be violated; under it every slot set is the unit
      obtain ⟨con, hcon⟩ : ∃ con, con ∈ h.lift := List.exists_mem_of_ne_nil _ hne
      have hviol : violated (violK con) (mergeCons (Slots.ccs m a slots)) = true :=
        violK_violates ((hkept hne).2 hcon)
      let cs : Cfg := { K := violK con, o := fun _ => false, naive := false }
      have hunit := Slots.sets_unit hm a cs rfl slots hcan' hval' (mergeCons_violated hviol)
      have hu : unit a ∈ foldSets a (Slots.sets staticCfg a slots) :=
        foldSets_mono a (Slots.sets_mono (staticCfg_le cs rfl) a slots hval')
          (foldSets_unit a _ hunit).single_mem
      apply hh.mask.superset
      simp only [liftedMask] at hx'
      simp only [Page.contrib, policyVT]
      refine contribOf_mono p (pairsOf_mono _ (fun _ h => h) ?_) hx'
      apply f5Set_mono (Known.le_refl _)
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      rw [mem_img]
      exact ⟨_, hu, rfl⟩

mutual
/-- **Canonical headers are valid.**  In modes (i) and (ii) every slot header of the index
satisfies Lemma 2, Lemma 3 and Lemma 5(5); Theorem 1 therefore applies to the index the
compiler builds, for all ten families and every split layout. -/
theorem Page.canon_valid {m : Mode} (hm : m ≠ .naive) : (pg : Page) → pg.Canon m → pg.Valid
  | .rule .., _ => trivial
  | .policy _ a _ _ _ _ slots, hc => Slots.canon_valid hm a slots hc
  | .split _ a slots, hc => Slots.canon_valid hm a slots hc
theorem Slots.canon_valid {m : Mode} (hm : m ≠ .naive) (a : Alg) :
    (ss : Slots) → ss.Canon m a → ss.Valid a
  | .nil, _ => trivial
  | .cons h ch rest, hc => by
      have hc' : HdrCanon m (some a) h ch ∧ Page.splitOk a ch ∧ Page.Canon m ch ∧ Slots.Canon m a rest := hc
      have hch := Page.canon_valid hm ch hc'.2.2.1
      have hsp : ∀ pid a' sl, ch = .split pid a' sl → some a = some a' := by
        intro pid a' sl he
        have := hc'.2.1
        rw [he] at this
        simp only [Page.splitOk] at this
        rw [this]
      exact ⟨slotValid_of_canon hm (some a) h ch hc'.1 hsp hc'.2.2.1 hch, hc'.2.1, hch,
        Slots.canon_valid hm a rest hc'.2.2.2⟩
end

/-- An index built in mode (i) or (ii) is valid. -/
theorem Index.canon_valid {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) : ix.Valid := by
  have hv := Page.canon_valid hm ix.root hc.pages
  refine ⟨slotValid_of_canon hm none ix.rootHdr ix.root hc.slot ?_ hc.pages hv, hv, hc.root⟩
  intro pid a sl he
  have := hc.root
  rw [he] at this
  simp [Page.isSplit] at this

/-- **Theorem 1 for the compiler's index** (modes (i) and (ii), all ten families):
⟦root⟧(r) ∈ E(C) ⊆ V(C), and an accepted certificate carries the standard decision. -/
theorem theorem1_canonical {m : Mode} (hm : m ≠ .naive) (ix : Index) (hc : ix.Canon m) (c : Cfg)
    (hn : c.naive = false) (r : Req) (hr : Agrees c.K r) :
    ix.E c (.v (ix.value r)) ∧ (∀ x, ix.E c x → x ∈ ix.V c) ∧
    (∀ d, ix.accepts c d → ix.value r = d) :=
  let hv := ix.canon_valid hm hc
  ⟨(theorem1 ix hv c hn r hr).1, (theorem1 ix hv c hn r hr).2,
   fun d => certificate_sound ix hv c hn r hr d⟩

/-! ## Lemma 3 and Lemma 5 as stated in the paper -/

/-- **Lemma 3 (header invariants)**, modes (i) and (ii), for a slot with a canonical
header over a canonical page:
(a) the static mask contains the contribution of the vertex on every request;
(b) if `own` is non-empty then 1_p ∈ m;
(c) if `lift` is non-empty then lm ⊆ m (and lm is not empty). -/
theorem lemma3 {m : Mode} (hm : m ≠ .naive) (p : Option Alg) (h : Hdr) (ch : Page)
    (hh : HdrCanon m p h ch) (hsp : ∀ pid a sl, ch = .split pid a sl → p = some a)
    (hcan : ch.Canon m) :
    (∀ ρ : Req, ch.cst ρ p ∈ h.mask) ∧
    (h.own ≠ [] → unitP p ∈ h.mask) ∧
    (h.lift ≠ [] → h.lmask ⊆ h.mask ∧ ∃ s, s ∈ h.lmask) := by
  have hval := Page.canon_valid hm ch hcan
  have hs := slotValid_of_canon hm p h ch hh hsp hcan hval
  refine ⟨?_, ?_, ?_⟩
  · intro ρ
    exact hs.mask (Cfg.fullOpen ρ) rfl (Page.cst_mem_contrib _ rfl (agrees_full ρ) p ch hval)
  · intro hne
    obtain ⟨con, hcon⟩ := List.exists_mem_of_ne_nil _ hne
    let cs : Cfg := { K := violK con, o := fun _ => false, naive := false }
    exact hs.mask cs rfl (hs.own cs rfl (violK_violates hcon))
  · intro hne
    refine ⟨hs.lsub hne, ?_⟩
    obtain ⟨con, hcon⟩ := List.exists_mem_of_ne_nil _ hne
    let cs : Cfg := { K := violK con, o := fun _ => false, naive := false }
    obtain ⟨s, hs'⟩ := Page.contrib_nonempty cs rfl p ch hval
    exact ⟨s, hs.lift cs rfl (violK_violates hcon) hs'⟩

theorem foldSt_all_unit (a : Alg) (ss : List St) (h : ∀ s ∈ ss, s = unit a) : foldSt a ss = unit a := by
  unfold foldSt
  apply foldl_fixed_of (op a) (unit a)
  · intro b hb; rw [h b hb]; exact op_unit_left a (unit a) (carrier_unit a)
where
  foldl_fixed_of (f : St → St → St) (top : St) :
      ∀ {l : List St}, (∀ b ∈ l, f top b = top) → l.foldl f top = top
    | [], _ => rfl
    | b :: l, h => by
      simp only [List.foldl_cons]
      rw [h b (by simp)]
      exact foldl_fixed_of f top (fun b' hb' => h b' (by simp [hb']))

/-- On a request, every slot of a page whose merged constraint is violated contributes the
unit. -/
theorem Slots.csts_unit {m : Mode} (hm : m ≠ .naive) (a : Alg) (ρ : Req) :
    (ss : Slots) → ss.Canon m a → ss.Valid a →
      (∀ l ∈ Slots.ccs m a ss, violated (full ρ) l = true) →
      ∀ s ∈ Slots.csts ρ a ss, s = unit a
  | .nil, _, _, _ => by intro s hs; simp [Slots.csts] at hs
  | .cons h ch rest, hc, hv, hall => by
      have hc' : HdrCanon m (some a) h ch ∧ Page.splitOk a ch ∧ Page.Canon m ch ∧ Slots.Canon m a rest := hc
      have hv' : SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest := hv
      intro s hs
      simp only [Slots.csts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have h1 := slot_unit_of_cc hm hc'.1 hv'.1 hv'.2.2.1 (Cfg.fullOpen ρ) rfl
          (hall _ (by simp [Slots.ccs]))
        have h2 := slotSet_full ρ hv'.1 (Page.contrib_full ρ (some a) ch hv'.2.2.1)
        exact h1.mem_single h2.single_mem
      · exact Slots.csts_unit hm a ρ rest hc'.2.2.2 hv'.2.2.2
          (fun l hl => hall l (by simp [Slots.ccs, hl])) s hs

/-- **Lemma 5 (NA-strictness).**  Let v be an inner vertex with family a, in an index built
in mode (i) or (ii), and let r violate a constraint of Con_lift(v).  Then
1. every slot of v contributes 1_a and the combined value is c₀ = φ_a(1_a);
2. ⟦v⟧(r) = T7(τ_v(r), F5_v(c₀, r));
3. if a is NA-strict, ⟦v⟧(r) = NA whatever the target is, v contributes 1_p to every parent
   fold p ≠ OOA, and N, E or 1:NA to an OOA parent according to its target;
4. if a is DUP (PUD) then c₀ = D (P); ⟦v⟧(r) is c₀ or ψ(c₀) when the target is T, ψ(c₀) when
   it is U, and NA exactly when it is F;
5. for every parent fold p — all ten families and the root — the contribution of v lies in
   the lifted mask LM_p(v). -/
theorem lemma5 {m : Mode} (hm : m ≠ .naive) (pid : Nat) (a : Alg) (ord rc : Bool) (tg : Fm)
    (obs : List ObExpr) (slots : Slots)
    (hcan : (Page.policy pid a ord rc tg obs slots).Canon m) (ρ : Req)
    (hviol : violated (full ρ) (conLift m (.policy pid a ord rc tg obs slots)) = true) :
    let v := Page.policy pid a ord rc tg obs slots
    let c0 := final a (unit a)
    -- 1
    ((∀ s ∈ Slots.csts ρ a slots, s = unit a) ∧ final a (foldSt a (Slots.csts ρ a slots)) = c0) ∧
    -- 2
    v.value ρ = table7 (tg.eval ρ) (f5On ρ obs c0) ∧
    -- 3
    (naStrict a = true →
      v.value ρ = .NA ∧ (∀ p, p ≠ some .OOA → v.cst ρ p = unitP p) ∧
      v.cst ρ (some .OOA) = gamma .OOA (tg.eval ρ) .NA) ∧
    -- 4
    (a = .DUP → c0 = .D ∧ (tg.eval ρ = .T → v.value ρ = .D ∨ v.value ρ = .ID) ∧
      (tg.eval ρ = .U → v.value ρ = .ID) ∧ (v.value ρ = .NA ↔ tg.eval ρ = .F)) ∧
    (a = .PUD → c0 = .P ∧ (tg.eval ρ = .T → v.value ρ = .P ∨ v.value ρ = .IP) ∧
      (tg.eval ρ = .U → v.value ρ = .IP) ∧ (v.value ρ = .NA ↔ tg.eval ρ = .F)) ∧
    -- 5
    (∀ p, v.cst ρ p ∈ liftedMask p v) := by
  intro v c0
  have hcan' : Slots.Canon m a slots := hcan
  have hval : v.Valid := Page.canon_valid hm v hcan
  have hval' : Slots.Valid a slots := hval
  have hall := mergeCons_violated hviol
  have h1 := Slots.csts_unit hm a ρ slots hcan' hval' hall
  have hfold : foldSt a (Slots.csts ρ a slots) = unit a := foldSt_all_unit a _ h1
  have hvalue : v.value ρ = table7 (tg.eval ρ) (f5On ρ obs c0) := by
    simp only [v, Page.value, Page.tv, policyVal, hfold, valGiven_policy, c0]
  have hcst : ∀ p, v.cst ρ p = gammaP p (tg.eval ρ) (v.value ρ) := fun p => by
    simp only [v, Page.cst, Page.value, Page.tv, policyVal]
  refine ⟨⟨h1, by rw [hfold]⟩, hvalue, ?_, ?_, ?_, ?_⟩
  · intro hs
    have hNA : c0 = .NA := by simpa [naStrict] using hs
    have hv0 : v.value ρ = .NA := by
      rw [hvalue, hNA]; simp only [f5On, f5]; exact table7_NA _
    refine ⟨hv0, fun p hp => by rw [hcst p, hv0]; exact gammaP_NA p hp _, ?_⟩
    rw [hcst, hv0]; rfl
  · intro ha
    subst ha
    have hc0 : c0 = .D := rfl
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro ht; rw [hvalue, ht, hc0]
      simp only [table7, f5On, f5]; split <;> simp
    · intro ht; rw [hvalue, ht, hc0]
      simp only [table7, f5On, f5]; split <;> rfl
    · rw [hvalue, hc0]
      constructor
      · intro hna
        cases ht : tg.eval ρ with
        | F => rfl
        | T => rw [ht] at hna; simp only [table7, f5On, f5] at hna; split at hna <;> cases hna
        | U => rw [ht] at hna; simp only [table7, f5On, f5] at hna; split at hna <;> cases hna
      · intro ht; rw [ht]; rfl
  · intro ha
    subst ha
    have hc0 : c0 = .P := rfl
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro ht; rw [hvalue, ht, hc0]
      simp only [table7, f5On, f5]; split <;> simp
    · intro ht; rw [hvalue, ht, hc0]
      simp only [table7, f5On, f5]; split <;> rfl
    · rw [hvalue, hc0]
      constructor
      · intro hna
        cases ht : tg.eval ρ with
        | F => rfl
        | T => rw [ht] at hna; simp only [table7, f5On, f5] at hna; split at hna <;> cases hna
        | U => rw [ht] at hna; simp only [table7, f5On, f5] at hna; split at hna <;> cases hna
      · intro ht; rw [ht]; rfl
  · intro p
    have hunit := Slots.sets_unit hm a (Cfg.fullOpen ρ) rfl slots hcan' hval' hall
    exact contrib_sub_liftedMask (Cfg.fullOpen ρ) p pid a ord rc tg obs slots hunit
      (Page.cst_mem_contrib _ rfl (agrees_full ρ) p v hval)

end CertHier
