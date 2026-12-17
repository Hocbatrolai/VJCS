/-
  CertHier.Model — requests as bags, the six atom kinds of the compiler, strong Kleene
  formulas, partial knowledge and abstract (set) evaluation (U1, Sections 1.1 and 1.5).

  The three facts every later proof uses are at the end of each block:
    * soundness      the value on a request lies in the abstract set of any knowledge
                     the request agrees with;
    * antitonicity   more knowledge gives a smaller abstract set;
    * exactness      with every key known the abstract set is the singleton of the value.
-/
import CertHier.Algebra

namespace CertHier

/-! ## Typed values and bags -/

/-- An attribute key (its index in the key table of the manifest). -/
abbrev Key := Nat

/-- Typed attribute values of the wire format (strings, integers, booleans, dates). -/
inductive Val
  | str (s : String)
  | int (i : Int)
  | bool (b : Bool)
  | date (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- A bag: a finite multiset of typed values, kept as a list. -/
abbrev Bag := List Val

def Val.num? : Val → Option Int
  | .int i => some i
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-- Equality of the reference implementation: booleans and integers compare as integers,
otherwise equal tags and equal payloads (WIRE_SPEC §3). -/
def Val.eqv (a b : Val) : Bool :=
  match a.num?, b.num? with
  | some i, some j => i == j
  | none, none => a == b
  | _, _ => false

/-- Strict order: numbers numerically, strings and dates by code points. -/
def Val.lt (a b : Val) : Bool :=
  match a, b with
  | .str s, .str t => decide (s < t)
  | .date s, .date t => decide (s < t)
  | _, _ => match a.num?, b.num? with
    | some i, some j => decide (i < j)
    | _, _ => false

/-- The comparison functions an atom may apply. -/
inductive Fn | eq | lt | gt | le | ge
  deriving DecidableEq, Repr, Inhabited

def Fn.app : Fn → Val → Val → Bool
  | .eq, a, b => a.eqv b
  | .lt, a, b => a.lt b
  | .gt, a, b => b.lt a
  | .le, a, b => a.lt b || a.eqv b
  | .ge, a, b => b.lt a || a.eqv b

/-- A request gives a bag to every key. -/
abbrev Req := Key → Bag

/-- Partial knowledge of a request: the bags of the keys in ξ ∪ Q. -/
abbrev Known := Key → Option Bag

/-- Knowledge of every key. -/
def full (ρ : Req) : Known := fun k => some (ρ k)

/-- No key is known. -/
def noKnowledge : Known := fun _ => none

/-- `K ≤ K'`: every bag known in K is known, with the same content, in K'. -/
def Known.le (K K' : Known) : Prop := ∀ k b, K k = some b → K' k = some b

theorem Known.le_refl (K : Known) : K.le K := fun _ _ h => h
theorem Known.le_trans {K₁ K₂ K₃ : Known} (h₁ : K₁.le K₂) (h₂ : K₂.le K₃) : K₁.le K₃ :=
  fun k b h => h₂ k b (h₁ k b h)
theorem Known.none_le (K : Known) : noKnowledge.le K := fun _ _ h => by simp [noKnowledge] at h

/-- The request ρ agrees with the knowledge K. -/
def Agrees (K : Known) (ρ : Req) : Prop := K.le (full ρ)

theorem agrees_full (ρ : Req) : Agrees (full ρ) ρ := Known.le_refl _

theorem Agrees.eq {K : Known} {ρ : Req} (h : Agrees K ρ) {k : Key} {b : Bag} (hk : K k = some b) :
    ρ k = b := by
  have := h k b hk
  simpa [full] using this

/-- Every knowledge has a request that agrees with it (unknown keys get the empty bag). -/
def Known.completion (K : Known) : Req := fun k => (K k).getD []

theorem Known.agrees_completion (K : Known) : Agrees K K.completion := by
  intro k b h
  simp [full, Known.completion, h]

/-! ## Atoms -/

inductive AKind | match | cmp1 | isIn | member | anyOfAny | bool1
  deriving DecidableEq, Repr, Inhabited

/-- An atom of the compiler: a test on the bag of one key (two for `any_of_any`).
`mbp0`, `mbp1` are the MustBePresent flags of the designators; `cf` says that the constant
is the first argument of the comparison. -/
structure Atom where
  kind : AKind
  fn : Fn
  consts : List Val
  k0 : Key
  k1 : Key
  mbp0 : Bool
  mbp1 : Bool
  cf : Bool
  deriving DecidableEq, Repr, Inhabited

def Atom.two (a : Atom) : Bool := a.kind == .anyOfAny

/-- The keys an atom reads. -/
def Atom.keys (a : Atom) : List Key := if a.two then [a.k0, a.k1] else [a.k0]

/-- Value of an atom on the bags of its keys (`u1_algebra.Atom.eval`). -/
def Atom.evalB (a : Atom) (b b1 : Bag) : T3 :=
  match a.kind with
  | .anyOfAny =>
      if (b.isEmpty && a.mbp0) || (b1.isEmpty && a.mbp1) then .U
      else if b.any (fun x => b1.any (fun y => a.fn.app x y)) then .T else .F
  | .cmp1 =>
      match b with
      | [x] => (match a.consts.head? with
          | some c => if (if a.cf then a.fn.app c x else a.fn.app x c) then .T else .F
          | none => .F)
      | _ => .U
  | .bool1 =>
      match b with
      | [x] => if x = .bool true then .T else .F
      | _ => .U
  | .match =>
      if b.isEmpty then (if a.mbp0 then .U else .F)
      else (match a.consts.head? with
        | some c => if b.any (fun x => a.fn.app c x) then .T else .F
        | none => .F)
  | .isIn =>
      if b.isEmpty then (if a.mbp0 then .U else .F)
      else (match a.consts.head? with
        | some c => if b.any (fun x => Val.eqv c x) then .T else .F
        | none => .F)
  | .member =>
      if b.isEmpty then (if a.mbp0 then .U else .F)
      else if b.any (fun x => a.consts.any (fun c => Val.eqv c x)) then .T else .F

def Atom.eval (a : Atom) (ρ : Req) : T3 := a.evalB (ρ a.k0) (ρ a.k1)

/-- Can the atom be Indeterminate?  (`cmp1`, `bool1`, or a MustBePresent designator.) -/
def Atom.canU (a : Atom) : Bool :=
  a.kind == .cmp1 || a.kind == .bool1 || a.mbp0 || (a.two && a.mbp1)

/-- The static value set of an atom: {T, F}, or {T, F, U} when it can be Indeterminate. -/
def Atom.static (a : Atom) : List T3 := if a.canU then [.T, .F, .U] else [.T, .F]

theorem Atom.evalB_U (a : Atom) (b b1 : Bag) (h : a.evalB b b1 = .U) : a.canU = true := by
  unfold Atom.evalB at h
  unfold Atom.canU Atom.two
  cases hk : a.kind <;> simp only [hk] at h <;> simp
  · -- match
    split at h
    · split at h
      · assumption
      · cases h
    · split at h
      · split at h <;> cases h
      · cases h
  · -- isIn
    split at h
    · split at h
      · assumption
      · cases h
    · split at h
      · split at h <;> cases h
      · cases h
  · -- member
    split at h
    · split at h
      · assumption
      · cases h
    · split at h <;> cases h
  · -- anyOfAny
    split at h
    · rename_i hc
      simp at hc
      rcases hc with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · split at h <;> cases h

theorem Atom.evalB_mem_static (a : Atom) (b b1 : Bag) : a.evalB b b1 ∈ a.static := by
  unfold Atom.static
  cases h : a.evalB b b1
  · split <;> simp
  · split <;> simp
  · rw [Atom.evalB_U a b b1 h]; simp

theorem Atom.evalB_one_key (a : Atom) (h : a.two = false) (b b1 b1' : Bag) :
    a.evalB b b1 = a.evalB b b1' := by
  unfold Atom.two at h
  unfold Atom.evalB
  cases hk : a.kind <;> simp_all

/-- An atom reads the request only at its keys. -/
theorem Atom.eval_congr (a : Atom) (ρ ρ' : Req) (h : ∀ k ∈ a.keys, ρ k = ρ' k) :
    a.eval ρ = a.eval ρ' := by
  unfold Atom.eval
  unfold Atom.keys at h
  by_cases ht : a.two = true
  · simp only [ht, ite_true] at h
    rw [h a.k0 (by simp), h a.k1 (by simp)]
  · have ht' : a.two = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ite_false] at h
    rw [h a.k0 (by simp)]
    exact Atom.evalB_one_key a ht' _ _ _

/-- Are all keys of the atom known? -/
def Atom.known (a : Atom) (K : Known) : Bool := a.keys.all fun k => (K k).isSome

/-- Abstract value of an atom: its value when its keys are all known, otherwise its static
set. -/
def Atom.aset (a : Atom) (K : Known) : List T3 :=
  if a.known K then [a.eval K.completion] else a.static

theorem Atom.known_mono (a : Atom) {K K' : Known} (h : K.le K') (hk : a.known K = true) :
    a.known K' = true := by
  unfold Atom.known at *
  rw [List.all_eq_true] at *
  intro k hkm
  have := hk k hkm
  cases hK : K k with
  | none => simp [hK] at this
  | some b => simp [h k b hK]

theorem Atom.eval_of_known (a : Atom) {K K' : Known} (h : K.le K') (hk : a.known K = true) :
    a.eval K'.completion = a.eval K.completion := by
  apply Atom.eval_congr
  intro k hkm
  unfold Atom.known at hk
  rw [List.all_eq_true] at hk
  have := hk k hkm
  cases hK : K k with
  | none => simp [hK] at this
  | some b => simp [Known.completion, hK, h k b hK]

theorem Atom.eval_mem_aset (a : Atom) {K : Known} {ρ : Req} (h : Agrees K ρ) :
    a.eval ρ ∈ a.aset K := by
  unfold Atom.aset
  by_cases hk : a.known K = true
  · simp only [hk, ite_true, List.mem_singleton]
    have := Atom.eval_of_known a h hk
    rw [← this]
    apply Atom.eval_congr
    intro k _
    simp [Known.completion, full]
  · simp only [hk, Bool.false_eq_true, ite_false]
    exact Atom.evalB_mem_static a _ _

theorem Atom.aset_mono (a : Atom) {K K' : Known} (h : K.le K') : a.aset K' ⊆ a.aset K := by
  intro t ht
  unfold Atom.aset at *
  by_cases hk : a.known K = true
  · have hk' := Atom.known_mono a h hk
    simp only [hk', ite_true, List.mem_singleton] at ht
    simp only [hk, ite_true, List.mem_singleton]
    rw [ht, Atom.eval_of_known a h hk]
  · simp only [hk, Bool.false_eq_true, ite_false]
    by_cases hk' : a.known K' = true
    · simp only [hk', ite_true, List.mem_singleton] at ht
      rw [ht]; exact Atom.evalB_mem_static a _ _
    · simpa [hk'] using ht

theorem Atom.known_full (a : Atom) (ρ : Req) : a.known (full ρ) = true := by
  simp [Atom.known, full]

theorem Atom.aset_full (a : Atom) (ρ : Req) : a.aset (full ρ) = [a.eval ρ] := by
  unfold Atom.aset
  rw [Atom.known_full]
  simp only [ite_true]
  congr 1

/-! ## Formulas -/

/-- Strong Kleene formulas over atoms.  The n-ary connectives of the page format are read
as left folds from the constants `tt` and `ff`. -/
inductive Fm
  | tt
  | ff
  | atom (a : Atom)
  | not (f : Fm)
  | and (f g : Fm)
  | or (f g : Fm)
  deriving DecidableEq, Repr, Inhabited

def Fm.eval (ρ : Req) : Fm → T3
  | .tt => .T
  | .ff => .F
  | .atom a => a.eval ρ
  | .not f => not3 (f.eval ρ)
  | .and f g => and3 (f.eval ρ) (g.eval ρ)
  | .or f g => or3 (f.eval ρ) (g.eval ρ)

/-- Abstract evaluation: the set of values the formula can still take, connective by
connective (`u1_algebra.Cut.fset`). -/
def Fm.aset (K : Known) : Fm → List T3
  | .tt => [.T]
  | .ff => [.F]
  | .atom a => a.aset K
  | .not f => img not3 (f.aset K)
  | .and f g => prod2 and3 (f.aset K) (g.aset K)
  | .or f g => prod2 or3 (f.aset K) (g.aset K)

/-- Atom occurrences of a formula, repetitions kept, in document order. -/
def Fm.atoms : Fm → List Atom
  | .tt => []
  | .ff => []
  | .atom a => [a]
  | .not f => f.atoms
  | .and f g => f.atoms ++ g.atoms
  | .or f g => f.atoms ++ g.atoms

/-- Soundness of the abstraction. -/
theorem Fm.eval_mem_aset (f : Fm) {K : Known} {ρ : Req} (h : Agrees K ρ) : f.eval ρ ∈ f.aset K := by
  induction f with
  | tt => simp [Fm.eval, Fm.aset]
  | ff => simp [Fm.eval, Fm.aset]
  | atom a => exact Atom.eval_mem_aset a h
  | not f ih => simp only [Fm.eval, Fm.aset, mem_img]; exact ⟨_, ih, rfl⟩
  | and f g ihf ihg => simp only [Fm.eval, Fm.aset, mem_prod2]; exact ⟨_, ihf, _, ihg, rfl⟩
  | or f g ihf ihg => simp only [Fm.eval, Fm.aset, mem_prod2]; exact ⟨_, ihf, _, ihg, rfl⟩

/-- Antitonicity: reading keys only shrinks the set. -/
theorem Fm.aset_mono (f : Fm) {K K' : Known} (h : K.le K') : f.aset K' ⊆ f.aset K := by
  induction f with
  | tt => exact fun _ hx => hx
  | ff => exact fun _ hx => hx
  | atom a => exact Atom.aset_mono a h
  | not f ih => exact img_mono ih
  | and f g ihf ihg => exact prod2_mono ihf ihg
  | or f g ihf ihg => exact prod2_mono ihf ihg

/-- Exactness: with every key known the set is the singleton of the value. -/
theorem Fm.aset_full (f : Fm) (ρ : Req) : SetEq (f.aset (full ρ)) [f.eval ρ] := by
  induction f with
  | tt => exact SetEq.refl _
  | ff => exact SetEq.refl _
  | atom a => simp only [Fm.aset, Fm.eval]; rw [Atom.aset_full]; exact SetEq.refl _
  | not f ih =>
    intro x; simp only [Fm.aset, Fm.eval, mem_img, List.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩; rw [(by simpa using (ih a).1 ha : a = f.eval ρ)]
    · rintro rfl; exact ⟨_, (ih _).2 (by simp), rfl⟩
  | and f g ihf ihg =>
    intro x; simp only [Fm.aset, Fm.eval, mem_prod2, List.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [(by simpa using (ihf a).1 ha : a = f.eval ρ), (by simpa using (ihg b).1 hb : b = g.eval ρ)]
    · rintro rfl; exact ⟨_, (ihf _).2 (by simp), _, (ihg _).2 (by simp), rfl⟩
  | or f g ihf ihg =>
    intro x; simp only [Fm.aset, Fm.eval, mem_prod2, List.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [(by simpa using (ihf a).1 ha : a = f.eval ρ), (by simpa using (ihg b).1 hb : b = g.eval ρ)]
    · rintro rfl; exact ⟨_, (ihf _).2 (by simp), _, (ihg _).2 (by simp), rfl⟩

/-- An abstract set is never empty. -/
theorem Fm.aset_nonempty (f : Fm) (K : Known) : ∃ t, t ∈ f.aset K :=
  ⟨_, f.eval_mem_aset K.agrees_completion⟩

/-! ## Constraints of slot headers -/

/-- A constraint (key, finite value set S). -/
structure Con where
  key : Key
  vals : List Val
  deriving DecidableEq, Repr, Inhabited

/-- A bag violates (k, S) when it is non-empty and disjoint from S. -/
def Con.violatedBy (c : Con) (b : Bag) : Bool :=
  !b.isEmpty && b.all fun x => c.vals.all fun s => !Val.eqv s x

/-- Is a constraint of the list violated by the known bags? -/
def violated (K : Known) (cons : List Con) : Bool :=
  cons.any fun c => match K c.key with
    | some b => c.violatedBy b
    | none => false

theorem violated_iff {K : Known} {cons : List Con} :
    violated K cons = true ↔ ∃ c ∈ cons, ∃ b, K c.key = some b ∧ c.violatedBy b = true := by
  unfold violated
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    cases hK : K c.key with
    | none => simp [hK] at h
    | some b => exact ⟨c, hc, b, hK, by simpa [hK] using h⟩
  · rintro ⟨c, hc, b, hK, h⟩
    exact ⟨c, hc, by simp [hK, h]⟩

/-- A violation survives the reading of more keys. -/
theorem violated_mono {K K' : Known} (h : K.le K') {cons : List Con}
    (hv : violated K cons = true) : violated K' cons = true := by
  rw [violated_iff] at *
  obtain ⟨c, hc, b, hK, hb⟩ := hv
  exact ⟨c, hc, b, h _ _ hK, hb⟩

theorem violated_nil (K : Known) : violated K [] = false := rfl

theorem not_violated_none (cons : List Con) : violated noKnowledge cons = false := by
  cases h : violated noKnowledge cons with
  | false => rfl
  | true =>
    rw [violated_iff] at h
    obtain ⟨_, _, _, hK, _⟩ := h
    simp [noKnowledge] at hK

/-! ## Obligation expressions and rule F5 -/

inductive AsgKind | const | des | one
  deriving DecidableEq, Repr, Inhabited

/-- One attribute assignment of an obligation or advice expression: a constant, a
designator (with its MustBePresent flag) or a one-and-only over a designator. -/
structure Assign where
  aid : String
  kind : AsgKind
  text : String
  key : Key
  mbp : Bool
  deriving DecidableEq, Repr, Inhabited

/-- An obligation ('O') or advice ('A') expression tied to one effect. -/
structure ObExpr where
  advice : Bool
  oid : String
  eff : Eff
  assigns : List Assign
  deriving DecidableEq, Repr, Inhabited

/-- Can the assignment evaluate to Indeterminate? -/
def Assign.fallible (x : Assign) : Bool := x.kind == .one || (x.kind == .des && x.mbp)

/-- Does the assignment fail on this bag? -/
def Assign.failsOn (x : Assign) (b : Bag) : Bool :=
  (x.kind == .des && x.mbp && b.isEmpty) || (x.kind == .one && b.length != 1)

/-- Some own expression of effect d has a failing assignment on the request. -/
def f5Fail (ρ : Req) (obs : List ObExpr) (d : Eff) : Bool :=
  obs.any fun o => o.eff == d && o.assigns.any fun x => x.fallible && x.failsOn (ρ x.key)

/-- A failing assignment of effect d is already known. -/
def f5KnownFail (K : Known) (obs : List ObExpr) (d : Eff) : Bool :=
  obs.any fun o => o.eff == d && o.assigns.any fun x => x.fallible &&
    match K x.key with
    | some b => x.failsOn b
    | none => false

/-- A fallible assignment of effect d reads an unread key. -/
def f5Unread (K : Known) (obs : List ObExpr) (d : Eff) : Bool :=
  obs.any fun o => o.eff == d && o.assigns.any fun x => x.fallible && (K x.key).isNone

/-- Abstract F5: the values a combined value v can become. -/
def f5Choices (K : Known) (obs : List ObExpr) (v : V6) : List V6 :=
  match v with
  | .P => if f5KnownFail K obs .P then [.IP] else if f5Unread K obs .P then [.P, .IP] else [.P]
  | .D => if f5KnownFail K obs .D then [.ID] else if f5Unread K obs .D then [.D, .ID] else [.D]
  | x => [x]

/-- Abstract F5 on a set of combined values (`u1_algebra.Cut._f5`). -/
def f5Set (K : Known) (obs : List ObExpr) (vT : List V6) : List V6 :=
  dedup (vT.flatMap (f5Choices K obs))

theorem mem_f5Set {K : Known} {obs : List ObExpr} {vT : List V6} {x : V6} :
    x ∈ f5Set K obs vT ↔ ∃ v ∈ vT, x ∈ f5Choices K obs v := by
  simp [f5Set]

theorem f5KnownFail_iff {K : Known} {obs : List ObExpr} {d : Eff} :
    f5KnownFail K obs d = true ↔
      ∃ o ∈ obs, o.eff = d ∧ ∃ x ∈ o.assigns, x.fallible = true ∧
        ∃ b, K x.key = some b ∧ x.failsOn b = true := by
  unfold f5KnownFail
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨o, ho, he, x, hx, hf, hK⟩
    refine ⟨o, ho, he, x, hx, hf, ?_⟩
    cases hk : K x.key with
    | none => simp [hk] at hK
    | some b => exact ⟨b, rfl, by simpa [hk] using hK⟩
  · rintro ⟨o, ho, he, x, hx, hf, b, hk, hb⟩
    exact ⟨o, ho, he, x, hx, hf, by simp [hk, hb]⟩

theorem f5Unread_iff {K : Known} {obs : List ObExpr} {d : Eff} :
    f5Unread K obs d = true ↔
      ∃ o ∈ obs, o.eff = d ∧ ∃ x ∈ o.assigns, x.fallible = true ∧ K x.key = none := by
  unfold f5Unread
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]

theorem f5KnownFail_mono {K K' : Known} (h : K.le K') {obs : List ObExpr} {d : Eff}
    (hf : f5KnownFail K obs d = true) : f5KnownFail K' obs d = true := by
  rw [f5KnownFail_iff] at *
  obtain ⟨o, ho, he, x, hx, hfal, b, hk, hb⟩ := hf
  exact ⟨o, ho, he, x, hx, hfal, b, h _ _ hk, hb⟩

theorem f5_status_mono {K K' : Known} (h : K.le K') {obs : List ObExpr} {d : Eff}
    (hk : f5KnownFail K obs d = false) (hu : f5Unread K obs d = false) :
    f5KnownFail K' obs d = false ∧ f5Unread K' obs d = false := by
  constructor
  · cases h' : f5KnownFail K' obs d with
    | false => rfl
    | true =>
      exfalso
      rw [f5KnownFail_iff] at h'
      obtain ⟨o, ho, he, x, hx, hfal, b', hk', hb'⟩ := h'
      cases hkx : K x.key with
      | none =>
        have : f5Unread K obs d = true := f5Unread_iff.2 ⟨o, ho, he, x, hx, hfal, hkx⟩
        rw [hu] at this; cases this
      | some b =>
        have hbb : b = b' := by
          have := h _ _ hkx
          rw [hk'] at this
          exact (Option.some.inj this).symm
        have : f5KnownFail K obs d = true :=
          f5KnownFail_iff.2 ⟨o, ho, he, x, hx, hfal, b, hkx, hbb ▸ hb'⟩
        rw [hk] at this; cases this
  · cases h' : f5Unread K' obs d with
    | false => rfl
    | true =>
      exfalso
      rw [f5Unread_iff] at h'
      obtain ⟨o, ho, he, x, hx, hfal, hk'⟩ := h'
      cases hkx : K x.key with
      | none =>
        have : f5Unread K obs d = true := f5Unread_iff.2 ⟨o, ho, he, x, hx, hfal, hkx⟩
        rw [hu] at this; cases this
      | some b =>
        have := h _ _ hkx
        rw [hk'] at this; cases this

/-- Antitonicity of abstract F5 in the knowledge. -/
theorem f5Choices_mono {K K' : Known} (h : K.le K') (obs : List ObExpr) (v : V6) :
    f5Choices K' obs v ⊆ f5Choices K obs v := by
  intro x hx
  cases v <;> simp only [f5Choices] at * <;> try exact hx
  · -- P
    by_cases hk : f5KnownFail K obs .P = true
    · simp only [hk, f5KnownFail_mono h hk, ite_true] at *; exact hx
    · have hk' : f5KnownFail K obs .P = false := by simpa using hk
      by_cases hu : f5Unread K obs .P = true
      · simp only [hk', hu, Bool.false_eq_true, ite_false, ite_true]
        split at hx
        · simp at hx; simp [hx]
        · split at hx <;> simp at hx <;> simp [hx]
      · have hu' : f5Unread K obs .P = false := by simpa using hu
        obtain ⟨h1, h2⟩ := f5_status_mono h hk' hu'
        simpa [hk', hu', h1, h2] using hx
  · -- D
    by_cases hk : f5KnownFail K obs .D = true
    · simp only [hk, f5KnownFail_mono h hk, ite_true] at *; exact hx
    · have hk' : f5KnownFail K obs .D = false := by simpa using hk
      by_cases hu : f5Unread K obs .D = true
      · simp only [hk', hu, Bool.false_eq_true, ite_false, ite_true]
        split at hx
        · simp at hx; simp [hx]
        · split at hx <;> simp at hx <;> simp [hx]
      · have hu' : f5Unread K obs .D = false := by simpa using hu
        obtain ⟨h1, h2⟩ := f5_status_mono h hk' hu'
        simpa [hk', hu', h1, h2] using hx

theorem f5Set_mono {K K' : Known} (h : K.le K') (obs : List ObExpr) {vT vT' : List V6}
    (hv : vT' ⊆ vT) : f5Set K' obs vT' ⊆ f5Set K obs vT := by
  intro x hx
  rw [mem_f5Set] at *
  obtain ⟨v, hv', hx'⟩ := hx
  exact ⟨v, hv hv', f5Choices_mono h obs v hx'⟩

theorem f5KnownFail_full (ρ : Req) (obs : List ObExpr) (d : Eff) :
    f5KnownFail (full ρ) obs d = f5Fail ρ obs d := rfl

theorem f5Unread_full (ρ : Req) (obs : List ObExpr) (d : Eff) : f5Unread (full ρ) obs d = false := by
  unfold f5Unread
  simp [full]

/-- The concrete F5 step on a request. -/
def f5On (ρ : Req) (obs : List ObExpr) (c0 : V6) : V6 := f5 (f5Fail ρ obs .P) (f5Fail ρ obs .D) c0

/-- Exactness of abstract F5 under full knowledge. -/
theorem f5Choices_full (ρ : Req) (obs : List ObExpr) (v : V6) :
    f5Choices (full ρ) obs v = [f5On ρ obs v] := by
  cases v <;> simp only [f5Choices, f5On, f5, f5KnownFail_full, f5Unread_full] <;>
    split <;> simp_all

theorem f5Fail_of_known {K : Known} {ρ : Req} (h : Agrees K ρ) {obs : List ObExpr} {d : Eff}
    (hk : f5KnownFail K obs d = true) : f5Fail ρ obs d = true := by
  have := f5KnownFail_mono h hk
  rwa [f5KnownFail_full] at this

theorem f5Fail_false_of_known {K : Known} {ρ : Req} (h : Agrees K ρ) {obs : List ObExpr} {d : Eff}
    (hk : f5KnownFail K obs d = false) (hu : f5Unread K obs d = false) : f5Fail ρ obs d = false := by
  have := (f5_status_mono h hk hu).1
  rwa [f5KnownFail_full] at this

/-- Soundness of abstract F5. -/
theorem f5On_mem_choices {K : Known} {ρ : Req} (h : Agrees K ρ) (obs : List ObExpr) (v : V6) :
    f5On ρ obs v ∈ f5Choices K obs v := by
  have := f5Choices_mono h obs v
  rw [f5Choices_full] at this
  exact this (by simp)

theorem f5Choices_nonempty (K : Known) (obs : List ObExpr) (v : V6) : ∃ x, x ∈ f5Choices K obs v :=
  ⟨_, f5On_mem_choices K.agrees_completion obs v⟩

/-- F5 leaves every value other than P and D alone, and NA in particular. -/
theorem f5Choices_NA (K : Known) (obs : List ObExpr) : f5Choices K obs .NA = [.NA] := rfl

/-- The values F5 can produce from v are v and ψ(v). -/
theorem f5Choices_sub (K : Known) (obs : List ObExpr) (v x : V6) (h : x ∈ f5Choices K obs v) :
    x = v ∨ x = psi v := by
  cases v <;> simp only [f5Choices] at h
  · simp at h; exact Or.inl h
  · split at h
    · simp at h; exact Or.inr h
    · split at h <;> simp at h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inl h
  · split at h
    · simp at h; exact Or.inr h
    · split at h <;> simp at h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inl h
  · simp at h; exact Or.inl h
  · simp at h; exact Or.inl h
  · simp at h; exact Or.inl h

end CertHier
