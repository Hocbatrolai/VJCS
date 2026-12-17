/-
  CertHier.Algebra — the six decision values, the 14-state slot domain and the ten
  combining families of XACML 3.0 as monoid folds (U1, Sections 1.1–1.3, Table 1).

  Lemma 1 of the paper is proved here in full:
    * (F1) associativity and unit, (F2) a false target contributes the unit,
      (F3) the contribution depends on (target value, value) only;
    * the absorbing states are exactly the ones listed in Table 1;
    * split-page re-bracketing invariance: any nested layout of split pages over a
      sequence of children folds to the state of the flat sequence;
    * agreement with the sequential pseudo-code of XACML 3.0 Appendix C (C.2–C.13)
      on child sequences of every length.
-/
import CertHier.Basic

namespace CertHier

/-! ## Values -/

/-- NotApplicable, Permit, Deny and the extended Indeterminate values I{P}, I{D}, I{DP}. -/
inductive V6 | NA | P | D | IP | ID | IDP
  deriving DecidableEq, Repr, Inhabited

/-- Value of a target, a condition or an atom: true, false, Indeterminate. -/
inductive T3 | T | F | U
  deriving DecidableEq, Repr, Inhabited

/-- The effect of a rule or of an obligation expression. -/
inductive Eff | P | D
  deriving DecidableEq, Repr, Inhabited

/-- The four decisions a PDP reports (Indeterminate without its type). -/
inductive D4 | NA | P | D | I
  deriving DecidableEq, Repr, Inhabited

instance : Enum V6 := ⟨[.NA, .P, .D, .IP, .ID, .IDP], by intro a; cases a <;> simp⟩
instance : Enum T3 := ⟨[.T, .F, .U], by intro a; cases a <;> simp⟩
instance : Enum Eff := ⟨[.P, .D], by intro a; cases a <;> simp⟩

def Eff.toV : Eff → V6 | .P => .P | .D => .D

/-- ψ: P ↦ I{P}, D ↦ I{D}, the other four values fixed. -/
def psi : V6 → V6
  | .P => .IP | .D => .ID | x => x

/-- `swap` exchanges P with D and I{P} with I{D}. -/
def swap : V6 → V6
  | .P => .D | .D => .P | .IP => .ID | .ID => .IP | x => x

/-- The reported decision of a six-valued result. -/
def phi4 : V6 → D4
  | .NA => .NA | .P => .P | .D => .D | _ => .I

/-- Strong Kleene connectives. -/
def and3 (a b : T3) : T3 :=
  if a = .F ∨ b = .F then .F else if a = .U ∨ b = .U then .U else .T
def or3 (a b : T3) : T3 :=
  if a = .T ∨ b = .T then .T else if a = .U ∨ b = .U then .U else .F
def not3 : T3 → T3
  | .T => .F | .F => .T | .U => .U

/-- XACML 3.0 Table 4 (rule evaluation); `cv = none` when the rule has no condition. -/
def ruleValue (tv : T3) (cv : Option T3) (e : Eff) : V6 :=
  match tv with
  | .F => .NA
  | .U => psi e.toV
  | .T => match cv with
    | none => e.toV
    | some .T => e.toV
    | some .F => .NA
    | some .U => psi e.toV

/-- XACML 3.0 Tables 6–7 (policy and policy-set evaluation). -/
def table7 (tv : T3) (c : V6) : V6 :=
  match tv with
  | .F => .NA
  | .T => c
  | .U => psi c

/-- The typed Obligation-Indeterminate step F5 (Section 7.18): a combined value c₀ ∈ {P, D}
whose matching expression has a failing assignment becomes ψ(c₀). -/
def f5 (failP failD : Bool) (c0 : V6) : V6 :=
  match c0 with
  | .P => if failP then .IP else .P
  | .D => if failD then .ID else .D
  | x => x

theorem swap_swap : ∀ v, swap (swap v) = v := by decide
theorem psi_psi : ∀ v, psi (psi v) = psi v := by decide
theorem psi_NA : psi .NA = .NA := rfl
theorem table7_NA : ∀ t, table7 t .NA = .NA := by decide
theorem and3_assoc : ∀ a b c, and3 (and3 a b) c = and3 a (and3 b c) := by decide
theorem or3_assoc : ∀ a b c, or3 (or3 a b) c = or3 a (or3 b c) := by decide
theorem and3_comm : ∀ a b, and3 a b = and3 b a := by decide
theorem or3_comm : ∀ a b, or3 a b = or3 b a := by decide
theorem deMorgan3 : ∀ a b, not3 (and3 a b) = or3 (not3 a) (not3 b) := by decide

/-- F5 is typed: the result is ψ(c₀) exactly when c₀ ∈ {P, D} and the assignment of that
effect fails, and c₀ otherwise. -/
theorem f5_spec (fp fd : Bool) (c0 : V6) :
    f5 fp fd c0 = if (c0 = .P ∧ fp = true) ∨ (c0 = .D ∧ fd = true) then psi c0 else c0 := by
  cases c0 <;> cases fp <;> cases fd <;> rfl

/-! ## The 14 slot states (WIRE_SPEC §4) -/

/-- The unified state space of a slot: the six values, and the three kinds of state of
only-one-applicable (none applicable `n`, error `e`, exactly one applicable `one v`). -/
inductive St | v (x : V6) | n | e | one (x : V6)
  deriving DecidableEq, Repr, Inhabited

instance : Enum St :=
  ⟨[.v .NA, .v .P, .v .D, .v .IP, .v .ID, .v .IDP, .n, .e,
    .one .NA, .one .P, .one .D, .one .IP, .one .ID, .one .IDP],
   by intro a; cases a <;> (try rename_i x; cases x) <;> simp⟩

def V6.code : V6 → Nat
  | .NA => 0 | .P => 1 | .D => 2 | .IP => 3 | .ID => 4 | .IDP => 5

/-- Bit position of a state in the 16-bit masks of the wire format. -/
def St.code : St → Nat
  | .v x => x.code | .n => 6 | .e => 7 | .one x => 8 + x.code

def V6.ofCode : Nat → Option V6
  | 0 => some .NA | 1 => some .P | 2 => some .D | 3 => some .IP | 4 => some .ID | 5 => some .IDP
  | _ => none

def St.ofCode (c : Nat) : Option St :=
  if c < 6 then (V6.ofCode c).map St.v
  else if c = 6 then some .n
  else if c = 7 then some .e
  else (V6.ofCode (c - 8)).map St.one

/-- The slot domain has exactly 14 states, numbered 0–13 as in the wire format. -/
theorem St.code_lt : ∀ s : St, s.code < 14 := by decide
theorem St.ofCode_code : ∀ s : St, St.ofCode s.code = some s := by decide
theorem St.code_injective : ∀ s t : St, s.code = t.code → s = t := by decide
theorem St.card : (Enum.all (α := St)).length = 14 := rfl

def St.toV : St → V6
  | .v x => x | _ => .NA

/-! ## The ten families -/

inductive Alg | DO | PO | FA | OOA | DUP | PUD | LDO_R | LPO_R | LDO_P | LPO_P
  deriving DecidableEq, Repr, Inhabited

instance : Enum Alg :=
  ⟨[.DO, .PO, .FA, .OOA, .DUP, .PUD, .LDO_R, .LPO_R, .LDO_P, .LPO_P],
   by intro a; cases a <;> simp⟩

/-- Algorithm numbers of the wire format (WIRE_SPEC §4). -/
def Alg.code : Alg → Nat
  | .DO => 0 | .PO => 1 | .FA => 2 | .OOA => 3 | .DUP => 4 | .PUD => 5
  | .LDO_R => 6 | .LPO_R => 7 | .LDO_P => 8 | .LPO_P => 9

/-- The order of deny-overrides: NA < IP < P < IDP < D and NA < ID < IDP. -/
def leDO : V6 → V6 → Bool
  | .NA, _ => true
  | _, .D => true
  | .IP, .IP => true | .IP, .P => true | .IP, .IDP => true
  | .ID, .ID => true | .ID, .IDP => true
  | .P, .P => true | .P, .IDP => true
  | .IDP, .IDP => true
  | _, _ => false

/-- Join of the deny-overrides order (XACML 3.0, Appendix C.2). -/
def joinDO : V6 → V6 → V6
  | .NA, y => y
  | x, .NA => x
  | .D, _ => .D
  | _, .D => .D
  | .IDP, _ => .IDP
  | _, .IDP => .IDP
  | .P, .ID => .IDP
  | .ID, .P => .IDP
  | .IP, .ID => .IDP
  | .ID, .IP => .IDP
  | .P, _ => .P
  | _, .P => .P
  | .IP, .IP => .IP
  | .ID, .ID => .ID

/-- Permit-overrides is the mirror image. -/
def joinPO (a b : V6) : V6 := swap (joinDO (swap a) (swap b))

/-- `leDO` is a partial order and `joinDO` is its least upper bound. -/
theorem leDO_refl : ∀ a, leDO a a = true := by decide
theorem leDO_trans : ∀ a b c, leDO a b = true → leDO b c = true → leDO a c = true := by decide
theorem leDO_antisymm : ∀ a b, leDO a b = true → leDO b a = true → a = b := by decide
theorem joinDO_is_lub :
    ∀ a b c, leDO (joinDO a b) c = true ↔ (leDO a c = true ∧ leDO b c = true) := by decide

/-- First-applicable keeps the leftmost value that is not NA. -/
def faOp (x y : V6) : V6 := if x = .NA then y else x

/-- Contribution map of a family on values (the identity for the six 3.0 algorithms, a
chain map for the four legacy forms). -/
def gV : Alg → V6 → V6
  | .LDO_R, .ID => .IDP
  | .LPO_R, .IP => .IDP
  | .LDO_P, .IP => .D | .LDO_P, .ID => .D | .LDO_P, .IDP => .D
  | .LPO_P, .IP => .IDP | .LPO_P, .ID => .IDP
  | _, x => x

/-- Position of a value in the chain of a legacy family. -/
def rk : Alg → V6 → Nat
  | .LDO_R, .NA => 0 | .LDO_R, .IP => 1 | .LDO_R, .P => 2 | .LDO_R, .IDP => 3 | .LDO_R, .D => 4
  | .LPO_R, .NA => 0 | .LPO_R, .ID => 1 | .LPO_R, .D => 2 | .LPO_R, .IDP => 3 | .LPO_R, .P => 4
  | .LDO_P, .NA => 0 | .LDO_P, .P => 1 | .LDO_P, .D => 2
  | .LPO_P, .NA => 0 | .LPO_P, .IDP => 1 | .LPO_P, .D => 2 | .LPO_P, .P => 3
  | _, _ => 0

/-- Maximum of a legacy chain (the left argument wins a tie, as in `u1_algebra._chain`). -/
def chainMax (a : Alg) (x y : V6) : V6 :=
  let x' := gV a x
  let y' := gV a y
  if rk a x' ≥ rk a y' then x' else y'

/-- The monoid operation on values. -/
def opV : Alg → V6 → V6 → V6
  | .DO, x, y => joinDO x y
  | .PUD, x, y => joinDO x y
  | .PO, x, y => joinPO x y
  | .DUP, x, y => joinPO x y
  | .FA, x, y => faOp x y
  | .OOA, x, _ => x
  | a, x, y => chainMax a x y

/-- Junk states are read as "none applicable" by only-one-applicable. -/
def ooaNorm : St → St
  | .v _ => .n | s => s

/-- only-one-applicable: `n` is the unit, any two other states give the error state. -/
def ooaOp (a b : St) : St :=
  match ooaNorm a, ooaNorm b with
  | .n, y => y
  | x, .n => x
  | _, _ => .e

/-- The operation ⊕ₐ of a family on the 14-state domain. -/
def op (a : Alg) (x y : St) : St :=
  match a with
  | .OOA => ooaOp x y
  | _ => .v (opV a x.toV y.toV)

/-- The unit 1ₐ. -/
def unit : Alg → St
  | .OOA => .n | _ => .v .NA

/-- The contribution γₐ(t, v) of a child with target value t and value v. -/
def gamma (a : Alg) (t : T3) (v : V6) : St :=
  match a with
  | .OOA => match t with
    | .F => .n | .U => .e | .T => .one v
  | _ => .v (gV a v)

/-- The collapses of Proposition 6. -/
def kappaP (v : V6) : V6 := if v = .P then .P else .D
def kappaD (v : V6) : V6 := if v = .D then .D else .P

/-- The finalisation φₐ. -/
def final (a : Alg) (s : St) : V6 :=
  match a with
  | .OOA => match s with
    | .n => .NA | .e => .IDP | .one x => x | .v _ => .NA
  | .DUP => kappaP s.toV
  | .PUD => kappaD s.toV
  | _ => s.toV

/-- The state space Sₐ inside the 14-state domain. -/
def carrier (a : Alg) (s : St) : Bool :=
  match a, s with
  | .OOA, .n => true | .OOA, .e => true | .OOA, .one _ => true | .OOA, .v _ => false
  | .LDO_R, .v x => x != .ID
  | .LPO_R, .v x => x != .IP
  | .LDO_P, .v x => x == .NA || x == .P || x == .D
  | .LPO_P, .v x => x == .NA || x == .IDP || x == .D || x == .P
  | _, .v _ => true
  | _, _ => false

/-- Absorbing states (last column of Table 1). -/
def absorbing (a : Alg) (s : St) : Bool :=
  match a, s with
  | .DO, .v .D => true | .PUD, .v .D => true
  | .PO, .v .P => true | .DUP, .v .P => true
  | .FA, .v x => x != .NA
  | .OOA, .e => true
  | .LDO_R, .v .D => true | .LDO_P, .v .D => true
  | .LPO_R, .v .P => true | .LPO_P, .v .P => true
  | _, _ => false

/-- "This child ends a document-order evaluation": the absorbing states, and for
only-one-applicable every state other than `n` (`walk_abs` of `u1_algebra`). -/
def walkAbs (a : Alg) (s : St) : Bool :=
  match a with
  | .OOA => carrier .OOA s && s != .n
  | _ => absorbing a s

/-- Definition 2: a family is NA-strict when φₐ(1ₐ) = NA. -/
def naStrict (a : Alg) : Bool := final a (unit a) == .NA

/-- A child as the combining algorithm sees it: (target value, value). -/
abbrev ChildInput := T3 × V6

/-- Fold of a sequence of states. -/
def foldSt (a : Alg) (ss : List St) : St := ss.foldl (op a) (unit a)

/-- Definition 1: comb_a = φ_a(γ_a(t₁, v₁) ⊕ … ⊕ γ_a(t_m, v_m)). -/
def comb (a : Alg) (xs : List ChildInput) : V6 :=
  final a (foldSt a (xs.map fun c => gamma a c.1 c.2))

/-! ## Lemma 1, part 1: the monoid axioms -/

/-- (F1) ⊕ₐ is associative — on the whole 14-state domain, for all ten families. -/
theorem op_assoc : ∀ (a : Alg) (x y z : St), op a (op a x y) z = op a x (op a y z) := by
  decide +kernel

/-- Sₐ is closed under ⊕ₐ; in fact every product lies in Sₐ. -/
theorem carrier_op : ∀ (a : Alg) (x y : St), carrier a (op a x y) = true := by decide +kernel

theorem carrier_unit : ∀ a : Alg, carrier a (unit a) = true := by decide

/-- Every contribution lies in Sₐ. -/
theorem carrier_gamma : ∀ (a : Alg) (t : T3) (v : V6), carrier a (gamma a t v) = true := by
  decide

/-- (F1) 1ₐ is a two-sided unit on Sₐ. -/
theorem op_unit_left : ∀ (a : Alg) (x : St), carrier a x = true → op a (unit a) x = x := by
  decide
theorem op_unit_right : ∀ (a : Alg) (x : St), carrier a x = true → op a x (unit a) = x := by
  decide

/-- (F2) a child whose target is false contributes the unit. -/
theorem gamma_F_NA : ∀ a : Alg, gamma a .F .NA = unit a := by decide

/-- For the nine families other than only-one-applicable, a child of value NA contributes
the unit whatever its target. -/
theorem gamma_NA_unit : ∀ (a : Alg) (t : T3), a ≠ .OOA → gamma a t .NA = unit a := by decide

/-- (F3) the contribution is a function of (t, v) — this is the type of `gamma` — and for
nine families it does not depend on t. -/
theorem gamma_ignores_target :
    ∀ (a : Alg) (t t' : T3) (v : V6), a ≠ .OOA → gamma a t v = gamma a t' v := by decide

/-- Under only-one-applicable the contribution of a child is fixed by its target alone when
the target is F or U. -/
theorem gamma_OOA_target : ∀ v v' : V6,
    gamma .OOA .F v = gamma .OOA .F v' ∧ gamma .OOA .U v = gamma .OOA .U v' := by decide

/-- Table 1, last column: `absorbing a s` holds exactly when s ∈ Sₐ and s ⊕ x = s for
every x ∈ Sₐ. -/
theorem absorbing_iff : ∀ (a : Alg) (s : St),
    absorbing a s = true ↔ (carrier a s = true ∧ ∀ x, carrier a x = true → op a s x = s) := by
  decide +kernel

/-- An absorbing state absorbs every state of the 14-state domain on its right. -/
theorem absorbing_op : ∀ (a : Alg) (s x : St), absorbing a s = true → op a s x = s := by
  decide +kernel

/-- Except for first-applicable, an absorbing state also absorbs on its left. -/
theorem absorbing_op_left :
    ∀ (a : Alg) (s x : St), a ≠ .FA → absorbing a s = true → op a x s = s := by
  decide +kernel

/-- Eight families are NA-strict; deny-unless-permit and permit-unless-deny are not. -/
theorem naStrict_iff : ∀ a : Alg, naStrict a = true ↔ (a ≠ .DUP ∧ a ≠ .PUD) := by decide
theorem final_unit_DUP : final .DUP (unit .DUP) = .D := rfl
theorem final_unit_PUD : final .PUD (unit .PUD) = .P := rfl

/-- The operation is commutative for eight families (all but FA; OOA included). -/
theorem op_comm : ∀ (a : Alg) (x y : St), a ≠ .FA → op a x y = op a y x := by decide +kernel

/-- Join-style families are idempotent on their state space. -/
theorem op_idem : ∀ (a : Alg) (x : St), a ≠ .OOA → carrier a x = true → op a x x = x := by
  decide

/-! ### Consequences for folds -/

theorem foldl_op_carrier (a : Alg) (ss : List St) (s : St) (hs : carrier a s = true) :
    carrier a (ss.foldl (op a) s) = true := by
  induction ss generalizing s with
  | nil => simpa using hs
  | cons x xs ih => exact ih _ (carrier_op a s x)

theorem foldSt_carrier (a : Alg) (ss : List St) : carrier a (foldSt a ss) = true :=
  foldl_op_carrier a ss _ (carrier_unit a)

theorem foldl_op_assoc (a : Alg) (ss : List St) (s t : St) :
    ss.foldl (op a) (op a s t) = op a s (ss.foldl (op a) t) := by
  induction ss generalizing t with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [op_assoc, ih]

/-- The fold of a concatenation is the product of the folds (the fact behind split pages). -/
theorem foldSt_append (a : Alg) (xs ys : List St) :
    foldSt a (xs ++ ys) = op a (foldSt a xs) (foldSt a ys) := by
  unfold foldSt
  rw [List.foldl_append]
  have h : xs.foldl (op a) (unit a) = op a (xs.foldl (op a) (unit a)) (unit a) :=
    (op_unit_right a _ (foldl_op_carrier a xs _ (carrier_unit a))).symm
  rw [h, foldl_op_assoc]
  rw [op_unit_right a _ (foldl_op_carrier a xs _ (carrier_unit a))]

theorem foldSt_cons (a : Alg) (x : St) (xs : List St) (hx : carrier a x = true) :
    foldSt a (x :: xs) = op a x (foldSt a xs) := by
  have h := foldSt_append a [x] xs
  simp only [List.singleton_append] at h
  rw [h]
  congr 1
  exact op_unit_left a x hx

theorem foldSt_nil (a : Alg) : foldSt a [] = unit a := rfl

theorem foldSt_singleton (a : Alg) (x : St) (hx : carrier a x = true) : foldSt a [x] = x :=
  op_unit_left a x hx

/-! ## Lemma 1, part 2: split-page re-bracketing invariance

A layout is any nested arrangement of split pages over a sequence of children: a leaf is
the contribution of one child, a node is a split page.  Whatever the arrangement (binary,
k-ary, unbalanced), the state of a page is the fold of the flat sequence. -/

mutual
inductive Lay | leaf (s : St) | node (kids : Lays)
inductive Lays | nil | cons (h : Lay) (t : Lays)
end

mutual
/-- State of a layout vertex: a leaf is its own contribution, a split page the fold of the
states of its slots. -/
def Lay.state (a : Alg) : Lay → St
  | .leaf s => s
  | .node ks => foldSt a (Lays.states a ks)
def Lays.states (a : Alg) : Lays → List St
  | .nil => []
  | .cons h t => Lay.state a h :: Lays.states a t
end

mutual
/-- The children below a layout vertex, in document order. -/
def Lay.leaves : Lay → List St
  | .leaf s => [s]
  | .node ks => Lays.leaves ks
def Lays.leaves : Lays → List St
  | .nil => []
  | .cons h t => Lay.leaves h ++ Lays.leaves t
end

mutual
/-- Every leaf is a state of the family. -/
def Lay.ok (a : Alg) : Lay → Bool
  | .leaf s => carrier a s
  | .node ks => Lays.ok a ks
def Lays.ok (a : Alg) : Lays → Bool
  | .nil => true
  | .cons h t => Lay.ok a h && Lays.ok a t
end

theorem Lay.state_carrier (a : Alg) (t : Lay) (h : t.ok a = true) : carrier a (t.state a) = true := by
  cases t with
  | leaf s => simpa [Lay.ok, Lay.state] using h
  | node ks => simp only [Lay.state]; exact foldSt_carrier a _

mutual
/-- **Split-page re-bracketing invariance.**  The state of any nested layout equals the
fold of its leaves taken in order. -/
theorem Lay.rebracket (a : Alg) : (t : Lay) → t.ok a = true → t.state a = foldSt a t.leaves
  | .leaf s, h => by
      simp only [Lay.state, Lay.leaves]
      exact (foldSt_singleton a s (by simpa [Lay.ok] using h)).symm
  | .node ks, h => by
      simp only [Lay.state, Lay.leaves]
      exact Lays.rebracket a ks (by simpa [Lay.ok] using h)
theorem Lays.rebracket (a : Alg) :
    (ks : Lays) → ks.ok a = true → foldSt a (ks.states a) = foldSt a ks.leaves
  | .nil, _ => rfl
  | .cons h t, hk => by
      have hk' : Lay.ok a h = true ∧ Lays.ok a t = true := by simpa [Lays.ok] using hk
      simp only [Lays.states, Lays.leaves]
      rw [foldSt_cons a _ _ (Lay.state_carrier a h hk'.1), foldSt_append,
        Lay.rebracket a h hk'.1, Lays.rebracket a t hk'.2]
end

/-- Two layouts over the same children have the same state: the index may be re-bracketed
freely (fan-out 2, fan-out k, or mixed) without changing any fold. -/
theorem Lay.layout_irrelevant (a : Alg) (t₁ t₂ : Lay) (h₁ : t₁.ok a = true) (h₂ : t₂.ok a = true)
    (h : t₁.leaves = t₂.leaves) : t₁.state a = t₂.state a := by
  rw [Lay.rebracket a t₁ h₁, Lay.rebracket a t₂ h₂, h]

/-! ## Lemma 1, part 3: the folds are the pseudo-code of XACML 3.0 Appendix C

Each algorithm of Appendix C is transcribed as the sequential loop of the standard: the
flags are the loop variables, a `return` inside the loop is an early exit.  The theorems
hold for child sequences of every length (U1 checked lengths up to four). -/

/-- Value-level fold of the nine families whose contribution ignores the target. -/
def combV (a : Alg) (vs : List V6) : V6 := vs.foldl (fun acc v => opV a acc (gV a v)) .NA

theorem foldl_values (a : Alg) (h : a ≠ .OOA) (xs : List ChildInput) (acc : V6) :
    (xs.map fun c => gamma a c.1 c.2).foldl (op a) (.v acc)
      = .v ((xs.map (·.2)).foldl (fun acc v => opV a acc (gV a v)) acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have step : op a (.v acc) (gamma a c.1 c.2) = .v (opV a acc (gV a c.2)) := by
      cases a <;> first | exact absurd rfl h | rfl
    rw [step, ih]

theorem unit_eq_NA (a : Alg) (h : a ≠ .OOA) : unit a = .v .NA := by
  cases a <;> first | exact absurd rfl h | rfl

theorem foldSt_values (a : Alg) (h : a ≠ .OOA) (xs : List ChildInput) :
    foldSt a (xs.map fun c => gamma a c.1 c.2) = .v (combV a (xs.map (·.2))) := by
  unfold foldSt combV
  rw [unit_eq_NA a h, foldl_values a h]

/-- For the nine value-level families the combined value is φ of the value-level fold. -/
theorem comb_eq_combV (a : Alg) (h : a ≠ .OOA) (xs : List ChildInput) :
    comb a xs = final a (.v (combV a (xs.map (·.2)))) := by
  unfold comb; rw [foldSt_values a h]

theorem foldl_fixed {α β} (f : α → β → α) (top : α) (h : ∀ b, f top b = top) (l : List β) :
    l.foldl f top = top := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons, h, ih]

/-! ### C.2 Deny-overrides (and C.3, the ordered variant, which has the same pseudo-code) -/

def c2Fin (errD errP errDP permit : Bool) : V6 :=
  if errDP then .IDP
  else if errD && (errP || permit) then .IDP
  else if errD then .ID
  else if permit then .P
  else if errP then .IP
  else .NA

/-- The loop of C.2; the four flags are `atLeastOneErrorD`, `atLeastOneErrorP`,
`atLeastOneErrorDP` and `atLeastOnePermit`. -/
def c2Loop (errD errP errDP permit : Bool) : List V6 → V6
  | [] => c2Fin errD errP errDP permit
  | .D :: _ => .D
  | .P :: ds => c2Loop errD errP errDP true ds
  | .NA :: ds => c2Loop errD errP errDP permit ds
  | .ID :: ds => c2Loop true errP errDP permit ds
  | .IP :: ds => c2Loop errD true errDP permit ds
  | .IDP :: ds => c2Loop errD errP true permit ds

/-- `denyOverridesCombiningAlgorithm` of Appendix C.2. -/
def c2 (ds : List V6) : V6 := c2Loop false false false false ds

theorem c2_step : ∀ eD eP eDP p : Bool,
    joinDO (c2Fin eD eP eDP p) .NA = c2Fin eD eP eDP p ∧
    joinDO (c2Fin eD eP eDP p) .P = c2Fin eD eP eDP true ∧
    joinDO (c2Fin eD eP eDP p) .ID = c2Fin true eP eDP p ∧
    joinDO (c2Fin eD eP eDP p) .IP = c2Fin eD true eDP p ∧
    joinDO (c2Fin eD eP eDP p) .IDP = c2Fin eD eP true p ∧
    joinDO (c2Fin eD eP eDP p) .D = .D := by decide

theorem joinDO_D_left : ∀ v, joinDO .D v = .D := by decide

theorem c2Loop_eq (ds : List V6) : ∀ eD eP eDP p : Bool,
    c2Loop eD eP eDP p ds = ds.foldl joinDO (c2Fin eD eP eDP p) := by
  induction ds with
  | nil => intros; rfl
  | cons d ds ih =>
    intro eD eP eDP p
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := c2_step eD eP eDP p
    cases d <;> simp only [c2Loop, List.foldl_cons]
    · rw [ih, h0]
    · rw [ih, h1]
    · rw [h5, foldl_fixed joinDO .D joinDO_D_left]
    · rw [ih, h3]
    · rw [ih, h2]
    · rw [ih, h4]

theorem gV_id : ∀ (a : Alg) (v : V6),
    (a = .DO ∨ a = .PO ∨ a = .FA ∨ a = .OOA ∨ a = .DUP ∨ a = .PUD) → gV a v = v := by decide

theorem combV_DO (vs : List V6) : combV .DO vs = vs.foldl joinDO .NA := by
  unfold combV
  have h : (fun acc v => opV .DO acc (gV .DO v)) = joinDO := by
    funext acc v
    rw [gV_id .DO v (by simp)]
    rfl
  rw [h]

theorem combV_PUD (vs : List V6) : combV .PUD vs = vs.foldl joinDO .NA := by
  unfold combV
  have h : (fun acc v => opV .PUD acc (gV .PUD v)) = joinDO := by
    funext acc v
    rw [gV_id .PUD v (by simp)]
    rfl
  rw [h]

theorem combV_PO (vs : List V6) : combV .PO vs = vs.foldl joinPO .NA := by
  unfold combV
  have h : (fun acc v => opV .PO acc (gV .PO v)) = joinPO := by
    funext acc v
    rw [gV_id .PO v (by simp)]
    rfl
  rw [h]

theorem combV_DUP (vs : List V6) : combV .DUP vs = vs.foldl joinPO .NA := by
  unfold combV
  have h : (fun acc v => opV .DUP acc (gV .DUP v)) = joinPO := by
    funext acc v
    rw [gV_id .DUP v (by simp)]
    rfl
  rw [h]

theorem combV_FA (vs : List V6) : combV .FA vs = vs.foldl faOp .NA := by
  unfold combV
  have h : (fun acc v => opV .FA acc (gV .FA v)) = faOp := by
    funext acc v
    rw [gV_id .FA v (by simp)]
    rfl
  rw [h]

/-- **Lemma 1, C.2 / C.3.**  The deny-overrides fold is the pseudo-code of Appendix C.2 on
every sequence of child values. -/
theorem comb_DO_eq_C2 (xs : List ChildInput) : comb .DO xs = c2 (xs.map (·.2)) := by
  rw [comb_eq_combV .DO (by decide), combV_DO]
  show (xs.map (·.2)).foldl joinDO .NA = c2 (xs.map (·.2))
  unfold c2; rw [c2Loop_eq]; rfl

/-! ### C.4 Permit-overrides (and C.5) -/

def c4Fin (errD errP errDP deny : Bool) : V6 :=
  if errDP then .IDP
  else if errP && (errD || deny) then .IDP
  else if errP then .IP
  else if deny then .D
  else if errD then .ID
  else .NA

def c4Loop (errD errP errDP deny : Bool) : List V6 → V6
  | [] => c4Fin errD errP errDP deny
  | .P :: _ => .P
  | .D :: ds => c4Loop errD errP errDP true ds
  | .NA :: ds => c4Loop errD errP errDP deny ds
  | .ID :: ds => c4Loop true errP errDP deny ds
  | .IP :: ds => c4Loop errD true errDP deny ds
  | .IDP :: ds => c4Loop errD errP true deny ds

/-- `permitOverridesCombiningAlgorithm` of Appendix C.4. -/
def c4 (ds : List V6) : V6 := c4Loop false false false false ds

theorem c4_step : ∀ eD eP eDP d : Bool,
    joinPO (c4Fin eD eP eDP d) .NA = c4Fin eD eP eDP d ∧
    joinPO (c4Fin eD eP eDP d) .D = c4Fin eD eP eDP true ∧
    joinPO (c4Fin eD eP eDP d) .ID = c4Fin true eP eDP d ∧
    joinPO (c4Fin eD eP eDP d) .IP = c4Fin eD true eDP d ∧
    joinPO (c4Fin eD eP eDP d) .IDP = c4Fin eD eP true d ∧
    joinPO (c4Fin eD eP eDP d) .P = .P := by decide

theorem joinPO_P_left : ∀ v, joinPO .P v = .P := by decide

theorem c4Loop_eq (ds : List V6) : ∀ eD eP eDP d : Bool,
    c4Loop eD eP eDP d ds = ds.foldl joinPO (c4Fin eD eP eDP d) := by
  induction ds with
  | nil => intros; rfl
  | cons x ds ih =>
    intro eD eP eDP d
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := c4_step eD eP eDP d
    cases x <;> simp only [c4Loop, List.foldl_cons]
    · rw [ih, h0]
    · rw [h5, foldl_fixed joinPO .P joinPO_P_left]
    · rw [ih, h1]
    · rw [ih, h3]
    · rw [ih, h2]
    · rw [ih, h4]

/-- **Lemma 1, C.4 / C.5.** -/
theorem comb_PO_eq_C4 (xs : List ChildInput) : comb .PO xs = c4 (xs.map (·.2)) := by
  rw [comb_eq_combV .PO (by decide), combV_PO]
  show (xs.map (·.2)).foldl joinPO .NA = c4 (xs.map (·.2))
  unfold c4; rw [c4Loop_eq]; rfl

/-! ### C.6 Deny-unless-permit and C.7 Permit-unless-deny -/

/-- Appendix C.6: return Permit at the first Permit, otherwise Deny. -/
def c6 : List V6 → V6
  | [] => .D
  | d :: ds => if d = .P then .P else c6 ds

/-- Appendix C.7: return Deny at the first Deny, otherwise Permit. -/
def c7 : List V6 → V6
  | [] => .P
  | d :: ds => if d = .D then .D else c7 ds

theorem joinPO_eq_P : ∀ a b, joinPO a b = .P ↔ (a = .P ∨ b = .P) := by decide
theorem joinDO_eq_D : ∀ a b, joinDO a b = .D ↔ (a = .D ∨ b = .D) := by decide

theorem kappaP_foldl (vs : List V6) (acc : V6) :
    kappaP (vs.foldl joinPO acc) = if acc = .P then .P else c6 vs := by
  induction vs generalizing acc with
  | nil => cases acc <;> rfl
  | cons d ds ih =>
    simp only [List.foldl_cons, c6]
    rw [ih]
    by_cases ha : acc = .P
    · simp [ha, (joinPO_eq_P _ _).2 (Or.inl rfl)]
    · by_cases hd : d = .P
      · simp [ha, hd, (joinPO_eq_P _ _).2 (Or.inr rfl)]
      · have : joinPO acc d ≠ .P := fun h => by
          rcases (joinPO_eq_P _ _).1 h with h | h
          · exact ha h
          · exact hd h
        simp [ha, hd, this]

theorem kappaD_foldl (vs : List V6) (acc : V6) :
    kappaD (vs.foldl joinDO acc) = if acc = .D then .D else c7 vs := by
  induction vs generalizing acc with
  | nil => cases acc <;> rfl
  | cons d ds ih =>
    simp only [List.foldl_cons, c7]
    rw [ih]
    by_cases ha : acc = .D
    · simp [ha, (joinDO_eq_D _ _).2 (Or.inl rfl)]
    · by_cases hd : d = .D
      · simp [ha, hd, (joinDO_eq_D _ _).2 (Or.inr rfl)]
      · have : joinDO acc d ≠ .D := fun h => by
          rcases (joinDO_eq_D _ _).1 h with h | h
          · exact ha h
          · exact hd h
        simp [ha, hd, this]

/-- **Lemma 1, C.6.** -/
theorem comb_DUP_eq_C6 (xs : List ChildInput) : comb .DUP xs = c6 (xs.map (·.2)) := by
  rw [comb_eq_combV .DUP (by decide), combV_DUP]
  show kappaP ((xs.map (·.2)).foldl joinPO .NA) = c6 (xs.map (·.2))
  rw [kappaP_foldl]; simp

/-- **Lemma 1, C.7.** -/
theorem comb_PUD_eq_C7 (xs : List ChildInput) : comb .PUD xs = c7 (xs.map (·.2)) := by
  rw [comb_eq_combV .PUD (by decide), combV_PUD]
  show kappaD ((xs.map (·.2)).foldl joinDO .NA) = c7 (xs.map (·.2))
  rw [kappaD_foldl]; simp

/-! ### C.8 First-applicable -/

/-- Appendix C.8: the first decision that is not NotApplicable. -/
def c8 : List V6 → V6
  | [] => .NA
  | .NA :: ds => c8 ds
  | .D :: _ => .D
  | .P :: _ => .P
  | .IP :: _ => .IP
  | .ID :: _ => .ID
  | .IDP :: _ => .IDP

theorem faOp_fixed : ∀ a b : V6, a ≠ .NA → faOp a b = a := by decide

theorem faOp_foldl (vs : List V6) (acc : V6) :
    vs.foldl faOp acc = if acc = .NA then c8 vs else acc := by
  induction vs generalizing acc with
  | nil => cases acc <;> rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases acc <;> cases d <;> rfl

/-- **Lemma 1, C.8.** -/
theorem comb_FA_eq_C8 (xs : List ChildInput) : comb .FA xs = c8 (xs.map (·.2)) := by
  rw [comb_eq_combV .FA (by decide), combV_FA]
  show (xs.map (·.2)).foldl faOp .NA = c8 (xs.map (·.2))
  rw [faOp_foldl]; rfl

/-! ### C.9 Only-one-applicable -/

/-- The loop of C.9: `sel` is `selectedPolicy` (`none` while `atLeastOne` is false).  The
child is seen through `isApplicable` (its target value) and, for the selected one,
`evaluate` (its value). -/
def c9Loop (sel : Option V6) : List ChildInput → V6
  | [] => match sel with
    | none => .NA
    | some v => v
  | (.U, _) :: _ => .IDP
  | (.T, v) :: cs => match sel with
    | some _ => .IDP
    | none => c9Loop (some v) cs
  | (.F, _) :: cs => c9Loop sel cs

/-- `onlyOneApplicablePolicyPolicyCombiningAlogrithm` of Appendix C.9. -/
def c9 (cs : List ChildInput) : V6 := c9Loop none cs

/-- What the loop returns from a given fold state. -/
def c9St (s : St) (cs : List ChildInput) : V6 :=
  match s with
  | .n => c9Loop none cs
  | .one v => c9Loop (some v) cs
  | _ => .IDP

theorem c9Loop_some_T (w v : V6) (cs : List ChildInput) : c9Loop (some w) ((.T, v) :: cs) = .IDP := rfl

theorem c9_fold (cs : List ChildInput) : ∀ s : St, carrier .OOA s = true →
    final .OOA ((cs.map fun c => gamma .OOA c.1 c.2).foldl (op .OOA) s) = c9St s cs := by
  induction cs with
  | nil => intro s hs; cases s <;> first | rfl | simp [carrier] at hs
  | cons c cs ih =>
    intro s hs
    obtain ⟨t, v⟩ := c
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (carrier_op .OOA _ _)]
    cases s with
    | v x => simp [carrier] at hs
    | n => cases t <;> rfl
    | e => cases t <;> rfl
    | one w => cases t <;> rfl

/-- **Lemma 1, C.9.**  The only-one-applicable fold over (target value, value) pairs is the
pseudo-code of Appendix C.9 on every sequence of children. -/
theorem comb_OOA_eq_C9 (xs : List ChildInput) : comb .OOA xs = c9 xs := by
  unfold comb foldSt
  rw [c9_fold xs (unit .OOA) (by decide)]
  rfl

/-! ### C.10 – C.13 Legacy algorithms

The legacy pseudo-code returns a plain Indeterminate, so agreement is stated on the
reported decision `phi4`.  A rule that is Indeterminate with effect Deny (Permit) is the
value I{D} (I{P}); I{DP} counts for both. -/

theorem foldl_congr_step {α β} (f g : α → β → α) (h : ∀ a b, f a b = g a b) (l : List β) (a : α) :
    l.foldl f a = l.foldl g a := by
  have : f = g := by funext a b; exact h a b
  rw [this]

/-- C.10, rule-combining: flags `atLeastOneError`, `potentialDeny`, `atLeastOnePermit`. -/
def c10rFin (err pot permit : Bool) : D4 :=
  if pot then .I else if permit then .P else if err then .I else .NA

def c10rLoop (err pot permit : Bool) : List V6 → D4
  | [] => c10rFin err pot permit
  | .D :: _ => .D
  | .P :: ds => c10rLoop err pot true ds
  | .NA :: ds => c10rLoop err pot permit ds
  | .IP :: ds => c10rLoop true pot permit ds
  | .ID :: ds => c10rLoop true true permit ds
  | .IDP :: ds => c10rLoop true true permit ds

/-- Legacy `denyOverridesRuleCombiningAlgorithm` (C.10; C.11 is its ordered variant). -/
def c10r (ds : List V6) : D4 := c10rLoop false false false ds

/-- The chain state that the flags of C.10 encode. -/
def c10rSt (err pot permit : Bool) : V6 :=
  if pot then .IDP else if permit then .P else if err then .IP else .NA

theorem c10r_step : ∀ e q p : Bool,
    c10rFin e q p = phi4 (c10rSt e q p) ∧
    opV .LDO_R (c10rSt e q p) (gV .LDO_R .NA) = c10rSt e q p ∧
    opV .LDO_R (c10rSt e q p) (gV .LDO_R .P) = c10rSt e q true ∧
    opV .LDO_R (c10rSt e q p) (gV .LDO_R .IP) = c10rSt true q p ∧
    opV .LDO_R (c10rSt e q p) (gV .LDO_R .ID) = c10rSt true true p ∧
    opV .LDO_R (c10rSt e q p) (gV .LDO_R .IDP) = c10rSt true true p ∧
    opV .LDO_R (c10rSt e q p) (gV .LDO_R .D) = .D := by decide

theorem c10rLoop_eq (ds : List V6) : ∀ e q p : Bool,
    c10rLoop e q p ds = phi4 (ds.foldl (fun acc v => opV .LDO_R acc (gV .LDO_R v)) (c10rSt e q p)) := by
  induction ds with
  | nil => intro e q p; exact (c10r_step e q p).1
  | cons d ds ih =>
    intro e q p
    obtain ⟨_, h0, h1, h2, h3, h4, h5⟩ := c10r_step e q p
    cases d <;> simp only [c10rLoop, List.foldl_cons]
    · rw [ih, h0]
    · rw [ih, h1]
    · rw [h5, foldl_fixed (fun acc v => opV .LDO_R acc (gV .LDO_R v)) V6.D (by decide)]; rfl
    · rw [ih, h2]
    · rw [ih, h3]
    · rw [ih, h4]

/-- **Lemma 1, C.10 / C.11 (rules).** -/
theorem comb_LDO_R_eq_C10 (xs : List ChildInput) :
    phi4 (comb .LDO_R xs) = c10r (xs.map (·.2)) := by
  rw [comb_eq_combV .LDO_R (by decide)]
  show phi4 (combV .LDO_R (xs.map (·.2))) = _
  unfold c10r combV; rw [c10rLoop_eq]; rfl

/-- C.12, rule-combining: flags `atLeastOneError`, `potentialPermit`, `atLeastOneDeny`. -/
def c12rFin (err pot deny : Bool) : D4 :=
  if pot then .I else if deny then .D else if err then .I else .NA

def c12rLoop (err pot deny : Bool) : List V6 → D4
  | [] => c12rFin err pot deny
  | .P :: _ => .P
  | .D :: ds => c12rLoop err pot true ds
  | .NA :: ds => c12rLoop err pot deny ds
  | .ID :: ds => c12rLoop true pot deny ds
  | .IP :: ds => c12rLoop true true deny ds
  | .IDP :: ds => c12rLoop true true deny ds

/-- Legacy `permitOverridesRuleCombiningAlgorithm` (C.12; C.13 is its ordered variant). -/
def c12r (ds : List V6) : D4 := c12rLoop false false false ds

def c12rSt (err pot deny : Bool) : V6 :=
  if pot then .IDP else if deny then .D else if err then .ID else .NA

theorem c12r_step : ∀ e q d : Bool,
    c12rFin e q d = phi4 (c12rSt e q d) ∧
    opV .LPO_R (c12rSt e q d) (gV .LPO_R .NA) = c12rSt e q d ∧
    opV .LPO_R (c12rSt e q d) (gV .LPO_R .D) = c12rSt e q true ∧
    opV .LPO_R (c12rSt e q d) (gV .LPO_R .ID) = c12rSt true q d ∧
    opV .LPO_R (c12rSt e q d) (gV .LPO_R .IP) = c12rSt true true d ∧
    opV .LPO_R (c12rSt e q d) (gV .LPO_R .IDP) = c12rSt true true d ∧
    opV .LPO_R (c12rSt e q d) (gV .LPO_R .P) = .P := by decide

theorem c12rLoop_eq (ds : List V6) : ∀ e q d : Bool,
    c12rLoop e q d ds = phi4 (ds.foldl (fun acc v => opV .LPO_R acc (gV .LPO_R v)) (c12rSt e q d)) := by
  induction ds with
  | nil => intro e q d; exact (c12r_step e q d).1
  | cons x ds ih =>
    intro e q d
    obtain ⟨_, h0, h1, h2, h3, h4, h5⟩ := c12r_step e q d
    cases x <;> simp only [c12rLoop, List.foldl_cons]
    · rw [ih, h0]
    · rw [h5, foldl_fixed (fun acc v => opV .LPO_R acc (gV .LPO_R v)) V6.P (by decide)]; rfl
    · rw [ih, h1]
    · rw [ih, h3]
    · rw [ih, h2]
    · rw [ih, h4]

/-- **Lemma 1, C.12 / C.13 (rules).** -/
theorem comb_LPO_R_eq_C12 (xs : List ChildInput) :
    phi4 (comb .LPO_R xs) = c12r (xs.map (·.2)) := by
  rw [comb_eq_combV .LPO_R (by decide)]
  show phi4 (combV .LPO_R (xs.map (·.2))) = _
  unfold c12r combV; rw [c12rLoop_eq]; rfl

/-- C.10, policy-combining: an Indeterminate policy returns Deny at once. -/
def c10pLoop (permit : Bool) : List V6 → D4
  | [] => if permit then .P else .NA
  | .D :: _ => .D
  | .IP :: _ => .D
  | .ID :: _ => .D
  | .IDP :: _ => .D
  | .P :: ds => c10pLoop true ds
  | .NA :: ds => c10pLoop permit ds

/-- Legacy `denyOverridesPolicyCombiningAlgorithm` (C.10 / C.11, policies). -/
def c10p (ds : List V6) : D4 := c10pLoop false ds

def c10pSt (permit : Bool) : V6 := if permit then .P else .NA

theorem c10p_step : ∀ p : Bool,
    (if p then D4.P else D4.NA) = phi4 (c10pSt p) ∧
    opV .LDO_P (c10pSt p) (gV .LDO_P .NA) = c10pSt p ∧
    opV .LDO_P (c10pSt p) (gV .LDO_P .P) = c10pSt true ∧
    opV .LDO_P (c10pSt p) (gV .LDO_P .D) = .D ∧
    opV .LDO_P (c10pSt p) (gV .LDO_P .IP) = .D ∧
    opV .LDO_P (c10pSt p) (gV .LDO_P .ID) = .D ∧
    opV .LDO_P (c10pSt p) (gV .LDO_P .IDP) = .D := by decide

theorem c10pLoop_eq (ds : List V6) : ∀ p : Bool,
    c10pLoop p ds = phi4 (ds.foldl (fun acc v => opV .LDO_P acc (gV .LDO_P v)) (c10pSt p)) := by
  induction ds with
  | nil => intro p; exact (c10p_step p).1
  | cons d ds ih =>
    intro p
    obtain ⟨_, h0, h1, h2, h3, h4, h5⟩ := c10p_step p
    cases d <;> simp only [c10pLoop, List.foldl_cons]
    · rw [ih, h0]
    · rw [ih, h1]
    · rw [h2, foldl_fixed (fun acc v => opV .LDO_P acc (gV .LDO_P v)) V6.D (by decide)]; rfl
    · rw [h3, foldl_fixed (fun acc v => opV .LDO_P acc (gV .LDO_P v)) V6.D (by decide)]; rfl
    · rw [h4, foldl_fixed (fun acc v => opV .LDO_P acc (gV .LDO_P v)) V6.D (by decide)]; rfl
    · rw [h5, foldl_fixed (fun acc v => opV .LDO_P acc (gV .LDO_P v)) V6.D (by decide)]; rfl

/-- **Lemma 1, C.10 / C.11 (policies).** -/
theorem comb_LDO_P_eq_C10 (xs : List ChildInput) :
    phi4 (comb .LDO_P xs) = c10p (xs.map (·.2)) := by
  rw [comb_eq_combV .LDO_P (by decide)]
  show phi4 (combV .LDO_P (xs.map (·.2))) = _
  unfold c10p combV; rw [c10pLoop_eq]; rfl

/-- C.12, policy-combining: flags `atLeastOneError`, `atLeastOneDeny`. -/
def c12pFin (err deny : Bool) : D4 := if deny then .D else if err then .I else .NA

def c12pLoop (err deny : Bool) : List V6 → D4
  | [] => c12pFin err deny
  | .P :: _ => .P
  | .D :: ds => c12pLoop err true ds
  | .NA :: ds => c12pLoop err deny ds
  | .IP :: ds => c12pLoop true deny ds
  | .ID :: ds => c12pLoop true deny ds
  | .IDP :: ds => c12pLoop true deny ds

/-- Legacy `permitOverridesPolicyCombiningAlgorithm` (C.12 / C.13, policies). -/
def c12p (ds : List V6) : D4 := c12pLoop false false ds

def c12pSt (err deny : Bool) : V6 := if deny then .D else if err then .IDP else .NA

theorem c12p_step : ∀ e d : Bool,
    c12pFin e d = phi4 (c12pSt e d) ∧
    opV .LPO_P (c12pSt e d) (gV .LPO_P .NA) = c12pSt e d ∧
    opV .LPO_P (c12pSt e d) (gV .LPO_P .D) = c12pSt e true ∧
    opV .LPO_P (c12pSt e d) (gV .LPO_P .IP) = c12pSt true d ∧
    opV .LPO_P (c12pSt e d) (gV .LPO_P .ID) = c12pSt true d ∧
    opV .LPO_P (c12pSt e d) (gV .LPO_P .IDP) = c12pSt true d ∧
    opV .LPO_P (c12pSt e d) (gV .LPO_P .P) = .P := by decide

theorem c12pLoop_eq (ds : List V6) : ∀ e d : Bool,
    c12pLoop e d ds = phi4 (ds.foldl (fun acc v => opV .LPO_P acc (gV .LPO_P v)) (c12pSt e d)) := by
  induction ds with
  | nil => intro e d; exact (c12p_step e d).1
  | cons x ds ih =>
    intro e d
    obtain ⟨_, h0, h1, h2, h3, h4, h5⟩ := c12p_step e d
    cases x <;> simp only [c12pLoop, List.foldl_cons]
    · rw [ih, h0]
    · rw [h5, foldl_fixed (fun acc v => opV .LPO_P acc (gV .LPO_P v)) V6.P (by decide)]; rfl
    · rw [ih, h1]
    · rw [ih, h2]
    · rw [ih, h3]
    · rw [ih, h4]

/-- **Lemma 1, C.12 / C.13 (policies).** -/
theorem comb_LPO_P_eq_C12 (xs : List ChildInput) :
    phi4 (comb .LPO_P xs) = c12p (xs.map (·.2)) := by
  rw [comb_eq_combV .LPO_P (by decide)]
  show phi4 (combV .LPO_P (xs.map (·.2))) = _
  unfold c12p combV; rw [c12pLoop_eq]; rfl

/-- **Lemma 1 (the folds are the standard), all ten families, every length.**
The six XACML 3.0 algorithms agree with Appendix C value for value; the four legacy
algorithms agree on the reported decision (their pseudo-code has one Indeterminate). -/
theorem lemma1_appendixC (xs : List ChildInput) :
    comb .DO xs = c2 (xs.map (·.2)) ∧ comb .PO xs = c4 (xs.map (·.2)) ∧
    comb .DUP xs = c6 (xs.map (·.2)) ∧ comb .PUD xs = c7 (xs.map (·.2)) ∧
    comb .FA xs = c8 (xs.map (·.2)) ∧ comb .OOA xs = c9 xs ∧
    phi4 (comb .LDO_R xs) = c10r (xs.map (·.2)) ∧ phi4 (comb .LPO_R xs) = c12r (xs.map (·.2)) ∧
    phi4 (comb .LDO_P xs) = c10p (xs.map (·.2)) ∧ phi4 (comb .LPO_P xs) = c12p (xs.map (·.2)) :=
  ⟨comb_DO_eq_C2 xs, comb_PO_eq_C4 xs, comb_DUP_eq_C6 xs, comb_PUD_eq_C7 xs, comb_FA_eq_C8 xs,
   comb_OOA_eq_C9 xs, comb_LDO_R_eq_C10 xs, comb_LPO_R_eq_C12 xs, comb_LDO_P_eq_C10 xs,
   comb_LPO_P_eq_C12 xs⟩

/-- **Lemma 1 (F1)–(F3), collected.** -/
theorem lemma1_monoid (a : Alg) :
    (∀ x y z, op a (op a x y) z = op a x (op a y z)) ∧
    (∀ x, carrier a x = true → op a (unit a) x = x ∧ op a x (unit a) = x) ∧
    (∀ x y, carrier a (op a x y) = true) ∧ carrier a (unit a) = true ∧
    (∀ t v, carrier a (gamma a t v) = true) ∧
    gamma a .F .NA = unit a :=
  ⟨op_assoc a, fun x hx => ⟨op_unit_left a x hx, op_unit_right a x hx⟩, carrier_op a,
   carrier_unit a, carrier_gamma a, gamma_F_NA a⟩

end CertHier
