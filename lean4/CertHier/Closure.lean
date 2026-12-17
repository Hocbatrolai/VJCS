/-
  CertHier.Closure — Lemma U2.1 (closure-bag encoding and token-cap coarsening)
  (U2, Section 2.1).

  For an order ≤ on patterns and the down-closure ↓x = {c : c ≤ x}:
      (∃ c ∈ S, c ≤ x)  ⟺  ↓x ∩ S ≠ ∅,
  so a set of wildcard patterns is the header constraint "bag ∩ S ≠ ∅" of U1 on the
  derived key whose bag is ↓x; and replacing S by a coarser set S′ (every c ∈ S has some
  c′ ∈ S′ below it) only weakens the constraint.  The lemma needs transitivity and nothing
  else: it holds for every preorder.  Two instances: the prefix order on strings (AWS IAM
  wildcards `prefix*`, key kinds PX / HPX of the wire format) and the ancestor relation of
  a finite entity hierarchy (Cedar `in`, key kind ANC).
-/
import CertHier.Basic

namespace CertHier

section General
variable {α : Type}

/-- A closure bag for the relation `le`: a finite list that holds exactly the elements
below x. -/
def IsDownBag (le : α → α → Prop) (down : α → List α) : Prop := ∀ c x, c ∈ down x ↔ le c x

/-- **Lemma U2.1, encoding.**  A pattern of S lies below x exactly when the closure bag of
x meets S. -/
theorem closure_bag_encoding (le : α → α → Prop) (down : α → List α) (hd : IsDownBag le down)
    (S : List α) (x : α) : (∃ c ∈ S, le c x) ↔ (∃ y, y ∈ down x ∧ y ∈ S) := by
  constructor
  · rintro ⟨c, hc, hle⟩; exact ⟨c, (hd c x).2 hle, hc⟩
  · rintro ⟨y, hy, hS⟩; exact ⟨y, hS, (hd y x).1 hy⟩

/-- S′ is coarser than S: every pattern of S has a pattern of S′ below it. -/
def Coarser (le : α → α → Prop) (S S' : List α) : Prop := ∀ c ∈ S, ∃ c' ∈ S', le c' c

/-- **Lemma U2.1, coarsening.**  If S′ is coarser than S and the closure bag of x meets S,
it meets S′.  Only transitivity is used. -/
theorem closure_bag_coarsening (le : α → α → Prop) (htrans : ∀ a b c, le a b → le b c → le a c)
    (down : α → List α) (hd : IsDownBag le down) (S S' : List α) (hc : Coarser le S S') (x : α)
    (h : ∃ y, y ∈ down x ∧ y ∈ S) : ∃ y, y ∈ down x ∧ y ∈ S' := by
  obtain ⟨y, hy, hS⟩ := h
  obtain ⟨c', hc', hle⟩ := hc y hS
  exact ⟨c', (hd c' x).2 (htrans _ _ _ hle ((hd y x).1 hy)), hc'⟩

/-- The header constraint (key, S) of U1 read on a closure bag: the bag is non-empty and
disjoint from S. -/
def BagViolates (S bag : List α) : Prop := bag ≠ [] ∧ ∀ y ∈ bag, y ∉ S

/-- **Lemma U2.1 as a header constraint.**  For a reflexive relation the closure bag of x
is never empty, and the U1 constraint (key, S) is violated by it exactly when no pattern of
S lies below x.  A violated constraint therefore means "no wildcard of the statement
matches", which is the premise of Lemma 2. -/
theorem closure_constraint (le : α → α → Prop) (hrefl : ∀ a, le a a) (down : α → List α)
    (hd : IsDownBag le down) (S : List α) (x : α) :
    BagViolates S (down x) ↔ ¬ ∃ c ∈ S, le c x := by
  rw [closure_bag_encoding le down hd S x]
  constructor
  · rintro ⟨_, h⟩ ⟨y, hy, hS⟩; exact h y hy hS
  · intro h
    refine ⟨?_, fun y hy hS => h ⟨y, hy, hS⟩⟩
    intro he
    have := (hd x x).2 (hrefl x)
    rw [he] at this; cases this

/-- **Soundness of token-cap coarsening.**  If the coarser constraint (key, S′) is violated
then so is (key, S): a header that stores S′ instead of S seals a slot only when the
original header would, so Lemma 2, Lemma 5 and Theorem 1 apply unchanged. -/
theorem coarsening_sound (le : α → α → Prop) (hrefl : ∀ a, le a a)
    (htrans : ∀ a b c, le a b → le b c → le a c) (down : α → List α) (hd : IsDownBag le down)
    (S S' : List α) (hc : Coarser le S S') (x : α) (h : BagViolates S' (down x)) :
    BagViolates S (down x) := by
  rw [closure_constraint le hrefl down hd] at *
  intro hS
  apply h
  rw [closure_bag_encoding le down hd] at *
  exact closure_bag_coarsening le htrans down hd S S' hc x hS

end General

/-! ## Instance 1: the prefix order (AWS IAM wildcards) -/

section Prefix
variable {β : Type}

/-- All prefixes of a string, the empty one and the string itself included. -/
def prefixes : List β → List (List β)
  | [] => [[]]
  | a :: l => [] :: (prefixes l).map (a :: ·)

theorem mem_prefixes : ∀ (p x : List β), p ∈ prefixes x ↔ p <+: x
  | p, [] => by
    simp only [prefixes, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl⟩
    · rintro ⟨t, ht⟩
      cases p with
      | nil => rfl
      | cons a l => simp at ht
  | [], a :: l => by
    simp only [prefixes, List.mem_cons, true_or, true_iff]
    exact ⟨a :: l, rfl⟩
  | b :: p, a :: l => by
    simp only [prefixes, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨q, hq, he⟩)
      · cases h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        obtain ⟨t, ht⟩ := (mem_prefixes q l).1 hq
        exact ⟨t, by simp [ht]⟩
    · rintro ⟨t, ht⟩
      right
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      exact ⟨p, (mem_prefixes p l).2 ⟨t, ht⟩, rfl⟩

theorem prefix_refl (x : List β) : x <+: x := ⟨[], by simp⟩

theorem prefix_trans (a b c : List β) (h1 : a <+: b) (h2 : b <+: c) : a <+: c := by
  obtain ⟨t, rfl⟩ := h1
  obtain ⟨u, rfl⟩ := h2
  exact ⟨t ++ u, by simp⟩

/-- `prefixes` is the closure bag of the prefix order. -/
theorem prefixes_isDownBag : IsDownBag (fun p x : List β => p <+: x) prefixes := mem_prefixes

/-- **Lemma U2.1 for IAM wildcards.**  Some pattern `p*` of S matches the action x exactly
when the bag of the prefixes of x meets S. -/
theorem iam_wildcard_encoding (S : List (List β)) (x : List β) :
    (∃ p ∈ S, p <+: x) ↔ (∃ y, y ∈ prefixes x ∧ y ∈ S) :=
  closure_bag_encoding _ prefixes prefixes_isDownBag S x

/-- Shortening the prefixes of a header (the token cap) is sound. -/
theorem iam_wildcard_coarsening (S S' : List (List β))
    (hc : ∀ p ∈ S, ∃ p' ∈ S', p' <+: p) (x : List β)
    (h : BagViolates S' (prefixes x)) : BagViolates S (prefixes x) :=
  coarsening_sound _ prefix_refl prefix_trans prefixes prefixes_isDownBag S S' hc x h

/-- The tokens of the PX key of the wire format: `=x` for the value itself and `^p` for
each of its prefixes. -/
inductive Tok (β : Type) | exact (x : List β) | pre (p : List β)
  deriving DecidableEq

/-- A token as a pattern: `=x` matches x only, `^p` matches every string that starts with p. -/
def Tok.matches : Tok β → List β → Prop
  | .exact y, x => y = x
  | .pre p, x => p <+: x

/-- The bag of the PX key for the value x. -/
def pxBag (x : List β) : List (Tok β) := .exact x :: (prefixes x).map .pre

/-- **Lemma U2.1 for the PX key.**  A set of exact and prefix patterns matches x exactly
when the PX bag of x meets it. -/
theorem px_encoding (S : List (Tok β)) (x : List β) :
    (∃ t ∈ S, t.matches x) ↔ (∃ y, y ∈ pxBag x ∧ y ∈ S) := by
  constructor
  · rintro ⟨t, ht, hm⟩
    cases t with
    | exact y =>
      simp only [Tok.matches] at hm; subst hm
      exact ⟨_, by simp [pxBag], ht⟩
    | pre p =>
      simp only [Tok.matches] at hm
      exact ⟨.pre p, by simp [pxBag, mem_prefixes, hm], ht⟩
  · rintro ⟨y, hy, hS⟩
    simp only [pxBag, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨p, hp, rfl⟩
    · exact ⟨_, hS, rfl⟩
    · exact ⟨_, hS, (mem_prefixes p x).1 hp⟩

end Prefix

/-! ## Instance 2: ancestors in a finite hierarchy (Cedar `in`) -/

section Ancestors
variable {ε : Type}

/-- `Anc parents x g`: g is x or an ancestor of x (the entity is in the group). -/
inductive Anc (parents : ε → List ε) : ε → ε → Prop
  | refl (x : ε) : Anc parents x x
  | step {x p g : ε} : p ∈ parents x → Anc parents p g → Anc parents x g

theorem Anc.trans {parents : ε → List ε} {x y z : ε} (h1 : Anc parents x y) (h2 : Anc parents y z) :
    Anc parents x z := by
  induction h1 with
  | refl => exact h2
  | step hp _ ih => exact Anc.step hp (ih h2)

/-- The entity and its ancestors up to n levels (the ANC key of the wire format, computed
from the hierarchy slice of the request). -/
def ancBag (parents : ε → List ε) : Nat → ε → List ε
  | 0, x => [x]
  | n + 1, x => x :: (parents x).flatMap (ancBag parents n)

/-- Ancestors within n levels. -/
inductive AncN (parents : ε → List ε) : Nat → ε → ε → Prop
  | refl (n : Nat) (x : ε) : AncN parents n x x
  | step {n : Nat} {x p g : ε} : p ∈ parents x → AncN parents n p g → AncN parents (n + 1) x g

theorem mem_ancBag (parents : ε → List ε) : ∀ (n : Nat) (x g : ε),
    g ∈ ancBag parents n x ↔ AncN parents n x g
  | 0, x, g => by
    simp only [ancBag, List.mem_singleton]
    constructor
    · rintro rfl; exact AncN.refl 0 g
    · intro h; cases h; rfl
  | n + 1, x, g => by
    simp only [ancBag, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨p, hp, hg⟩)
      · exact AncN.refl _ _
      · exact AncN.step hp ((mem_ancBag parents n p g).1 hg)
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | step hp hrest => exact Or.inr ⟨_, hp, (mem_ancBag parents n _ g).2 hrest⟩

theorem AncN.toAnc {parents : ε → List ε} {n : Nat} {x g : ε} (h : AncN parents n x g) :
    Anc parents x g := by
  induction h with
  | refl => exact Anc.refl _
  | step hp _ ih => exact Anc.step hp ih

/-- The hierarchy has depth at most n: every ancestor is reached within n levels. -/
def DepthLe (parents : ε → List ε) (n : Nat) : Prop := ∀ x g, Anc parents x g → AncN parents n x g

/-- For a hierarchy of depth at most n, `ancBag n` is the closure bag of "is in". -/
theorem ancBag_isDownBag (parents : ε → List ε) (n : Nat) (hdepth : DepthLe parents n) :
    IsDownBag (fun g x => Anc parents x g) (ancBag parents n) := by
  intro g x
  rw [mem_ancBag]
  exact ⟨AncN.toAnc, hdepth x g⟩

/-- **Lemma U2.1 for Cedar.**  `principal in g` holds for some group g of S exactly when the
ancestor bag of the principal meets S. -/
theorem cedar_in_encoding (parents : ε → List ε) (n : Nat) (hdepth : DepthLe parents n)
    (S : List ε) (x : ε) :
    (∃ g ∈ S, Anc parents x g) ↔ (∃ y, y ∈ ancBag parents n x ∧ y ∈ S) :=
  closure_bag_encoding _ _ (ancBag_isDownBag parents n hdepth) S x

/-- Replacing groups by groups that contain them is a sound coarsening for Cedar. -/
theorem cedar_in_coarsening (parents : ε → List ε) (n : Nat) (hdepth : DepthLe parents n)
    (S S' : List ε) (hc : ∀ g ∈ S, ∃ g' ∈ S', Anc parents g g') (x : ε)
    (h : BagViolates S' (ancBag parents n x)) : BagViolates S (ancBag parents n x) :=
  coarsening_sound (fun g x => Anc parents x g) (fun a => Anc.refl a)
    (fun _ _ _ h1 h2 => Anc.trans h2 h1) _ (ancBag_isDownBag parents n hdepth) S S' hc x h

end Ancestors

end CertHier
