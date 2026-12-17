/-
  CertHier.Basic — finite enumerations and list-as-set lemmas (Init only, no Mathlib).

  Everything in the development is stated with lists read as finite sets:
  membership `x ∈ l`, inclusion `l₁ ⊆ l₂`.  This file holds the few facts about
  images, products and duplicate removal that the later modules need.
-/

namespace CertHier

/-- A type with an explicit complete list of its elements.  It makes bounded
quantifiers decidable by kernel evaluation (`decide`), which is how every finite
table of the paper is checked. -/
class Enum (α : Type) where
  all : List α
  complete : ∀ a : α, a ∈ all

instance {α} [Enum α] (p : α → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (∀ a ∈ Enum.all (α := α), p a)
    ⟨fun h a => h a (Enum.complete a), fun h a _ => h a⟩

instance {α} [Enum α] (p : α → Prop) [DecidablePred p] : Decidable (∃ a, p a) :=
  decidable_of_iff (∃ a ∈ Enum.all (α := α), p a)
    ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, Enum.complete a, h⟩⟩

instance : Enum Bool := ⟨[false, true], by intro a; cases a <;> simp⟩

/-! ### Duplicate removal (keeps the executable evaluator polynomial) -/

section Dedup
variable {α : Type} [DecidableEq α]

/-- Insert an element unless it is already present. -/
def ins (a : α) (l : List α) : List α := if a ∈ l then l else a :: l

/-- Remove repetitions; the result has the same members. -/
def dedup : List α → List α
  | [] => []
  | a :: l => ins a (dedup l)

theorem mem_ins {a x : α} {l : List α} : x ∈ ins a l ↔ x = a ∨ x ∈ l := by
  unfold ins
  by_cases h : a ∈ l
  · simp [h]
    intro hx; subst hx; exact h
  · simp [h]

@[simp] theorem mem_dedup {x : α} {l : List α} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih => simp [dedup, mem_ins, ih]

end Dedup

/-! ### Images and products of finite sets -/

section Sets
variable {α β γ : Type}

/-- Element-wise image of a set under a binary operation: all products. -/
def prod2 [DecidableEq γ] (f : α → β → γ) (A : List α) (B : List β) : List γ :=
  dedup (A.flatMap fun a => B.map fun b => f a b)

@[simp] theorem mem_prod2 [DecidableEq γ] {f : α → β → γ} {A : List α} {B : List β} {z : γ} :
    z ∈ prod2 f A B ↔ ∃ a ∈ A, ∃ b ∈ B, f a b = z := by
  simp [prod2]

/-- Image of a set under a unary map, without repetitions. -/
def img [DecidableEq β] (f : α → β) (A : List α) : List β := dedup (A.map f)

@[simp] theorem mem_img [DecidableEq β] {f : α → β} {A : List α} {y : β} :
    y ∈ img f A ↔ ∃ a ∈ A, f a = y := by
  simp [img]

theorem prod2_mono [DecidableEq γ] {f : α → β → γ} {A A' : List α} {B B' : List β}
    (hA : A ⊆ A') (hB : B ⊆ B') : prod2 f A B ⊆ prod2 f A' B' := by
  intro z hz
  rw [mem_prod2] at hz ⊢
  obtain ⟨a, ha, b, hb, h⟩ := hz
  exact ⟨a, hA ha, b, hB hb, h⟩

theorem img_mono [DecidableEq β] {f : α → β} {A A' : List α} (hA : A ⊆ A') :
    img f A ⊆ img f A' := by
  intro y hy
  rw [mem_img] at hy ⊢
  obtain ⟨a, ha, h⟩ := hy
  exact ⟨a, hA ha, h⟩

/-- Two lists with the same members (set equality). -/
def SetEq (A B : List α) : Prop := ∀ x, x ∈ A ↔ x ∈ B

theorem SetEq.refl (A : List α) : SetEq A A := fun _ => Iff.rfl
theorem SetEq.symm {A B : List α} (h : SetEq A B) : SetEq B A := fun x => (h x).symm
theorem SetEq.trans {A B C : List α} (h₁ : SetEq A B) (h₂ : SetEq B C) : SetEq A C :=
  fun x => (h₁ x).trans (h₂ x)
theorem SetEq.subset {A B : List α} (h : SetEq A B) : A ⊆ B := fun _ hx => (h _).1 hx
theorem SetEq.superset {A B : List α} (h : SetEq A B) : B ⊆ A := fun _ hx => (h _).2 hx
theorem SetEq.of_subsets {A B : List α} (h₁ : A ⊆ B) (h₂ : B ⊆ A) : SetEq A B :=
  fun _ => ⟨fun h => h₁ h, fun h => h₂ h⟩

theorem setEq_singleton {A : List α} {a : α} :
    SetEq A [a] ↔ (a ∈ A ∧ ∀ x ∈ A, x = a) := by
  constructor
  · intro h
    exact ⟨(h a).2 (by simp), fun x hx => by simpa using (h x).1 hx⟩
  · intro ⟨h1, h2⟩ x
    constructor
    · intro hx; simp [h2 x hx]
    · intro hx; simp at hx; subst hx; exact h1

theorem prod2_single [DecidableEq γ] {f : α → β → γ} {A : List α} {B : List β} {a : α} {b : β}
    (hA : SetEq A [a]) (hB : SetEq B [b]) : SetEq (prod2 f A B) [f a b] := by
  intro z
  simp only [mem_prod2, List.mem_singleton]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [(by simpa using (hA x).1 hx : x = a), (by simpa using (hB y).1 hy : y = b)]
  · rintro rfl
    exact ⟨a, (hA a).2 (by simp), b, (hB b).2 (by simp), rfl⟩

theorem img_single [DecidableEq β] {f : α → β} {A : List α} {a : α}
    (hA : SetEq A [a]) : SetEq (img f A) [f a] := by
  intro y
  simp only [mem_img, List.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(by simpa using (hA x).1 hx : x = a)]
  · rintro rfl
    exact ⟨a, (hA a).2 (by simp), rfl⟩

theorem SetEq.mem_single {A : List α} {a x : α} (h : SetEq A [a]) (hx : x ∈ A) : x = a := by
  simpa using (h x).1 hx

theorem SetEq.single_mem {A : List α} {a : α} (h : SetEq A [a]) : a ∈ A := (h a).2 (by simp)

end Sets

end CertHier
