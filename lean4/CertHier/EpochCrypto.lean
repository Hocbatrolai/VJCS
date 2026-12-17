/-
  CertHier.EpochCrypto — the proposition on epoch maintenance (a canonical k-ary trie of depth
  D, incremental maintenance of a batch of Δ changed keys, the dirty region of at most
  Δ·D + 1 pages, invariance under the epoch schedule) and the end-to-end cryptographic
  binding (domain-separated hashing, RFC 9162 Merkle inclusion and consistency proofs, the
  witness quorum against split view, the Merkle binding of the page index), composed with
  Theorem 1 and Theorem 7 under WIRE v2.1.

  The cryptography is symbolic.  `CollisionFree H` says that the hash function is injective on
  byte strings and `Unforgeable` that every accepted signature is one the owner made; a real
  SHA-256 or Ed25519 only makes a counterexample infeasible to find.  The theorems below are
  the deterministic consequences that the security arguments of the paper use; the step
  "except with negligible probability" is outside the model.  The RFC 9162 trees and proofs
  are modelled by the recursive definitions of the RFC (MTH, PATH, SUBPROOF); the iterative
  verification algorithms of RFC 9162 §2.1.3.2 and §2.1.4.2 that the U3 verifiers run are
  compared with them on real SHA-256 by `u5_golden_check`, not proved equal.
-/
import CertHier.Complexity
import CertHier.WireV21
import CertHier.Padding

namespace CertHier

/-! ## Part 1: epoch maintenance of a canonical trie -/

section Trie
variable {α Hs : Type}

/-- The canonical k-ary trie of depth D over a store `st` (a value for every key, a key being
a string of D digits): `trieHash st d p` is the hash of the node at the prefix p with d levels
below it.  The trie is a function of the store alone. -/
def trieHash (leafH : α → Hs) (nodeH : List Hs → Hs) (k : Nat) (st : List Nat → α) :
    Nat → List Nat → Hs
  | 0, p => leafH (st p)
  | d + 1, p => nodeH ((List.range k).map fun i => trieHash leafH nodeH k st d (p ++ [i]))

/-- The hash of a node depends on the store only below the node. -/
theorem trieHash_congr (leafH : α → Hs) (nodeH : List Hs → Hs) (k : Nat) {st st' : List Nat → α} :
    ∀ (d : Nat) (p : List Nat), (∀ q : List Nat, q.length = d → st (p ++ q) = st' (p ++ q)) →
      trieHash leafH nodeH k st d p = trieHash leafH nodeH k st' d p
  | 0, p, h => by
      simp only [trieHash]
      have := h [] rfl
      simp only [List.append_nil] at this
      rw [this]
  | d + 1, p, h => by
      simp only [trieHash]
      congr 1
      apply List.map_congr_left
      intro i _
      apply trieHash_congr leafH nodeH k d (p ++ [i])
      intro q hq
      have := h (i :: q) (by simp [hq])
      simpa using this

/-- p is a prefix of a key. -/
def isPfx (p key : List Nat) : Bool := key.take p.length == p

theorem isPfx_append (p q : List Nat) : isPfx p (p ++ q) = true := by
  simp [isPfx]

/-- The node at p is dirty: p is a prefix of a changed key. -/
def dirtyAt (Δ : List (List Nat)) (p : List Nat) : Bool := Δ.any fun key => isPfx p key

/-- **Incremental maintenance.**  The nodes on the paths to the changed keys are hashed again,
bottom-up; every other node keeps the hash stored at the previous epoch. -/
def incHash (leafH : α → Hs) (nodeH : List Hs → Hs) (k : Nat) (old : Nat → List Nat → Hs)
    (st' : List Nat → α) (Δ : List (List Nat)) : Nat → List Nat → Hs
  | 0, p => if dirtyAt Δ p then leafH (st' p) else old 0 p
  | d + 1, p =>
      if dirtyAt Δ p then nodeH ((List.range k).map fun i => incHash leafH nodeH k old st' Δ d (p ++ [i]))
      else old (d + 1) p

/-- **Epoch maintenance converges to the full rebuild.**  If the new store differs from the old
one only on the keys of the batch Δ, incremental maintenance from the stored trie of the old
store gives, at every node — the root included — exactly the hash of the full rebuild of the
new store. -/
theorem incHash_correct (leafH : α → Hs) (nodeH : List Hs → Hs) (k : Nat) (st st' : List Nat → α)
    (Δ : List (List Nat)) (hΔ : ∀ q, q ∉ Δ → st q = st' q) :
    ∀ (d : Nat) (p : List Nat),
      incHash leafH nodeH k (trieHash leafH nodeH k st) st' Δ d p = trieHash leafH nodeH k st' d p
  | 0, p => by
      simp only [incHash, trieHash]
      cases hd : dirtyAt Δ p with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        apply hΔ
        intro hp
        have : dirtyAt Δ p = true := List.any_eq_true.2 ⟨p, hp, by simpa using isPfx_append p []⟩
        rw [hd] at this; cases this
  | d + 1, p => by
      simp only [incHash]
      cases hd : dirtyAt Δ p with
      | true =>
        simp only [↓reduceIte, trieHash]
        congr 1
        apply List.map_congr_left
        intro i _
        exact incHash_correct leafH nodeH k st st' Δ hΔ d (p ++ [i])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply trieHash_congr
        intro q _
        apply hΔ
        intro hq
        have : dirtyAt Δ p = true := List.any_eq_true.2 ⟨p ++ q, hq, isPfx_append p q⟩
        rw [hd] at this; cases this

/-- The nodes incremental maintenance hashes again: the empty prefix (the root) and the
non-empty prefixes of the changed keys. -/
def dirtyNodes (Δ : List (List Nat)) : List (List Nat) :=
  [] :: Δ.flatMap fun key => (List.range key.length).map fun j => key.take (j + 1)

theorem dirtyNodes_length (Δ : List (List Nat)) (D : Nat) (hlen : ∀ key ∈ Δ, key.length = D) :
    (dirtyNodes Δ).length = Δ.length * D + 1 := by
  unfold dirtyNodes
  rw [List.length_cons, length_flatMap_const Δ _ D (fun key hk => by simp [hlen key hk])]

theorem dirty_mem (Δ : List (List Nat)) (p : List Nat) (hd : dirtyAt Δ p = true) : p ∈ dirtyNodes Δ := by
  obtain ⟨key, hkey, hp⟩ := List.any_eq_true.1 hd
  unfold isPfx at hp
  have hp' : key.take p.length = p := by simpa using hp
  unfold dirtyNodes
  cases hpl : p.length with
  | zero =>
    have : p = [] := List.eq_nil_of_length_eq_zero hpl
    subst this; exact List.mem_cons_self ..
  | succ j =>
    apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    refine ⟨key, hkey, List.mem_map.2 ⟨j, List.mem_range.2 ?_, by rw [← hpl, hp']⟩⟩
    have : (key.take p.length).length = p.length := by rw [hp']
    rw [List.length_take] at this
    omega

/-- **The dirty region.**  For a batch of Δ changed keys of a trie of depth D, every node that
incremental maintenance hashes again is one of Δ·D + 1 nodes: the root and the D non-root
nodes on the path of each changed key. -/
theorem dirty_bound (Δ : List (List Nat)) (D : Nat) (hlen : ∀ key ∈ Δ, key.length = D) :
    ∃ L : List (List Nat), L.length = Δ.length * D + 1 ∧ ∀ p, dirtyAt Δ p = true → p ∈ L :=
  ⟨dirtyNodes Δ, dirtyNodes_length Δ D hlen, dirty_mem Δ⟩

/-- The re-hashed nodes, counted without repetition, are at most Δ·D + 1. -/
theorem dirty_count (Δ : List (List Nat)) (D : Nat) (hlen : ∀ key ∈ Δ, key.length = D)
    (R : List (List Nat)) (hR : R.Nodup) (hdirty : ∀ p ∈ R, dirtyAt Δ p = true) :
    R.length ≤ Δ.length * D + 1 := by
  rw [← dirtyNodes_length Δ D hlen]
  exact nodup_subset_length_le hR (fun p hp => dirty_mem Δ p (hdirty p hp))

/-- Every node of `dirtyNodes` is dirty. -/
theorem dirtyNodes_dirty (Δ : List (List Nat)) (hne : Δ ≠ []) : ∀ p ∈ dirtyNodes Δ, dirtyAt Δ p = true := by
  intro p hp
  unfold dirtyNodes at hp
  rw [List.mem_cons] at hp
  rcases hp with rfl | hp
  · obtain ⟨key, rest, rfl⟩ : ∃ key rest, Δ = key :: rest := by
      cases Δ with
      | nil => exact absurd rfl hne
      | cons key rest => exact ⟨key, rest, rfl⟩
    exact List.any_eq_true.2 ⟨key, by simp, by simp [isPfx]⟩
  · rw [List.mem_flatMap] at hp
    obtain ⟨key, hkey, hp⟩ := hp
    rw [List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [List.mem_range] at hj
    refine List.any_eq_true.2 ⟨key, hkey, ?_⟩
    unfold isPfx
    have : (key.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
    rw [this]; simp

/-- **The bound is tight.**  When the changed keys start with pairwise different digits, the
Δ·D + 1 nodes are pairwise different and all dirty: maintenance hashes exactly Δ·D + 1 pages. -/
theorem dirty_tight (Δ : List (List Nat)) (D : Nat) (hD : 1 ≤ D) (hlen : ∀ key ∈ Δ, key.length = D)
    (hfirst : (Δ.map fun key => key.headD 0).Nodup) : (dirtyNodes Δ).Nodup := by
  unfold dirtyNodes
  rw [List.nodup_cons]
  constructor
  · intro h
    rw [List.mem_flatMap] at h
    obtain ⟨key, hkey, h⟩ := h
    rw [List.mem_map] at h
    obtain ⟨j, _, hj⟩ := h
    have := congrArg List.length hj
    have hk := hlen key hkey
    rw [List.length_take] at this
    simp only [List.length_nil] at this
    omega
  · induction Δ with
    | nil => simp
    | cons key rest ih =>
      rw [List.flatMap_cons, List.nodup_append]
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hfirst
      have hk := hlen key (by simp)
      refine ⟨?_, ih (fun k hk' => hlen k (List.mem_cons_of_mem _ hk')) hfirst.2, ?_⟩
      · apply nodup_map_inj List.nodup_range
        intro a ha b hb hab
        rw [List.mem_range] at ha hb
        have := congrArg List.length hab
        simp only [List.length_take] at this
        omega
      · intro x hx y hy hxy
        rw [List.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        rw [List.mem_flatMap] at hy
        obtain ⟨key', hkey', hy⟩ := hy
        rw [List.mem_map] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        apply hfirst.1
        refine ⟨key', hkey', ?_⟩
        have hk' := hlen key' (List.mem_cons_of_mem _ hkey')
        have h0 := congrArg (fun l => l.headD 0) hxy
        cases key with
        | nil => simp at hk; omega
        | cons x xs =>
          cases key' with
          | nil => simp at hk'; omega
          | cons y ys => simpa using h0.symm

/-! ### Epochs -/

/-- An event of the store: a key and its new value. -/
abbrev Event (β : Type) := List Nat × β

def applyEvent (st : List Nat → α) (e : Event α) : List Nat → α := fun q => if q = e.1 then e.2 else st q

def applyEvents (st : List Nat → α) (es : List (Event α)) : List Nat → α := es.foldl applyEvent st

/-- **Invariance under the epoch schedule.**  Grouping the same event stream into epochs in any
way (one epoch, hourly, daily, weekly) ends at the same store. -/
theorem epoch_schedule_invariant (st : List Nat → α) (batches : List (List (Event α))) :
    batches.foldl applyEvents st = applyEvents st batches.flatten := by
  unfold applyEvents
  rw [List.foldl_flatten]

theorem applyEvents_outside (st : List Nat → α) : ∀ (es : List (Event α)) (q : List Nat),
    q ∉ es.map (·.1) → applyEvents st es q = st q
  | [], _, _ => rfl
  | e :: es, q, hq => by
      simp only [applyEvents, List.foldl_cons]
      have hq' : q ∉ es.map (·.1) := fun h => hq (List.mem_cons_of_mem _ h)
      rw [show List.foldl applyEvent (applyEvent st e) es q = applyEvents (applyEvent st e) es q from rfl,
        applyEvents_outside (applyEvent st e) es q hq']
      simp only [applyEvent]
      have : q ≠ e.1 := fun h => hq (by simp [h])
      simp [this]

/-- One epoch of maintenance: apply the batch, hash again its dirty region. -/
def maintainStep (leafH : α → Hs) (nodeH : List Hs → Hs) (k : Nat)
    (s : (List Nat → α) × (Nat → List Nat → Hs)) (batch : List (Event α)) :
    (List Nat → α) × (Nat → List Nat → Hs) :=
  (applyEvents s.1 batch, incHash leafH nodeH k s.2 (applyEvents s.1 batch) (batch.map (·.1)))

/-- **Epoch maintenance, the whole run.**  Starting from the full build of the initial store
and maintaining incrementally epoch after epoch, the stored trie is at every node the full
rebuild of the store at the end — whatever the grouping of the events into epochs. -/
theorem maintain_correct (leafH : α → Hs) (nodeH : List Hs → Hs) (k : Nat) (st0 : List Nat → α) :
    ∀ batches : List (List (Event α)),
      (batches.foldl (maintainStep leafH nodeH k) (st0, trieHash leafH nodeH k st0)).1 = applyEvents st0 batches.flatten ∧
      ∀ d p, (batches.foldl (maintainStep leafH nodeH k) (st0, trieHash leafH nodeH k st0)).2 d p =
        trieHash leafH nodeH k (applyEvents st0 batches.flatten) d p := by
  intro batches
  suffices h : ∀ (bs : List (List (Event α))) (st : List Nat → α) (hs : Nat → List Nat → Hs),
      (∀ d p, hs d p = trieHash leafH nodeH k st d p) →
      (bs.foldl (maintainStep leafH nodeH k) (st, hs)).1 = applyEvents st bs.flatten ∧
      ∀ d p, (bs.foldl (maintainStep leafH nodeH k) (st, hs)).2 d p = trieHash leafH nodeH k (applyEvents st bs.flatten) d p by
    exact h batches st0 _ (fun _ _ => rfl)
  intro bs
  induction bs with
  | nil => intro st hs h; exact ⟨rfl, h⟩
  | cons b bs ih =>
    intro st hs h
    simp only [List.foldl_cons, List.flatten_cons]
    have hstep : ∀ d p, (maintainStep leafH nodeH k (st, hs) b).2 d p =
        trieHash leafH nodeH k (applyEvents st b) d p := by
      intro d p
      have hfun : hs = trieHash leafH nodeH k st := funext fun d => funext fun p => h d p
      simp only [maintainStep]
      rw [hfun]
      exact incHash_correct leafH nodeH k st (applyEvents st b) (b.map (·.1))
        (fun q hq => (applyEvents_outside st b q hq).symm) d p
    obtain ⟨h1, h2⟩ := ih _ _ hstep
    have e : maintainStep leafH nodeH k (st, hs) b =
        (applyEvents st b, (maintainStep leafH nodeH k (st, hs) b).2) := rfl
    have hflat : applyEvents st (b ++ bs.flatten) = applyEvents (applyEvents st b) bs.flatten := by
      simp [applyEvents, List.foldl_append]
    refine ⟨?_, ?_⟩
    · rw [e, h1, hflat]
    · intro d p; rw [e, h2, hflat]

/-- Folds of right-commutative steps do not depend on the order of the list. -/
theorem foldl_perm {β γ : Type} (f : β → γ → β) (hcomm : ∀ b x y, f (f b x) y = f (f b y) x) :
    ∀ {l l' : List γ}, l.Perm l' → ∀ b, l.foldl f b = l'.foldl f b := by
  intro l l' h
  induction h with
  | nil => intro b; rfl
  | cons x _ ih => intro b; simp only [List.foldl_cons]; exact ih _
  | swap x y l => intro b; simp only [List.foldl_cons]; rw [hcomm]
  | trans _ _ ih1 ih2 => intro b; rw [ih1, ih2]

/-- Adding a fact to the set of facts of a key. -/
def addFact {F : Type} [DecidableEq F] (st : List Nat → F → Bool) (e : List Nat × F) : List Nat → F → Bool :=
  fun q g => st q g || (decide (q = e.1) && decide (g = e.2))

/-- **A store of fact sets is a function of the facts, not of their arrival order** (the U2
observation on 715,651 UCI events): any permutation of the event stream, grouped into epochs
in any way, ends at the same store and at the same root hash. -/
theorem factStore_order_free {F : Type} [DecidableEq F] (leafH : (F → Bool) → Hs) (nodeH : List Hs → Hs)
    (k D : Nat) (st0 : List Nat → F → Bool) {es es' : List (List Nat × F)} (h : es.Perm es') :
    es.foldl addFact st0 = es'.foldl addFact st0 ∧
      trieHash leafH nodeH k (es.foldl addFact st0) D [] = trieHash leafH nodeH k (es'.foldl addFact st0) D [] := by
  have hc : ∀ (b : List Nat → F → Bool) (x y : List Nat × F),
      addFact (addFact b x) y = addFact (addFact b y) x := by
    intro b x y
    funext q g
    simp only [addFact, Bool.or_assoc]
    rw [Bool.or_comm (decide (q = x.1) && decide (g = x.2))]
  have := foldl_perm addFact hc h st0
  exact ⟨this, by rw [this]⟩

end Trie

/-! ## Part 2: hash domains -/

/-- A hash function on byte strings (a byte is a natural number). -/
abbrev Hash := List Nat → List Nat

/-- Symbolic collision resistance: distinct inputs have distinct digests. -/
def CollisionFree (H : Hash) : Prop := ∀ x y, H x = H y → x = y

/-- Digests have the fixed width of SHA-256. -/
def Width32 (H : Hash) : Prop := ∀ x, (H x).length = 32

/-- The four domains of WIRE_SPEC §2: the leading byte separates them. -/
def leafIn (d : List Nat) : List Nat := 0 :: d
def nodeIn (l r : List Nat) : List Nat := 1 :: (l ++ r)
def pageIn (p : List Nat) : List Nat := 2 :: p
def keyIn (e : List Nat) : List Nat := 3 :: e

/-- **Domain separation.**  No leaf of the log, node, policy page or key-table leaf has the
encoding of an object of another domain. -/
theorem domains_disjoint (a b c d e f g : List Nat) :
    leafIn a ≠ nodeIn b c ∧ leafIn a ≠ pageIn d ∧ leafIn a ≠ keyIn e ∧
    nodeIn b c ≠ pageIn d ∧ nodeIn b c ≠ keyIn e ∧ pageIn d ≠ keyIn f ∧ pageIn g ≠ leafIn a := by
  simp [leafIn, nodeIn, pageIn, keyIn]

theorem nodeIn_inj {l r l' r' : List Nat} (hl : l.length = l'.length) (h : nodeIn l r = nodeIn l' r') :
    l = l' ∧ r = r' := by
  unfold nodeIn at h
  exact List.append_inj (List.cons.inj h).2 hl

/-- Under collision resistance a leaf hash is never a node hash, and node hashes with children
of equal widths determine the children. -/
theorem hash_node_inj {H : Hash} (hcf : CollisionFree H) {l r l' r' : List Nat} (hl : l.length = l'.length)
    (h : H (nodeIn l r) = H (nodeIn l' r')) : l = l' ∧ r = r' :=
  nodeIn_inj hl (hcf _ _ h)

/-! ## Part 3: RFC 9162 Merkle trees -/

/-- The largest power of two strictly below n (RFC 9162 §2.1.1), for n ≥ 2. -/
def split2 (n : Nat) : Nat := 2 ^ Nat.log2 (n - 1)

theorem split2_spec {n : Nat} (h : 2 ≤ n) : 1 ≤ split2 n ∧ split2 n < n ∧ n ≤ 2 * split2 n := by
  unfold split2
  have h1 := Nat.log2_self_le (n := n - 1) (by omega)
  have h2 := Nat.lt_log2_self (n := n - 1)
  rw [Nat.pow_succ] at h2
  have h3 : 1 ≤ 2 ^ Nat.log2 (n - 1) := Nat.pow_pos (by omega)
  omega

/-- The split of every size between 2^j + 1 and 2^{j+1} is 2^j. -/
theorem split2_of {j m : Nat} (h1 : 2 ^ j < m) (h2 : m ≤ 2 * 2 ^ j) : split2 m = 2 ^ j := by
  unfold split2
  congr 1
  rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]
  omega

theorem split2_pow {n : Nat} : ∃ j, split2 n = 2 ^ j := ⟨_, rfl⟩

/-- MTH: the hash of a list of leaf hashes (RFC 9162 §2.1.1): the empty tree hashes the empty
string, a single leaf is its own hash, and a node hashes 0x01 ‖ left ‖ right. -/
def mth (H : Hash) (hs : List (List Nat)) : List Nat :=
  if _h : hs.length ≤ 1 then hs.headD (H [])
  else H (nodeIn (mth H (hs.take (split2 hs.length))) (mth H (hs.drop (split2 hs.length))))
termination_by hs.length
decreasing_by
  all_goals
    have := split2_spec (n := hs.length) (by omega)
    simp only [List.length_take, List.length_drop]
    omega

theorem mth_unfold (H : Hash) (hs : List (List Nat)) (h : 2 ≤ hs.length) :
    mth H hs = H (nodeIn (mth H (hs.take (split2 hs.length))) (mth H (hs.drop (split2 hs.length)))) := by
  rw [mth]; simp only [show ¬ hs.length ≤ 1 by omega, ↓reduceDIte]

theorem mth_single (H : Hash) (x : List Nat) : mth H [x] = x := by
  rw [mth]; rfl

theorem mth_nil (H : Hash) : mth H [] = H [] := by
  rw [mth]; rfl

/-- The leaves are digests. -/
def Leaves32 (hs : List (List Nat)) : Prop := ∀ h ∈ hs, h.length = 32

theorem Leaves32.take {hs : List (List Nat)} (h : Leaves32 hs) (k : Nat) : Leaves32 (hs.take k) :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem Leaves32.drop {hs : List (List Nat)} (h : Leaves32 hs) (k : Nat) : Leaves32 (hs.drop k) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem mth_length {H : Hash} (hw : Width32 H) (hs : List (List Nat)) (hl : Leaves32 hs) :
    (mth H hs).length = 32 := by
  by_cases h : hs.length ≤ 1
  · match hs, h with
    | [], _ => rw [mth_nil]; exact hw []
    | [x], _ => rw [mth_single]; exact hl x (by simp)
  · rw [mth_unfold H hs (by omega)]; exact hw _
/-- **MTH is injective on trees of the same size**: under collision resistance, a root hash
determines the leaves. -/
theorem mth_inj {H : Hash} (hcf : CollisionFree H) (hw : Width32 H) :
    ∀ (A B : List (List Nat)), A.length = B.length → Leaves32 A → Leaves32 B → mth H A = mth H B → A = B
  | A, B, hl, hA, hB, h => by
      by_cases h1 : A.length ≤ 1
      · match A, B, h1, hl with
        | [], [], _, _ => rfl
        | [a], [b], _, _ => rw [mth_single, mth_single] at h; rw [h]
      · have hk := split2_spec (n := A.length) (by omega)
        rw [mth_unfold H A (by omega), mth_unfold H B (by omega), ← hl] at h
        have hlen : (mth H (A.take (split2 A.length))).length = (mth H (B.take (split2 A.length))).length := by
          rw [mth_length hw _ (hA.take _), mth_length hw _ (hB.take _)]
        obtain ⟨e1, e2⟩ := hash_node_inj hcf hlen h
        have t := mth_inj hcf hw (A.take (split2 A.length)) (B.take (split2 A.length))
          (by simp only [List.length_take]; omega) (hA.take _) (hB.take _) e1
        have d := mth_inj hcf hw (A.drop (split2 A.length)) (B.drop (split2 A.length))
          (by simp only [List.length_drop]; omega) (hA.drop _) (hB.drop _) e2
        rw [← List.take_append_drop (split2 A.length) A, ← List.take_append_drop (split2 A.length) B, t, d]
termination_by A => A.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-! ### Inclusion proofs (RFC 9162 §2.1.3) -/

/-- PATH(m, D[n]): the audit path of leaf m, siblings bottom-up. -/
def inclPath (H : Hash) (m : Nat) (hs : List (List Nat)) : List (List Nat) :=
  if _h : hs.length ≤ 1 then []
  else if m < split2 hs.length then
    inclPath H m (hs.take (split2 hs.length)) ++ [mth H (hs.drop (split2 hs.length))]
  else inclPath H (m - split2 hs.length) (hs.drop (split2 hs.length)) ++ [mth H (hs.take (split2 hs.length))]
termination_by hs.length
decreasing_by
  all_goals
    have := split2_spec (n := hs.length) (by omega)
    simp only [List.length_take, List.length_drop]
    omega

/-- The root recomputed from the leaf hash of leaf m of a tree of n leaves and an audit path
(the recursive reading of the verification of RFC 9162 §2.1.3.2). -/
def rootFrom (H : Hash) (m n : Nat) (lh : List Nat) (path : List (List Nat)) : Option (List Nat) :=
  if _h : n ≤ 1 then (if path = [] then some lh else none)
  else match path.getLast? with
    | none => none
    | some sib =>
      if m < split2 n then (rootFrom H m (split2 n) lh path.dropLast).map fun l => H (nodeIn l sib)
      else (rootFrom H (m - split2 n) (n - split2 n) lh path.dropLast).map fun r => H (nodeIn sib r)
termination_by n
decreasing_by
  all_goals
    have := split2_spec (n := n) (by omega)
    omega

/-- The check of an inclusion proof: the index is below the size and the recomputed root is
the root of the checkpoint. -/
def verifyIncl (H : Hash) (m n : Nat) (lh : List Nat) (path : List (List Nat)) (root : List Nat) : Prop :=
  m < n ∧ rootFrom H m n lh path = some root

theorem rootFrom_step (H : Hash) (m n : Nat) (lh : List Nat) (rest : List (List Nat)) (sib : List Nat)
    (hn : 2 ≤ n) :
    rootFrom H m n lh (rest ++ [sib]) =
      if m < split2 n then (rootFrom H m (split2 n) lh rest).map fun l => H (nodeIn l sib)
      else (rootFrom H (m - split2 n) (n - split2 n) lh rest).map fun r => H (nodeIn sib r) := by
  rw [rootFrom]
  simp only [show ¬ n ≤ 1 by omega, ↓reduceDIte, List.getLast?_concat, List.dropLast_concat]

theorem rootFrom_base (H : Hash) (m n : Nat) (lh : List Nat) (path : List (List Nat)) (hn : n ≤ 1) :
    rootFrom H m n lh path = if path = [] then some lh else none := by
  rw [rootFrom]; simp only [hn, ↓reduceDIte]

theorem rootFrom_length {H : Hash} (hw : Width32 H) (m n : Nat) (lh : List Nat) (path : List (List Nat))
    (r : List Nat) (hlh : lh.length = 32) (h : rootFrom H m n lh path = some r) : r.length = 32 := by
  by_cases hn : n ≤ 1
  · rw [rootFrom_base H m n lh path hn] at h
    split at h
    · cases h; exact hlh
    · cases h
  · cases hp : path.getLast? with
    | none => rw [rootFrom] at h; simp only [hn, ↓reduceDIte, hp] at h; cases h
    | some sib =>
      obtain ⟨rest, rfl⟩ := List.getLast?_eq_some_iff.1 hp
      rw [rootFrom_step H m n lh rest sib (by omega)] at h
      split at h
      · obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact hw _
      · obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact hw _

/-- **Soundness of inclusion proofs.**  Under collision resistance, if an audit path for the
leaf hash lh at index m verifies against the root of a tree of n leaves, then lh is the leaf
of that tree at index m. -/
theorem incl_sound {H : Hash} (hcf : CollisionFree H) (hw : Width32 H) :
    ∀ (n m : Nat) (hs : List (List Nat)) (lh : List Nat) (path : List (List Nat)) (root : List Nat),
      hs.length = n → Leaves32 hs → lh.length = 32 → m < n →
      rootFrom H m n lh path = some root → root = mth H hs → hs[m]? = some lh
  | n, m, hs, lh, path, root, hn, hl, hlh, hm, hr, hroot => by
      by_cases h1 : n ≤ 1
      · rw [rootFrom_base H m n lh path h1] at hr
        split at hr
        · cases hr
          cases hs with
          | nil => simp at hn; omega
          | cons x t =>
            cases t with
            | nil =>
              have : m = 0 := by simp at hn; omega
              subst this
              rw [mth_single] at hroot
              simp [hroot]
            | cons y t' => simp at hn; omega
        · cases hr
      · have hk := split2_spec (n := n) (by omega)
        cases hp : path.getLast? with
        | none => rw [rootFrom] at hr; simp only [h1, ↓reduceDIte, hp] at hr; cases hr
        | some sib =>
          obtain ⟨rest, rfl⟩ := List.getLast?_eq_some_iff.1 hp
          rw [rootFrom_step H m n lh rest sib (by omega)] at hr
          rw [mth_unfold H hs (by omega), hn] at hroot
          split at hr
          · rename_i hmk
            obtain ⟨l, hl', rfl⟩ := Option.map_eq_some_iff.1 hr
            have hlen : l.length = (mth H (hs.take (split2 n))).length := by
              rw [rootFrom_length hw _ _ _ _ _ hlh hl', mth_length hw _ (hl.take _)]
            obtain ⟨e1, _⟩ := hash_node_inj hcf hlen hroot
            have := incl_sound hcf hw (split2 n) m (hs.take (split2 n)) lh rest l
              (by simp only [List.length_take]; omega) (hl.take _) hlh hmk hl' e1
            rw [List.getElem?_take, ite_pos' hmk] at this
            exact this
          · rename_i hmk
            obtain ⟨rr, hrr, rfl⟩ := Option.map_eq_some_iff.1 hr
            have hlen2 : rr.length = (mth H (hs.drop (split2 n))).length := by
              rw [rootFrom_length hw _ _ _ _ _ hlh hrr, mth_length hw _ (hl.drop _)]
            have hnode := hcf _ _ hroot
            unfold nodeIn at hnode
            have hnode' := (List.cons.inj hnode).2
            have htot := congrArg List.length hnode'
            simp only [List.length_append] at htot
            obtain ⟨_, e2⟩ := List.append_inj hnode' (by omega)
            have := incl_sound hcf hw (n - split2 n) (m - split2 n) (hs.drop (split2 n)) lh rest rr
              (by simp only [List.length_drop]; omega) (hl.drop _) hlh (by omega) hrr e2
            rw [List.getElem?_drop, show split2 n + (m - split2 n) = m by omega] at this
            exact this
termination_by n => n
decreasing_by
  all_goals omega

/-- **Completeness of inclusion proofs**: the audit path of the RFC verifies. -/
theorem incl_complete (H : Hash) :
    ∀ (hs : List (List Nat)) (m : Nat) (lh : List Nat), hs[m]? = some lh →
      rootFrom H m hs.length lh (inclPath H m hs) = some (mth H hs)
  | hs, m, lh, hm => by
      have hml : m < hs.length := by
        rcases List.getElem?_eq_some_iff.1 hm with ⟨h, _⟩; exact h
      by_cases h1 : hs.length ≤ 1
      · rw [rootFrom_base H m hs.length lh _ h1, inclPath]
        simp only [h1, ↓reduceDIte, ↓reduceIte]
        cases hs with
        | nil => simp at hml
        | cons x t =>
          cases t with
          | nil =>
            have : m = 0 := by simp at hml; omega
            subst this
            simp at hm; rw [mth_single, hm]
          | cons y t' => simp at h1
      · have hk := split2_spec (n := hs.length) (by omega)
        rw [inclPath, mth_unfold H hs (by omega)]
        simp only [h1, ↓reduceDIte]
        split
        · rename_i hmk
          rw [rootFrom_step H m hs.length lh _ _ (by omega), ite_pos' hmk]
          have hsub : (hs.take (split2 hs.length))[m]? = some lh := by
            rw [List.getElem?_take, ite_pos' hmk]; exact hm
          have := incl_complete H (hs.take (split2 hs.length)) m lh hsub
          rw [List.length_take, show min (split2 hs.length) hs.length = split2 hs.length by omega] at this
          rw [this]; rfl
        · rename_i hmk
          rw [rootFrom_step H m hs.length lh _ _ (by omega), ite_neg' hmk]
          have hsub : (hs.drop (split2 hs.length))[m - split2 hs.length]? = some lh := by
            rw [List.getElem?_drop, show split2 hs.length + (m - split2 hs.length) = m by omega]; exact hm
          have := incl_complete H (hs.drop (split2 hs.length)) (m - split2 hs.length) lh hsub
          rw [List.length_drop] at this
          rw [this]; rfl
termination_by hs => hs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-! ### Consistency proofs (RFC 9162 §2.1.4) -/

/-- SUBPROOF(m, D[n], b) of RFC 9162. -/
def consPath (H : Hash) (m : Nat) (hs : List (List Nat)) (b : Bool) : List (List Nat) :=
  if m = hs.length then (if b then [] else [mth H hs])
  else if _h : hs.length ≤ 1 then []
  else if m ≤ split2 hs.length then
    consPath H m (hs.take (split2 hs.length)) b ++ [mth H (hs.drop (split2 hs.length))]
  else consPath H (m - split2 hs.length) (hs.drop (split2 hs.length)) false ++ [mth H (hs.take (split2 hs.length))]
termination_by hs.length
decreasing_by
  all_goals
    have := split2_spec (n := hs.length) (by omega)
    simp only [List.length_take, List.length_drop]
    omega

/-- PROOF(m, D[n]) of RFC 9162: empty when m = 0 or m = n. -/
def consProof (H : Hash) (m : Nat) (hs : List (List Nat)) : List (List Nat) :=
  if m = 0 ∨ m = hs.length then [] else consPath H m hs true

/-- The recursive reading of the verification of RFC 9162 §2.1.4.2: from a proof, rebuild the
root of the old tree (first component) and of the new tree (second), the old root standing for
the leftmost complete subtree when b is set. -/
def consRec (H : Hash) (m n : Nat) (b : Bool) (oldRoot : List Nat) (proof : List (List Nat)) :
    Option (List Nat × List Nat) :=
  if m = n then
    (if b then (if proof = [] then some (oldRoot, oldRoot) else none)
     else if proof.length = 1 then some (proof.headD [], proof.headD []) else none)
  else if _h : n ≤ 1 then none
  else match proof.getLast? with
    | none => none
    | some last =>
      if m ≤ split2 n then (consRec H m (split2 n) b oldRoot proof.dropLast).map fun on => (on.1, H (nodeIn on.2 last))
      else (consRec H (m - split2 n) (n - split2 n) false oldRoot proof.dropLast).map fun on =>
        (H (nodeIn last on.1), H (nodeIn last on.2))
termination_by n
decreasing_by
  all_goals
    have := split2_spec (n := n) (by omega)
    omega

/-- The check of a consistency proof between a checkpoint of size m and one of size n. -/
def verifyCons (H : Hash) (m n : Nat) (oldRoot newRoot : List Nat) (proof : List (List Nat)) : Prop :=
  0 < m ∧ m ≤ n ∧ consRec H m n true oldRoot proof = some (oldRoot, newRoot)

theorem consRec_step (H : Hash) (m n : Nat) (b : Bool) (R : List Nat) (rest : List (List Nat)) (last : List Nat)
    (hmn : m ≠ n) (hn : 2 ≤ n) :
    consRec H m n b R (rest ++ [last]) =
      if m ≤ split2 n then (consRec H m (split2 n) b R rest).map fun on => (on.1, H (nodeIn on.2 last))
      else (consRec H (m - split2 n) (n - split2 n) false R rest).map fun on =>
        (H (nodeIn last on.1), H (nodeIn last on.2)) := by
  rw [consRec]
  simp only [hmn, ↓reduceIte, show ¬ n ≤ 1 by omega, ↓reduceDIte, List.getLast?_concat, List.dropLast_concat]

/-- Away from the base case the rebuilt new root is a digest; at the base case it is the old one. -/
theorem consRec_snd {H : Hash} (hw : Width32 H) (m n : Nat) (b : Bool) (R : List Nat) (proof : List (List Nat))
    (o nw : List Nat) (h : consRec H m n b R proof = some (o, nw)) : (m = n ∧ nw = o) ∨ nw.length = 32 := by
  by_cases hmn : m = n
  · left
    refine ⟨hmn, ?_⟩
    rw [consRec] at h
    simp only [hmn, ↓reduceIte] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · split at h
      · cases h; rfl
      · cases h
  · right
    by_cases hn : n ≤ 1
    · rw [consRec] at h; simp only [hmn, ↓reduceIte, hn, ↓reduceDIte] at h; cases h
    · cases hp : proof.getLast? with
      | none => rw [consRec] at h; simp only [hmn, ↓reduceIte, hn, ↓reduceDIte, hp] at h; cases h
      | some last =>
        obtain ⟨rest, rfl⟩ := List.getLast?_eq_some_iff.1 hp
        rw [consRec_step H m n b R rest last hmn (by omega)] at h
        split at h
        · obtain ⟨on, _, he⟩ := Option.map_eq_some_iff.1 h
          cases he; exact hw _
        · obtain ⟨on, _, he⟩ := Option.map_eq_some_iff.1 h
          cases he; exact hw _

/-- **Soundness of consistency proofs (append-only).**  Under collision resistance, if a proof
rebuilds the roots of two trees of m ≤ n leaves, the old tree is the first m leaves of the new
one. -/
theorem cons_sound {H : Hash} (hcf : CollisionFree H) (hw : Width32 H) :
    ∀ (n m : Nat) (b : Bool) (R : List Nat) (proof : List (List Nat)) (o nw : List Nat)
      (O N : List (List Nat)),
      consRec H m n b R proof = some (o, nw) → O.length = m → N.length = n → 0 < m → m ≤ n →
      Leaves32 O → Leaves32 N → o = mth H O → nw = mth H N → O = N.take m
  | n, m, b, R, proof, o, nw, O, N, h, hO, hN, hm0, hmn, lO, lN, ho, hnw => by
      by_cases he : m = n
      · subst he
        have hs := consRec_snd hw m m b R proof o nw h
        rcases hs with ⟨_, hon⟩ | hlen
        · rw [hon, ho] at hnw
          rw [mth_inj hcf hw O N (by omega) lO lN hnw, List.take_of_length_le (by omega)]
        · rw [consRec] at h
          simp only [↓reduceIte] at h
          split at h
          · split at h
            · cases h; rw [ho] at hnw; rw [mth_inj hcf hw O N (by omega) lO lN hnw, List.take_of_length_le (by omega)]
            · cases h
          · split at h
            · cases h; rw [ho] at hnw; rw [mth_inj hcf hw O N (by omega) lO lN hnw, List.take_of_length_le (by omega)]
            · cases h
      · have hn2 : 2 ≤ n := by omega
        have hk := split2_spec (n := n) hn2
        cases hp : proof.getLast? with
        | none =>
          rw [consRec] at h
          simp only [he, ↓reduceIte, show ¬ n ≤ 1 by omega, ↓reduceDIte, hp] at h; cases h
        | some last =>
          obtain ⟨rest, rfl⟩ := List.getLast?_eq_some_iff.1 hp
          rw [consRec_step H m n b R rest last he hn2] at h
          rw [mth_unfold H N (by omega), hN] at hnw
          split at h
          · -- the old tree lies in the left subtree
            rename_i hmk
            obtain ⟨⟨o', nw'⟩, hrec, heq⟩ := Option.map_eq_some_iff.1 h
            cases heq
            simp only at ho hnw
            have hnw'len : nw'.length = 32 := by
              rcases consRec_snd hw m (split2 n) b R rest o' nw' hrec with ⟨_, hon⟩ | hl
              · rw [hon, ho, mth_length hw O lO]
              · exact hl
            have hlen : nw'.length = (mth H (N.take (split2 n))).length := by
              rw [hnw'len, mth_length hw _ (lN.take _)]
            obtain ⟨e1, _⟩ := hash_node_inj hcf hlen hnw
            have := cons_sound hcf hw (split2 n) m b R rest o' nw' O (N.take (split2 n)) hrec hO
              (by simp only [List.length_take]; omega) hm0 hmk lO (lN.take _) ho e1
            rw [this, List.take_take, show min m (split2 n) = m by omega]
          · -- the old tree covers the left subtree
            rename_i hmk
            obtain ⟨⟨o', nw'⟩, hrec, heq⟩ := Option.map_eq_some_iff.1 h
            cases heq
            simp only at ho hnw
            have hnw'len : nw'.length = 32 := by
              rcases consRec_snd hw (m - split2 n) (n - split2 n) false R rest o' nw' hrec with ⟨hmn', _⟩ | hl
              · omega
              · exact hl
            have hnode := hcf _ _ hnw
            unfold nodeIn at hnode
            have hnode' := (List.cons.inj hnode).2
            have htot := congrArg List.length hnode'
            simp only [List.length_append, mth_length hw _ (lN.take _), mth_length hw _ (lN.drop _)] at htot
            obtain ⟨elast, e2⟩ := List.append_inj hnode' (by rw [mth_length hw _ (lN.take _)]; omega)
            -- the split of the old tree is the same power of two
            obtain ⟨j, hj⟩ := split2_pow (n := n)
            have hsm : split2 m = split2 n := by rw [hj] at hk ⊢; exact split2_of (by omega) (by omega)
            rw [mth_unfold H O (by omega), hO, hsm] at ho
            have hlen : last.length = (mth H (O.take (split2 n))).length := by
              rw [elast, mth_length hw _ (lN.take _), mth_length hw _ (lO.take _)]
            obtain ⟨e3, e4⟩ := hash_node_inj hcf hlen ho
            have htake : O.take (split2 n) = N.take (split2 n) :=
              mth_inj hcf hw _ _ (by simp only [List.length_take]; omega) (lO.take _) (lN.take _) (e3.symm.trans elast)
            have hdrop := cons_sound hcf hw (n - split2 n) (m - split2 n) false R rest o' nw'
              (O.drop (split2 n)) (N.drop (split2 n)) hrec (by simp only [List.length_drop]; omega)
              (by simp only [List.length_drop]; omega) (by omega) (by omega) (lO.drop _) (lN.drop _) e4 e2
            rw [← List.take_append_drop (split2 n) O, htake, hdrop, ← List.take_add,
              show split2 n + (m - split2 n) = m by omega]
termination_by n => n
decreasing_by
  all_goals omega

/-- **RFC 9162 consistency, the append-only property.**  If a consistency proof between the
checkpoints of an old and a new log verifies, the old log is a prefix of the new one. -/
theorem consistency_sound {H : Hash} (hcf : CollisionFree H) (hw : Width32 H) (old new : List (List Nat))
    (proof : List (List Nat)) (lO : Leaves32 old) (lN : Leaves32 new)
    (h : verifyCons H old.length new.length (mth H old) (mth H new) proof) : old = new.take old.length :=
  cons_sound hcf hw new.length old.length true (mth H old) proof (mth H old) (mth H new) old new h.2.2 rfl rfl
    h.1 h.2.1 lO lN rfl rfl

/-- **Completeness of consistency proofs**: the proof of the RFC verifies. -/
theorem cons_complete (H : Hash) :
    ∀ (N : List (List Nat)) (m : Nat) (b : Bool) (R : List Nat), 0 < m → m ≤ N.length →
      (b = true → R = mth H (N.take m)) →
      consRec H m N.length b R (consPath H m N b) = some (mth H (N.take m), mth H N)
  | N, m, b, R, hm0, hmn, hR => by
      by_cases he : m = N.length
      · subst he
        rw [consPath, consRec]
        simp only [↓reduceIte]
        rw [List.take_of_length_le (Nat.le_refl _)] at hR ⊢
        cases b
        · simp
        · simp [hR rfl]
      · have hn2 : 2 ≤ N.length := by omega
        have hk := split2_spec (n := N.length) hn2
        rw [consPath]
        simp only [he, ↓reduceIte, show ¬ N.length ≤ 1 by omega, ↓reduceDIte]
        split
        · rename_i hmk
          rw [consRec_step H m N.length b R _ _ he hn2, ite_pos' hmk]
          have hlen : (N.take (split2 N.length)).length = split2 N.length := by
            rw [List.length_take]; omega
          have := cons_complete H (N.take (split2 N.length)) m b R hm0 (by omega) (by
            intro hb; rw [hR hb, List.take_take, show min m (split2 N.length) = m by omega])
          rw [hlen] at this
          rw [this, List.take_take, show min m (split2 N.length) = m by omega, mth_unfold H N hn2]
          rfl
        · rename_i hmk
          rw [consRec_step H m N.length b R _ _ he hn2, ite_neg' hmk]
          have hlen : (N.drop (split2 N.length)).length = N.length - split2 N.length := List.length_drop
          have := cons_complete H (N.drop (split2 N.length)) (m - split2 N.length) false R (by omega)
            (by rw [hlen]; omega) (fun h => by cases h)
          rw [hlen] at this
          rw [this, mth_unfold H N hn2]
          simp only [Option.map_some]
          congr 2
          obtain ⟨j, hj⟩ := split2_pow (n := N.length)
          have hsm : split2 m = split2 N.length := by rw [hj] at hk ⊢; exact split2_of (by omega) (by omega)
          rw [mth_unfold H (N.take m) (by rw [List.length_take]; omega)]
          rw [List.length_take, show min m N.length = m by omega, hsm, List.take_take,
            show min (split2 N.length) m = split2 N.length by omega, List.drop_take]
termination_by N => N.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-! ## Part 4: the witness quorum against split view (attack A4) -/

/-- The leaf hash of a log entry (a manifest): SHA-256(0x00 ‖ bytes). -/
def logLeaf (H : Hash) (e : List Nat) : List Nat := H (leafIn e)

/-- A checkpoint: the size of the log and its root. -/
structure Checkpoint where
  size : Nat
  root : List Nat

/-- The checkpoint commits to the first `size` entries of the log. -/
def Checkpoint.Of (H : Hash) (log : List (List Nat)) (cp : Checkpoint) : Prop :=
  cp.size ≤ log.length ∧ cp.root = mth H ((log.take cp.size).map (logLeaf H))

/-- The witnesses of an enforcement point: the trusted list, the corrupt ones, the view of the
log of each witness and the checkpoints it cosigned.  An honest witness cosigns only prefixes
of its own append-only view; a corrupt one may cosign anything. -/
structure WitnessNet (H : Hash) where
  trusted : List Nat
  corrupt : List Nat
  view : Nat → List (List Nat)
  cosigned : Nat → Checkpoint → Prop
  honest_sound : ∀ w, w ∉ corrupt → ∀ cp, cosigned w cp → cp.Of H (view w)

/-- What an enforcement point checks before it accepts the manifest M of an epoch (WIRE_SPEC §6):
a checkpoint cosigned by at least t distinct trusted witnesses, and the inclusion of M at the
leaf index idx. -/
structure PepAccepts (H : Hash) (W : WitnessNet H) (t : Nat) (M : List Nat) (idx : Nat) (cp : Checkpoint)
    (path : List (List Nat)) : Prop where
  quorum : ∃ S : List Nat, S.Nodup ∧ t ≤ S.length ∧ ∀ w ∈ S, w ∈ W.trusted ∧ W.cosigned w cp
  incl : verifyIncl H idx cp.size (logLeaf H M) path cp.root

theorem filter_split {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h] <;> omega

/-- **Quorum intersection.**  Two sets of at least t distinct trusted witnesses share a witness
outside the corrupt ones as soon as |trusted| + f < 2t, f bounding the corrupt ones. -/
theorem quorum_intersect (W D S1 S2 : List Nat) (t f : Nat) (h1 : S1.Nodup) (h2 : S2.Nodup)
    (s1 : ∀ w ∈ S1, w ∈ W) (s2 : ∀ w ∈ S2, w ∈ W) (ht1 : t ≤ S1.length) (ht2 : t ≤ S2.length)
    (hD : D.length ≤ f) (hq : W.length + f < 2 * t) : ∃ w, w ∈ S1 ∧ w ∈ S2 ∧ w ∉ D := by
  let I := S1.filter fun w => decide (w ∈ S2)
  let J := S1.filter fun w => !decide (w ∈ S2)
  have hIJ : I.length + J.length = S1.length := filter_split _ S1
  have hJS : J.length + S2.length ≤ W.length := by
    rw [← List.length_append]
    apply nodup_subset_length_le
    · rw [List.nodup_append]
      refine ⟨h1.sublist List.filter_sublist, h2, fun a ha b hb hab => ?_⟩
      subst hab
      simp only [J, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      exact ha.2 hb
    · intro w hw
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · exact s1 w (List.mem_filter.1 hw).1
      · exact s2 w hw
  cases hall : I.all (fun w => decide (w ∈ D)) with
  | true =>
    exfalso
    have : I.length ≤ D.length := nodup_subset_length_le (h1.sublist List.filter_sublist)
      (fun w hw => by simpa using List.all_eq_true.1 hall w hw)
    omega
  | false =>
    rw [List.all_eq_false] at hall
    obtain ⟨w, hw, hwD⟩ := hall
    simp only [I, List.mem_filter, decide_eq_true_eq] at hw
    exact ⟨w, hw.1, hw.2, by simpa using hwD⟩

theorem logLeaf_inj {H : Hash} (hcf : CollisionFree H) {a b : List Nat} (h : logLeaf H a = logLeaf H b) : a = b :=
  (List.cons.inj (hcf _ _ h)).2

/-- **No split view under positional binding.**  If every enforcement point looks for the manifest
of an epoch at the leaf index the epoch fixes, and the trusted witnesses satisfy
|trusted| + f < 2t with at most f corrupt, then two enforcement points never accept two
different manifests for the same epoch — whatever checkpoints they hold. -/
theorem no_split_view {H : Hash} (hcf : CollisionFree H) (hw : Width32 H) (W : WitnessNet H) (t f : Nat)
    (hf : W.corrupt.length ≤ f) (hq : W.trusted.length + f < 2 * t)
    {M1 M2 : List Nat} {idx : Nat} {cp1 cp2 : Checkpoint} {p1 p2 : List (List Nat)}
    (a1 : PepAccepts H W t M1 idx cp1 p1) (a2 : PepAccepts H W t M2 idx cp2 p2) : M1 = M2 := by
  obtain ⟨S1, n1, l1, h1⟩ := a1.quorum
  obtain ⟨S2, n2, l2, h2⟩ := a2.quorum
  obtain ⟨w, w1, w2, wh⟩ := quorum_intersect W.trusted W.corrupt S1 S2 t f n1 n2
    (fun x hx => (h1 x hx).1) (fun x hx => (h2 x hx).1) l1 l2 hf hq
  have o1 := W.honest_sound w wh cp1 (h1 w w1).2
  have o2 := W.honest_sound w wh cp2 (h2 w w2).2
  have hleaf : ∀ (M : List Nat) (cp : Checkpoint) (p : List (List Nat)), cp.Of H (W.view w) →
      verifyIncl H idx cp.size (logLeaf H M) p cp.root → (W.view w)[idx]? = some M := by
    intro M cp p hof hv
    have hs := incl_sound hcf hw cp.size idx (((W.view w).take cp.size).map (logLeaf H)) (logLeaf H M) p cp.root
      (by simp only [List.length_map, List.length_take]; have := hof.1; omega)
      (fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact hw _)
      (hw _) hv.1 hv.2 hof.2
    rw [List.getElem?_map, List.getElem?_take, ite_pos' hv.1] at hs
    cases hv' : (W.view w)[idx]? with
    | none => rw [hv'] at hs; cases hs
    | some v =>
      rw [hv'] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      rw [logLeaf_inj hcf hs]
  have e1 := hleaf M1 cp1 p1 o1 a1.incl
  have e2 := hleaf M2 cp2 p2 o2 a2.incl
  rw [e1] at e2
  exact Option.some.inj e2

/-- **Split view without positional binding (a finding).**  The checks of WIRE v2 — a checkpoint
cosigned by the threshold, and the inclusion of the manifest at the leaf index the bundle
names — do not stop A4 on their own: a log that holds two different manifests for the same
epoch, one after the other, under one checkpoint that the only witness (an honest one)
cosigns, lets one enforcement point accept the first and another the second.  This holds for
every hash function. -/
theorem split_view_without_binding (H : Hash) :
    ∃ (W : WitnessNet H) (M1 M2 : List Nat) (cp : Checkpoint) (p1 p2 : List (List Nat)),
      W.corrupt = [] ∧ M1 ≠ M2 ∧ M1.headD 0 = M2.headD 0 ∧
      PepAccepts H W 1 M1 0 cp p1 ∧ PepAccepts H W 1 M2 1 cp p2 := by
  let log : List (List Nat) := [[5, 0], [5, 1]]
  let cp : Checkpoint := ⟨2, mth H (log.map (logLeaf H))⟩
  have hof : cp.Of H log := ⟨Nat.le_refl _, rfl⟩
  let W : WitnessNet H := ⟨[0], [], fun _ => log, fun _ c => c = cp, fun _ _ c hc => by rw [hc]; exact hof⟩
  have hroot : cp.root = H (nodeIn (logLeaf H [5, 0]) (logLeaf H [5, 1])) := by
    show mth H (log.map (logLeaf H)) = _
    rw [mth_unfold H _ (by simp [log])]
    simp [log, split2, mth_single]
  have hquorum : ∃ S : List Nat, S.Nodup ∧ 1 ≤ S.length ∧ ∀ w ∈ S, w ∈ W.trusted ∧ W.cosigned w cp :=
    ⟨[0], by simp, by simp, fun w hw => by simp at hw; subst hw; exact ⟨by simp [W], rfl⟩⟩
  refine ⟨W, [5, 0], [5, 1], cp, [logLeaf H [5, 1]], [logLeaf H [5, 0]], rfl, by simp, rfl,
    ⟨hquorum, ⟨(show (0 : Nat) < 2 by decide), ?_⟩⟩, ⟨hquorum, ⟨(show (1 : Nat) < 2 by decide), ?_⟩⟩⟩
  · rw [hroot]
    show rootFrom H 0 2 (logLeaf H [5, 0]) ([] ++ [logLeaf H [5, 1]]) = _
    rw [rootFrom_step H 0 2 _ [] _ (by omega)]
    simp [split2, rootFrom_base]
  · rw [hroot]
    show rootFrom H 1 2 (logLeaf H [5, 1]) ([] ++ [logLeaf H [5, 0]]) = _
    rw [rootFrom_step H 1 2 _ [] _ (by omega)]
    simp [split2, rootFrom_base]

/-- **An enforcement point that pins its last checkpoint sees an append-only log.**  If it holds
the checkpoint of the log L and accepts a later checkpoint of the log L′ with a consistency
proof that verifies, then L is a prefix of L′. -/
theorem pep_append_only {H : Hash} (hcf : CollisionFree H) (hw : Width32 H) (L L' : List (List Nat))
    (proof : List (List Nat))
    (h : verifyCons H L.length L'.length (mth H (L.map (logLeaf H))) (mth H (L'.map (logLeaf H))) proof) :
    L = L'.take L.length := by
  have hc := consistency_sound hcf hw (L.map (logLeaf H)) (L'.map (logLeaf H)) proof
    (fun x hx => by rw [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact hw _)
    (fun x hx => by rw [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact hw _)
    (by simpa using h)
  rw [List.length_map, ← List.map_take] at hc
  have hinj : ∀ (A B : List (List Nat)), A.map (logLeaf H) = B.map (logLeaf H) → A = B := by
    intro A
    induction A with
    | nil => intro B hB; cases B with
      | nil => rfl
      | cons _ _ => cases hB
    | cons a A ih =>
      intro B hB
      cases B with
      | nil => cases hB
      | cons b B =>
        simp only [List.map_cons, List.cons.injEq] at hB
        rw [logLeaf_inj hcf hB.1, ih B hB.2]
  exact hinj _ _ hc

/-! ## Part 5: the Merkle binding of the page index and the end-to-end theorem -/

/-- A page with its children replaced by their hashes: what the bytes of a page encode
(WIRE_SPEC §4: a slot carries the header and the hash of its child). -/
inductive PageNode
  | rule (pid : Nat) (eff : Eff) (target : Fm) (cond : Option Fm) (obs : List ObExpr)
  | policy (pid : Nat) (alg : Alg) (ordered rc : Bool) (target : Fm) (obs : List ObExpr)
      (slots : List (Hdr × List Nat))
  | split (pid : Nat) (alg : Alg) (slots : List (Hdr × List Nat))

mutual
/-- The page id: the hash of 0x02 ‖ the bytes of the page. -/
def Page.hashWith (H : Hash) (enc : PageNode → List Nat) : Page → List Nat
  | .rule pid e tg cond obs => H (pageIn (enc (.rule pid e tg cond obs)))
  | .policy pid a ord rc tg obs slots =>
      H (pageIn (enc (.policy pid a ord rc tg obs (Slots.hashWith H enc slots))))
  | .split pid a slots => H (pageIn (enc (.split pid a (Slots.hashWith H enc slots))))
/-- The slots of a page as they are written in it: header and hash of the child. -/
def Slots.hashWith (H : Hash) (enc : PageNode → List Nat) : Slots → List (Hdr × List Nat)
  | .nil => []
  | .cons h ch rest => (h, Page.hashWith H enc ch) :: Slots.hashWith H enc rest
end

theorem pageNode_of_hash {H : Hash} (hcf : CollisionFree H) {enc : PageNode → List Nat}
    (henc : Function.Injective enc) {a b : PageNode} (h : H (pageIn (enc a)) = H (pageIn (enc b))) : a = b :=
  henc (List.cons.inj (hcf _ _ h)).2

mutual
/-- **Merkle binding of the index.**  Under a collision-resistant hash and an injective page
encoding, the hash of a page determines the whole page tree below it: kinds, page numbers,
targets, conditions, expressions, headers and children. -/
theorem Page.hash_inj {H : Hash} (hcf : CollisionFree H) {enc : PageNode → List Nat}
    (henc : Function.Injective enc) : ∀ (p q : Page), Page.hashWith H enc p = Page.hashWith H enc q → p = q
  | .rule .., .rule .., h => by
      have := pageNode_of_hash hcf henc h
      cases this; rfl
  | .rule .., .policy .., h => by have := pageNode_of_hash hcf henc h; cases this
  | .rule .., .split .., h => by have := pageNode_of_hash hcf henc h; cases this
  | .policy .., .rule .., h => by have := pageNode_of_hash hcf henc h; cases this
  | .policy _ _ _ _ _ _ s, .policy _ _ _ _ _ _ s', h => by
      have hn := pageNode_of_hash hcf henc h
      simp only [PageNode.policy.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hs⟩ := hn
      rw [Slots.hash_inj hcf henc s s' hs]
  | .policy .., .split .., h => by have := pageNode_of_hash hcf henc h; cases this
  | .split .., .rule .., h => by have := pageNode_of_hash hcf henc h; cases this
  | .split .., .policy .., h => by have := pageNode_of_hash hcf henc h; cases this
  | .split _ _ s, .split _ _ s', h => by
      have hn := pageNode_of_hash hcf henc h
      simp only [PageNode.split.injEq] at hn
      obtain ⟨rfl, rfl, hs⟩ := hn
      rw [Slots.hash_inj hcf henc s s' hs]
theorem Slots.hash_inj {H : Hash} (hcf : CollisionFree H) {enc : PageNode → List Nat}
    (henc : Function.Injective enc) : ∀ (s s' : Slots), Slots.hashWith H enc s = Slots.hashWith H enc s' → s = s'
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => by simp [Slots.hashWith] at h
  | .cons .., .nil, h => by simp [Slots.hashWith] at h
  | .cons hd ch rest, .cons hd' ch' rest', h => by
      simp only [Slots.hashWith, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, hc⟩, hr⟩ := h
      rw [Page.hash_inj hcf henc ch ch' hc, Slots.hash_inj hcf henc rest rest' hr]
end

/-- Two indexes with the same root hash and the same root header are the same index. -/
theorem Index.eq_of_hash {H : Hash} (hcf : CollisionFree H) {enc : PageNode → List Nat}
    (henc : Function.Injective enc) {ix ix' : Index} (hh : Page.hashWith H enc ix.root = Page.hashWith H enc ix'.root)
    (hd : ix.rootHdr = ix'.rootHdr) : ix = ix' := by
  cases ix; cases ix'
  simp only at hh hd
  rw [Page.hash_inj hcf henc _ _ hh, hd]

/-- The owner of a store: for every epoch it publishes the index of its store and signs one
manifest, which binds the epoch, the root hash of that index and the root header. -/
structure Owner (H : Hash) (enc : PageNode → List Nat) where
  index : Nat → Index
  manifest : Nat → List Nat
  /-- The decoding of a manifest that the enforcement point applies. -/
  decode : List Nat → Option (Nat × List Nat × Hdr)
  decode_manifest : ∀ e, decode (manifest e) = some (e, Page.hashWith H enc (index e).root, (index e).rootHdr)
  /-- The messages the owner signed. -/
  signed : List Nat → Prop
  signs_only : ∀ m, signed m → ∃ e, m = manifest e

/-- Symbolic unforgeability: every message that verifies under the pinned key was signed by
the owner. -/
def Unforgeable (verify : List Nat → List Nat → Bool) (signed : List Nat → Prop) : Prop :=
  ∀ m s, verify m s = true → signed m

/-- The index an accepted manifest names is the owner's index of its epoch. -/
theorem accepted_manifest {H : Hash} {enc : PageNode → List Nat} (O : Owner H enc)
    (verify : List Nat → List Nat → Bool) (hunf : Unforgeable verify O.signed) (m s : List Nat)
    (hsig : verify m s = true) (e : Nat) (rootHash : List Nat) (rootHdr : Hdr)
    (hdec : O.decode m = some (e, rootHash, rootHdr)) :
    rootHash = Page.hashWith H enc (O.index e).root ∧ rootHdr = (O.index e).rootHdr := by
  obtain ⟨e', rfl⟩ := O.signs_only m (hunf m s hsig)
  rw [O.decode_manifest e'] at hdec
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  obtain ⟨rfl, rfl, rfl⟩ := hdec
  exact ⟨rfl, rfl⟩

/-- **End-to-end certified decision.**  Under collision resistance (with the domain bytes of
WIRE_SPEC §2), an injective page encoding and an unforgeable signature: if the enforcement
point accepts a manifest under the pinned key, the pages of the certificate chain by their
hashes to the root hash and header that the manifest binds, and the checker accepts the cut
for d, then d is the decision of the owner's store of that epoch on every request that agrees
with the read keys. -/
theorem end_to_end_certified_decision {H : Hash} (hcf : CollisionFree H) {enc : PageNode → List Nat}
    (henc : Function.Injective enc) (O : Owner H enc) (verify : List Nat → List Nat → Bool)
    (hunf : Unforgeable verify O.signed) (m s : List Nat) (hsig : verify m s = true)
    (e : Nat) (rootHash : List Nat) (rootHdr : Hdr) (hdec : O.decode m = some (e, rootHash, rootHdr))
    (ix' : Index) (hchain : Page.hashWith H enc ix'.root = rootHash) (hhdr : ix'.rootHdr = rootHdr)
    (hv : (O.index e).Valid) (c : Cfg) (hn : c.naive = false) (d : V6) (hacc : ix'.accepts c d)
    (r : Req) (hag : Agrees c.K r) : (O.index e).value r = d := by
  obtain ⟨h1, h2⟩ := accepted_manifest O verify hunf m s hsig e rootHash rootHdr hdec
  have : ix' = O.index e := Index.eq_of_hash hcf henc (hchain.trans h1) (hhdr.trans h2)
  subst this
  exact certificate_sound _ hv c hn r hag d hacc

/-- **End-to-end certified decision, obligations and advice.**  As above, and if the obligation
test of WIRE v2.1 returns the list L of instances, then L is exactly W_μ of the owner's store
of that epoch (its obligations and advice for the decision d, under the semantics μ): no
instance can be added, dropped or changed (attacks A3 and A5). -/
theorem end_to_end_certified_obligations {H : Hash} (hcf : CollisionFree H) {enc : PageNode → List Nat}
    (henc : Function.Injective enc) (O : Owner H enc) (verify : List Nat → List Nat → Bool)
    (hunf : Unforgeable verify O.signed) (m s : List Nat) (hsig : verify m s = true)
    (e : Nat) (rootHash : List Nat) (rootHdr : Hdr) (hdec : O.decode m = some (e, rootHash, rootHdr))
    (ix' : Index) (hchain : Page.hashWith H enc ix'.root = rootHash) (hhdr : ix'.rootHdr = rootHdr)
    (hr : (O.index e).ObReady) (c : Cfg) (hn : c.naive = false) (d : Eff) (μ : ObMode) (L : List Inst)
    (hacc : ix'.accepts c d.toV) (hproc : ix'.obligations false μ d c = some L) (r : Req)
    (hag : Agrees c.K r) : (O.index e).value r = d.toV ∧ (O.index e).root.W r μ d = L := by
  obtain ⟨h1, h2⟩ := accepted_manifest O verify hunf m s hsig e rootHash rootHdr hdec
  have : ix' = O.index e := Index.eq_of_hash hcf henc (hchain.trans h1) (hhdr.trans h2)
  subst this
  obtain ⟨hd, hw, _⟩ := theorem7_v21 _ hr c hn d hacc μ L hproc r hag
  exact ⟨hd, hw⟩

/-- **Two enforcement points agree (A4 closed).**  Even if the signing key signs two manifests
for one epoch, two enforcement points that accept a manifest of the epoch at the leaf index the
epoch fixes, under checkpoints of a witness quorum with |trusted| + f < 2t, hold the same
manifest; checking certificates for the same request against the pages it binds, they certify
the same decision and the same obligations and advice. -/
theorem pep_agreement {H : Hash} (hcf : CollisionFree H) (hw : Width32 H) {enc : PageNode → List Nat}
    (henc : Function.Injective enc) (W : WitnessNet H) (t f : Nat) (hf : W.corrupt.length ≤ f)
    (hq : W.trusted.length + f < 2 * t) (decode : List Nat → Option (Nat × List Nat × Hdr))
    {M1 M2 : List Nat} {idx : Nat} {cp1 cp2 : Checkpoint} {p1 p2 : List (List Nat)}
    (a1 : PepAccepts H W t M1 idx cp1 p1) (a2 : PepAccepts H W t M2 idx cp2 p2)
    {e1 e2 : Nat} {rh1 rh2 : List Nat} {hd1 hd2 : Hdr}
    (hdec1 : decode M1 = some (e1, rh1, hd1)) (hdec2 : decode M2 = some (e2, rh2, hd2))
    (ix1 ix2 : Index) (hc1 : Page.hashWith H enc ix1.root = rh1) (hh1 : ix1.rootHdr = hd1)
    (hc2 : Page.hashWith H enc ix2.root = rh2) (hh2 : ix2.rootHdr = hd2) (hr : ix1.ObReady)
    (c1 c2 : Cfg) (hn1 : c1.naive = false) (hn2 : c2.naive = false) (d1 d2 : Eff) (μ : ObMode)
    (L1 L2 : List Inst) (hacc1 : ix1.accepts c1 d1.toV) (hacc2 : ix2.accepts c2 d2.toV)
    (hp1 : ix1.obligations false μ d1 c1 = some L1) (hp2 : ix2.obligations false μ d2 c2 = some L2)
    (r : Req) (hag1 : Agrees c1.K r) (hag2 : Agrees c2.K r) : d1 = d2 ∧ L1 = L2 := by
  have hM := no_split_view hcf hw W t f hf hq a1 a2
  subst hM
  rw [hdec1] at hdec2
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec2
  obtain ⟨_, rfl, rfl⟩ := hdec2
  have : ix2 = ix1 := Index.eq_of_hash hcf henc (hc2.trans hc1.symm) (hh2.trans hh1.symm)
  subst this
  obtain ⟨v1, w1, _⟩ := theorem7_v21 _ hr c1 hn1 d1 hacc1 μ L1 hp1 r hag1
  obtain ⟨v2, w2, _⟩ := theorem7_v21 _ hr c2 hn2 d2 hacc2 μ L2 hp2 r hag2
  have hd : d1 = d2 := by
    rw [v1] at v2
    cases d1 <;> cases d2 <;> first | rfl | cases v2
  subst hd
  exact ⟨rfl, w1.symm.trans w2⟩

end CertHier
