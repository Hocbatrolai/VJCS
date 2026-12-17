/-
  CertHier.Tiers — the tier-identity law of the WAN experiments and the decision
  preservation of the hybrid strategy HYB (U4, Sections 0.1-D, 0.1-F and 11).

  A strategy σ opens pages in batches.  With the first L levels of the index already at
  the enforcement point (level 0 in the manifest, levels 1 … L−1 in its cache), a batch
  costs a network round trip exactly when one of its pages is at level ≥ L.

    * Source invariance: a page taken from the cache passes the same hash check as a page
      fetched from the network, so the sequence of batches does not depend on L.
    * Tier law:  rt_σ(q, L) = |{ b ∈ batches_σ(q) : depth(b) ≥ L }|,
      hence      rt(L) − rt(L+1) = profile(L).
    * HYB (decide locally from the cached levels, otherwise one one-shot request) returns
      the standard decision in both branches and never needs more than one round trip.
-/
import CertHier.Soundness

namespace CertHier

/-! ## Strategies, sources and traces -/

section Tier
variable {Id Pg S : Type}

/-- A deterministic batch strategy: from its state it names the next batch of pages to
open (or stops), and it absorbs the verified pages it receives. -/
structure Strategy (Id Pg S : Type) where
  next : S → Option (List Id)
  absorb : S → List (Id × Pg) → S

/-- The batches a strategy opens when every page comes from the source `src`
(at most `fuel` batches). -/
def runTrace (σ : Strategy Id Pg S) (src : Id → Pg) : Nat → S → List (List Id)
  | 0, _ => []
  | fuel + 1, s =>
    match σ.next s with
    | none => []
    | some b => b :: runTrace σ src fuel (σ.absorb s (b.map fun id => (id, src id)))

/-- The run of the enforcement point with L levels at hand: a page of level < L is taken
from the cache, any other page from the network; the result is the list of batches and the
number of network round trips (one per batch that holds a page of level ≥ L). -/
def runTier (σ : Strategy Id Pg S) (depth : Id → Nat) (cache net : Id → Pg) (L : Nat) :
    Nat → S → List (List Id) × Nat
  | 0, _ => ([], 0)
  | fuel + 1, s =>
    match σ.next s with
    | none => ([], 0)
    | some b =>
      let pages := b.map fun id => (id, if depth id < L then cache id else net id)
      let r := runTier σ depth cache net L fuel (σ.absorb s pages)
      (b :: r.1, r.2 + (if b.any (fun id => decide (L ≤ depth id)) then 1 else 0))

/-- The hash check of the enforcement point is collision-free on the store: a page that
passes the check for an identifier is the page of the signed store. -/
def HashSound (ok : Id → Pg → Bool) (store : Id → Pg) : Prop :=
  ∀ id p, ok id p = true → p = store id

/-- A source whose pages all pass the hash check (the enforcement point refuses any other
page, whether it comes from the cache or from the network). -/
def Verified (ok : Id → Pg → Bool) (src : Id → Pg) : Prop := ∀ id, ok id (src id) = true

/-- **Source invariance.**  Two verified sources lead a strategy through the same batches:
the trace depends on the content of the pages, not on where they come from. -/
theorem runTrace_source_invariant (σ : Strategy Id Pg S) (ok : Id → Pg → Bool) (store : Id → Pg)
    (hs : HashSound ok store) (src : Id → Pg) (hv : Verified ok src) :
    ∀ (fuel : Nat) (s : S), runTrace σ src fuel s = runTrace σ store fuel s := by
  have hsrc : src = store := funext fun id => hs id _ (hv id)
  intro fuel s; rw [hsrc]

/-- Number of batches of a trace that hold a page of level ≥ L. -/
def rtOf (depth : Id → Nat) (L : Nat) (trace : List (List Id)) : Nat :=
  (trace.filter fun b => b.any fun id => decide (L ≤ depth id)).length

theorem runTier_same (σ : Strategy Id Pg S) (depth : Id → Nat) (src : Id → Pg) (L : Nat) :
    ∀ (fuel : Nat) (s : S),
      (runTier σ depth src src L fuel s).1 = runTrace σ src fuel s ∧
      (runTier σ depth src src L fuel s).2 = rtOf depth L (runTrace σ src fuel s) := by
  intro fuel
  induction fuel with
  | zero => intro s; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro s
    simp only [runTier, runTrace]
    cases hnext : σ.next s with
    | none => exact ⟨rfl, rfl⟩
    | some b =>
      simp only
      have hpages : (b.map fun id => (id, if depth id < L then src id else src id))
          = b.map fun id => (id, src id) := by
        apply List.map_congr_left; intro id _; simp
      rw [hpages]
      obtain ⟨h1, h2⟩ := ih (σ.absorb s (b.map fun id => (id, src id)))
      refine ⟨by rw [h1], ?_⟩
      rw [h2]
      simp only [rtOf, List.filter_cons]
      split <;> simp

/-- **Tier law, operational form.**  With verified cache and network, the run with L levels
at hand opens exactly the batches of the cache-free run, and its number of round trips is
the number of those batches that hold a page of level ≥ L. -/
theorem runTier_eq (σ : Strategy Id Pg S) (depth : Id → Nat) (ok : Id → Pg → Bool)
    (store : Id → Pg) (hs : HashSound ok store) (cache net : Id → Pg)
    (hc : Verified ok cache) (hn : Verified ok net) (L : Nat) :
    ∀ (fuel : Nat) (s : S),
      (runTier σ depth cache net L fuel s).1 = runTrace σ store fuel s ∧
      (runTier σ depth cache net L fuel s).2 = rtOf depth L (runTrace σ store fuel s) := by
  have hcache : cache = store := funext fun id => hs id _ (hc id)
  have hnet : net = store := funext fun id => hs id _ (hn id)
  rw [hcache, hnet]
  exact runTier_same σ depth store L

/-- The level of a batch: the level of its deepest page. -/
def batchDepth (depth : Id → Nat) (b : List Id) : Nat := b.foldl (fun m id => max m (depth id)) 0

theorem foldl_max_ge (depth : Id → Nat) (b : List Id) (m L : Nat) :
    L ≤ b.foldl (fun m id => max m (depth id)) m ↔ (L ≤ m ∨ ∃ id ∈ b, L ≤ depth id) := by
  induction b generalizing m with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    constructor
    · rintro (h | ⟨id, hid, h⟩)
      · by_cases hm : L ≤ m
        · exact Or.inl hm
        · exact Or.inr ⟨x, Or.inl rfl, by omega⟩
      · exact Or.inr ⟨id, Or.inr hid, h⟩
    · rintro (h | ⟨id, hid | hid, h⟩)
      · exact Or.inl (by omega)
      · subst hid; exact Or.inl (by omega)
      · exact Or.inr ⟨id, hid, h⟩

/-- A batch holds a page of level ≥ L exactly when its level is ≥ L (for L ≥ 1, and for
L = 0 when the batch is not empty). -/
theorem any_depth_iff (depth : Id → Nat) (b : List Id) (L : Nat) (h : 1 ≤ L ∨ b ≠ []) :
    (b.any fun id => decide (L ≤ depth id)) = decide (L ≤ batchDepth depth b) := by
  have key : (∃ id ∈ b, L ≤ depth id) ↔ L ≤ batchDepth depth b := by
    unfold batchDepth
    rw [foldl_max_ge]
    constructor
    · exact Or.inr
    · rintro (h0 | h1)
      · rcases h with h | h
        · omega
        · obtain ⟨id, hid⟩ := List.exists_mem_of_ne_nil b h
          exact ⟨id, hid, by omega⟩
      · exact h1
  by_cases hL : L ≤ batchDepth depth b
  · have := key.2 hL
    simp only [hL, decide_true, List.any_eq_true, decide_eq_true_eq]
    exact this
  · have hno : ¬ ∃ id ∈ b, L ≤ depth id := fun h' => hL (key.1 h')
    simp only [hL, decide_false, List.any_eq_false, decide_eq_true_eq]
    exact fun id hid hle => hno ⟨id, hid, hle⟩

/-- Number of batches of level ≥ L. -/
def countGe (depth : Id → Nat) (L : Nat) (trace : List (List Id)) : Nat :=
  (trace.filter fun b => decide (L ≤ batchDepth depth b)).length

/-- profile(L): number of batches whose deepest page is at level exactly L. -/
def profile (depth : Id → Nat) (L : Nat) (trace : List (List Id)) : Nat :=
  (trace.filter fun b => decide (batchDepth depth b = L)).length

theorem rtOf_eq_countGe (depth : Id → Nat) (L : Nat) (trace : List (List Id))
    (h : 1 ≤ L ∨ ∀ b ∈ trace, b ≠ []) : rtOf depth L trace = countGe depth L trace := by
  unfold rtOf countGe
  congr 1
  apply List.filter_congr
  intro b hb
  exact any_depth_iff depth b L (h.elim Or.inl fun h' => Or.inr (h' b hb))

/-- **Tier-identity law** (U4, Section 11).  For a strategy σ with verified cache and
network and the first L levels at hand (L ≥ 1, or L = 0 with non-empty batches):
        rt_σ(q, L) = |{ b ∈ batches_σ(q) : depth(b) ≥ L }|,
where batches_σ(q) is the trace of the cache-free run. -/
theorem tier_law (σ : Strategy Id Pg S) (depth : Id → Nat) (ok : Id → Pg → Bool)
    (store : Id → Pg) (hs : HashSound ok store) (cache net : Id → Pg)
    (hc : Verified ok cache) (hn : Verified ok net) (L fuel : Nat) (s : S)
    (h : 1 ≤ L ∨ ∀ b ∈ runTrace σ store fuel s, b ≠ []) :
    (runTier σ depth cache net L fuel s).2 = countGe depth L (runTrace σ store fuel s) := by
  rw [(runTier_eq σ depth ok store hs cache net hc hn L fuel s).2]
  exact rtOf_eq_countGe depth L _ h

/-- The batches do not depend on the number of levels at hand. -/
theorem tier_trace_invariant (σ : Strategy Id Pg S) (depth : Id → Nat) (ok : Id → Pg → Bool)
    (store : Id → Pg) (hs : HashSound ok store) (cache net cache' net' : Id → Pg)
    (hc : Verified ok cache) (hn : Verified ok net) (hc' : Verified ok cache')
    (hn' : Verified ok net') (L L' fuel : Nat) (s : S) :
    (runTier σ depth cache net L fuel s).1 = (runTier σ depth cache' net' L' fuel s).1 := by
  rw [(runTier_eq σ depth ok store hs cache net hc hn L fuel s).1,
    (runTier_eq σ depth ok store hs cache' net' hc' hn' L' fuel s).1]

/-- Counting identity behind the corollary: batches of level ≥ L are those of level
exactly L and those of level ≥ L + 1. -/
theorem countGe_succ (depth : Id → Nat) (L : Nat) (trace : List (List Id)) :
    countGe depth L trace = countGe depth (L + 1) trace + profile depth L trace := by
  unfold countGe profile
  induction trace with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.filter_cons]
    by_cases h1 : L + 1 ≤ batchDepth depth b
    · have h0 : L ≤ batchDepth depth b := by omega
      have h2 : ¬ batchDepth depth b = L := by omega
      simp [h0, h1, h2]; omega
    · by_cases h2 : batchDepth depth b = L
      · have h3 : ¬ (L + 1 ≤ L) := Nat.not_succ_le_self L
        simp [h2, h3]; omega
      · have h0 : ¬ L ≤ batchDepth depth b := by omega
        simp [h0, h1, h2]; omega

/-- **Corollary of the tier law.**  rt(L) − rt(L+1) = profile(L): inlining level L saves
exactly the batches whose deepest page is at level L. -/
theorem tier_law_profile (σ : Strategy Id Pg S) (depth : Id → Nat) (ok : Id → Pg → Bool)
    (store : Id → Pg) (hs : HashSound ok store) (cache net : Id → Pg)
    (hc : Verified ok cache) (hn : Verified ok net) (L fuel : Nat) (s : S)
    (h : 1 ≤ L ∨ ∀ b ∈ runTrace σ store fuel s, b ≠ []) :
    (runTier σ depth cache net L fuel s).2 =
      (runTier σ depth cache net (L + 1) fuel s).2 + profile depth L (runTrace σ store fuel s) := by
  rw [tier_law σ depth ok store hs cache net hc hn L fuel s h,
    tier_law σ depth ok store hs cache net hc hn (L + 1) fuel s (Or.inl (by omega))]
  exact countGe_succ depth L _

/-- More levels at hand never cost more round trips. -/
theorem tier_monotone (σ : Strategy Id Pg S) (depth : Id → Nat) (ok : Id → Pg → Bool)
    (store : Id → Pg) (hs : HashSound ok store) (cache net : Id → Pg)
    (hc : Verified ok cache) (hn : Verified ok net) (L fuel : Nat) (s : S)
    (h : 1 ≤ L ∨ ∀ b ∈ runTrace σ store fuel s, b ≠ []) :
    (runTier σ depth cache net (L + 1) fuel s).2 ≤ (runTier σ depth cache net L fuel s).2 := by
  rw [tier_law_profile σ depth ok store hs cache net hc hn L fuel s h]
  omega

/-- With every level at hand no round trip is left: if L exceeds the level of every page,
the request is decided locally. -/
theorem tier_all_local (σ : Strategy Id Pg S) (depth : Id → Nat) (ok : Id → Pg → Bool)
    (store : Id → Pg) (hs : HashSound ok store) (cache net : Id → Pg)
    (hc : Verified ok cache) (hn : Verified ok net) (L fuel : Nat) (s : S)
    (hL : ∀ id, depth id < L) : (runTier σ depth cache net L fuel s).2 = 0 := by
  rw [(runTier_eq σ depth ok store hs cache net hc hn L fuel s).2]
  unfold rtOf
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro b _
  simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
  intro id _ hle
  have := hL id
  omega

end Tier

/-! ## The hybrid strategy HYB -/

/-- The decision a cut certifies, if any: the d with V(C) = {d}. -/
def Index.decided (ix : Index) (c : Cfg) : Option V6 :=
  (Enum.all (α := V6)).find? fun d => acceptsB ix c d

theorem Index.decided_some (ix : Index) (c : Cfg) (d : V6) (h : ix.decided c = some d) :
    ix.accepts c d := by
  unfold Index.decided at h
  have := List.find?_some h
  exact (acceptsB_iff ix c d).1 this

theorem Index.decided_of_accepts (ix : Index) (c : Cfg) (d : V6) (h : ix.accepts c d) :
    ix.decided c = some d := by
  unfold Index.decided
  cases hf : (Enum.all (α := V6)).find? fun d => acceptsB ix c d with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd ((acceptsB_iff ix c d).2 h) (hf d (Enum.complete d))
  | some d' =>
    have h' := (acceptsB_iff ix c d').1 (List.find?_some hf)
    have e : St.v d = St.v d' := h'.mem_single h.single_mem
    rw [St.v.inj e]

/-- HYB: try to decide from the levels at hand (`local`); if they do not certify a
decision, send one one-shot request and check the certificate it returns (`shot`). -/
def hyb (ix : Index) (cLocal cShot : Cfg) : Option V6 :=
  match ix.decided cLocal with
  | some d => some d
  | none => ix.decided cShot

/-- Round trips of HYB: none when the local levels decide, one otherwise. -/
def hybRoundTrips (ix : Index) (cLocal : Cfg) : Nat :=
  match ix.decided cLocal with
  | some _ => 0
  | none => 1

/-- **HYB preserves the decision.**  Whatever HYB returns — from the local levels or from
the one-shot certificate — is the standard decision of the request. -/
theorem hyb_sound (ix : Index) (hv : ix.Valid) (cLocal cShot : Cfg) (hn : cLocal.naive = false)
    (hn' : cShot.naive = false) (r : Req) (hr : Agrees cLocal.K r) (hr' : Agrees cShot.K r)
    (d : V6) (h : hyb ix cLocal cShot = some d) : d = ix.value r := by
  unfold hyb at h
  cases hl : ix.decided cLocal with
  | some d' =>
    rw [hl] at h
    simp only [Option.some.injEq] at h
    subst h
    exact (certificate_sound ix hv cLocal hn r hr _ (ix.decided_some cLocal _ hl)).symm
  | none =>
    rw [hl] at h
    exact (certificate_sound ix hv cShot hn' r hr' _ (ix.decided_some cShot _ h)).symm

/-- **HYB agrees with the one-shot strategy.**  If the one-shot certificate certifies d,
HYB returns d as well, with at most one round trip. -/
theorem hyb_eq_oneShot (ix : Index) (hv : ix.Valid) (cLocal cShot : Cfg) (hn : cLocal.naive = false)
    (hn' : cShot.naive = false) (r : Req) (hr : Agrees cLocal.K r) (hr' : Agrees cShot.K r)
    (d : V6) (hshot : ix.decided cShot = some d) :
    hyb ix cLocal cShot = some d ∧ hybRoundTrips ix cLocal ≤ 1 := by
  have hd := certificate_sound ix hv cShot hn' r hr' d (ix.decided_some cShot d hshot)
  constructor
  · unfold hyb
    cases hl : ix.decided cLocal with
    | some d' =>
      have := certificate_sound ix hv cLocal hn r hr d' (ix.decided_some cLocal d' hl)
      simp only [Option.some.injEq]
      rw [← this, hd]
    | none => exact hshot
  · unfold hybRoundTrips
    cases ix.decided cLocal <;> simp

/-- If the local levels decide, every larger cut — the one-shot certificate joined with
the local levels in particular — certifies the same decision (Proposition 8). -/
theorem hyb_local_stable (ix : Index) (hv : ix.Valid) (cLocal c : Cfg) (hle : cLocal.le c)
    (r : Req) (hr : Agrees c.K r) (d : V6) (h : ix.decided cLocal = some d) :
    ix.decided c = some d := by
  apply ix.decided_of_accepts
  have hacc := ix.decided_some cLocal d h
  have hr0 : Agrees cLocal.K r := Known.le_trans hle.K hr
  have hd := certificate_sound ix hv cLocal hle.n r hr0 d hacc
  unfold Index.accepts at *
  rw [setEq_singleton] at hacc ⊢
  refine ⟨?_, fun x hx => hacc.2 x (ix.V_mono hv hle hx)⟩
  rw [← hd]
  exact ix.value_mem_V hv c hle.n' r hr

/-- HYB decides locally with zero round trips exactly when the levels at hand certify. -/
theorem hyb_zero_iff (ix : Index) (cLocal : Cfg) :
    hybRoundTrips ix cLocal = 0 ↔ ∃ d, ix.accepts cLocal d := by
  unfold hybRoundTrips
  cases hl : ix.decided cLocal with
  | some d => simp only [true_iff]; exact ⟨d, ix.decided_some cLocal d hl⟩
  | none =>
    simp only [Nat.one_ne_zero, false_iff]
    rintro ⟨d, hd⟩
    rw [ix.decided_of_accepts cLocal d hd] at hl
    cases hl

end CertHier
