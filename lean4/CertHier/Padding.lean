/-
  CertHier.Padding — Theorem 2 (sensitivity-typed power-of-b padding: the padded page count,
  and the padded byte length of a response frame, range over a fixed set of at most m values),
  Corollary 3 (paced release) and Corollary 4 (multiplicative overhead of the padding)
  (M3/M4 manuscript, Section "Volume and Timing Leakage"; WIRE_SPEC §11).

  What is proved here is the combinatorial core: the support of the observable has at most m
  elements, and the observable is a function of the padded count alone.  The step from a
  support of m values to I(H; observable | V) ≤ log₂ m bits is the Hartley bound
  H(X) ≤ log₂ |supp X| of information theory; it is cited, not mechanised.
-/
import CertHier.Basic

namespace CertHier

/-! ## The exponent ⌈log_b max(1, s)⌉ and the padded count B_b(s) -/

/-- The least j ≥ j₀ with s ≤ b^j, searched with fuel. -/
def clogAux (b s : Nat) : Nat → Nat → Nat
  | 0, j => j
  | fuel + 1, j => if s ≤ b ^ j then j else clogAux b s fuel (j + 1)

/-- ⌈log_b max(1, s)⌉: the least j with s ≤ b^j. -/
def clog (b s : Nat) : Nat := clogAux b s s 0

/-- B_b(s) = b^⌈log_b max(1, s)⌉: the page count rounded up to a power of b
(`B(n) = 2^⌈log₂ max(1, n)⌉` of the paper for b = 2; B(0) = 1). -/
def padCount (b s : Nat) : Nat := b ^ clog b s

/-- The capped rule B_N(s) = min(N, B_b(s)) of the paper. -/
def padCap (b N s : Nat) : Nat := min N (padCount b s)

theorem lt_pow_self' {b : Nat} (hb : 2 ≤ b) : ∀ n : Nat, n < b ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := lt_pow_self' hb n
      have h2 : (n + 1) * 2 ≤ b ^ n * b := Nat.mul_le_mul ih hb
      rw [Nat.pow_succ]
      omega

theorem pow_le_pow' {b : Nat} (hb : 1 ≤ b) {i j : Nat} (h : i ≤ j) : b ^ i ≤ b ^ j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases hij : i ≤ j
    · have := ih hij
      rw [Nat.pow_succ]
      have : b ^ j * 1 ≤ b ^ j * b := Nat.mul_le_mul_left _ hb
      omega
    · have : i = j + 1 := by omega
      subst this; exact Nat.le_refl _

theorem pow_lt_pow' {b : Nat} (hb : 2 ≤ b) {i j : Nat} (h : i < j) : b ^ i < b ^ j := by
  have h1 : b ^ (i + 1) ≤ b ^ j := pow_le_pow' (by omega) h
  have hpos : 0 < b ^ i := Nat.pow_pos (by omega)
  have h2 : b ^ i * 2 ≤ b ^ i * b := Nat.mul_le_mul_left _ hb
  rw [Nat.pow_succ] at h1
  omega

theorem clogAux_spec {b s : Nat} (hb : 2 ≤ b) :
    ∀ fuel j, (∀ i < j, b ^ i < s) → s ≤ j + fuel →
      s ≤ b ^ clogAux b s fuel j ∧ ∀ i < clogAux b s fuel j, b ^ i < s
  | 0, j, hinv, hs => by
      simp only [clogAux]
      exact ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_pow_self' hb j)), hinv⟩
  | fuel + 1, j, hinv, hs => by
      simp only [clogAux]
      split
      · rename_i h; exact ⟨h, hinv⟩
      · rename_i h
        apply clogAux_spec hb fuel (j + 1) _ (by omega)
        intro i hi
        by_cases hij : i < j
        · exact hinv i hij
        · have : i = j := by omega
          subst this; omega

/-- s ≤ b^⌈log_b s⌉, and no smaller exponent works. -/
theorem clog_spec {b s : Nat} (hb : 2 ≤ b) : s ≤ b ^ clog b s ∧ ∀ i < clog b s, b ^ i < s :=
  clogAux_spec hb s 0 (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)

theorem clog_le {b s K : Nat} (hb : 2 ≤ b) (hs : s ≤ b ^ K) : clog b s ≤ K := by
  have := (clog_spec (s := s) hb).2
  by_cases h : clog b s ≤ K
  · exact h
  · have := this K (by omega); omega

theorem clog_mono {b s t : Nat} (hb : 2 ≤ b) (h : s ≤ t) : clog b s ≤ clog b t :=
  clog_le hb (Nat.le_trans h (clog_spec hb).1)

theorem clog_pow {b j : Nat} (hb : 2 ≤ b) : clog b (b ^ j) = j := by
  have h1 : clog b (b ^ j) ≤ j := clog_le hb (Nat.le_refl _)
  have h2 := (clog_spec (s := b ^ j) hb).1
  by_cases h : clog b (b ^ j) < j
  · have := pow_lt_pow' hb h; omega
  · omega

theorem length_flatMap_const {α β : Type} (A : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ A, (f a).length = c) : (A.flatMap f).length = A.length * c := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul, Nat.add_comm]

/-! ## Theorem 2 -/

/-- **Theorem 2 (i).** The padded count covers the real count, and B_b(s) ≥ 1. -/
theorem le_padCount {b : Nat} (hb : 2 ≤ b) (s : Nat) : s ≤ padCount b s := (clog_spec hb).1

theorem padCount_pos {b : Nat} (hb : 2 ≤ b) (s : Nat) : 1 ≤ padCount b s :=
  Nat.pow_pos (by omega)

theorem padCount_mono {b s t : Nat} (hb : 2 ≤ b) (h : s ≤ t) : padCount b s ≤ padCount b t :=
  pow_le_pow' (by omega) (clog_mono hb h)

/-- Every power of b is its own padded count: the support bound below is attained. -/
theorem padCount_pow {b : Nat} (hb : 2 ≤ b) (j : Nat) : padCount b (b ^ j) = b ^ j := by
  unfold padCount; rw [clog_pow hb]

/-- The m = K + 1 possible padded counts of a certificate with at most b^K pages. -/
def padSupport (b K : Nat) : List Nat := (List.range (K + 1)).map (b ^ ·)

theorem padSupport_length (b K : Nat) : (padSupport b K).length = K + 1 := by
  simp [padSupport]

theorem padCount_mem {b K s : Nat} (hb : 2 ≤ b) (hs : s ≤ b ^ K) : padCount b s ∈ padSupport b K := by
  unfold padSupport padCount
  rw [List.mem_map]
  exact ⟨clog b s, List.mem_range.2 (Nat.lt_succ_of_le (clog_le hb hs)), rfl⟩

/-- **Theorem 2 (support cardinality bound).**  For a base b ≥ 2 and certificates of at most b^K
pages, the padded count takes its values in a fixed set of exactly K + 1 values (so at most
m = K + 2 in the counting of the brief), every one of which is attained. -/
theorem theorem2_support {b : Nat} (hb : 2 ≤ b) (K : Nat) :
    ∃ A : List Nat, A.length = K + 1 ∧ (∀ s ≤ b ^ K, padCount b s ∈ A) ∧
      (∀ a ∈ A, ∃ s ≤ b ^ K, padCount b s = a) := by
  refine ⟨padSupport b K, padSupport_length b K, fun s hs => padCount_mem hb hs, ?_⟩
  intro a ha
  unfold padSupport at ha
  rw [List.mem_map] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  exact ⟨b ^ j, pow_le_pow' (by omega) (Nat.le_of_lt_succ (List.mem_range.1 hj)), padCount_pow hb j⟩

/-- **Theorem 2 (ii)/(iii), capped form.**  With a visible cap N ≥ 1 and 0 ≤ s ≤ N:
s ≤ B_N(s) ≤ B_b(s), and B_N takes at most ⌈log_b N⌉ + 1 values. -/
theorem theorem2_capped {b N : Nat} (hb : 2 ≤ b) :
    (∀ s ≤ N, s ≤ padCap b N s ∧ padCap b N s ≤ padCount b s) ∧
    ∃ A : List Nat, A.length = clog b N + 1 ∧ ∀ s ≤ N, padCap b N s ∈ A := by
  refine ⟨fun s hs => ⟨?_, Nat.min_le_right _ _⟩, ?_⟩
  · unfold padCap
    have := le_padCount hb s
    omega
  · refine ⟨(padSupport b (clog b N)).map (min N), by simp [padSupport_length], fun s hs => ?_⟩
    unfold padCap
    exact List.mem_map.2 ⟨padCount b s, padCount_mem hb (Nat.le_trans hs (clog_spec hb).1), rfl⟩

/-- For b = 2: n ≤ B_N(n) ≤ B(n) < 2·max(1, n) (Theorem 2 (i) of the paper). -/
theorem theorem2_i {N n : Nat} (hn : n ≤ N) :
    n ≤ padCap 2 N n ∧ padCap 2 N n ≤ padCount 2 n ∧ padCount 2 n < 2 * max 1 n := by
  refine ⟨((theorem2_capped (N := N) (Nat.le_refl 2)).1 n hn).1,
    ((theorem2_capped (N := N) (Nat.le_refl 2)).1 n hn).2, ?_⟩
  have hspec := (clog_spec (b := 2) (s := n) (Nat.le_refl 2)).2
  unfold padCount
  cases hc : clog 2 n with
  | zero => simp; omega
  | succ j =>
    have := hspec j (by omega)
    rw [Nat.pow_succ]
    omega

/-! ### The padded frame of WIRE_SPEC §11 -/

/-- Length of a padded one-shot response: a fixed-width header of `hdr` bytes and B_b(s)
page slots of B_max bytes (`P × B_max + 64` in WIRE_SPEC §11). -/
def frameLen (b hdr Bmax s : Nat) : Nat := hdr + padCount b s * Bmax

/-- The padded frame: the bytes of the certificate followed by zeros up to the target. -/
def padFrame (target : Nat) (cert : List Nat) : List Nat :=
  cert ++ List.replicate (target - cert.length) 0

theorem padFrame_length {target : Nat} {cert : List Nat} (h : cert.length ≤ target) :
    (padFrame target cert).length = target := by
  simp [padFrame]; omega

/-- A certificate of s pages, each at most B_max bytes, inside an envelope of at most `hdr`
bytes, fits in its frame. -/
theorem cert_fits {b hdr Bmax : Nat} (hb : 2 ≤ b) (pages : List (List Nat)) (env : List Nat)
    (henv : env.length ≤ hdr) (hp : ∀ p ∈ pages, p.length ≤ Bmax) :
    (env ++ pages.flatten).length ≤ frameLen b hdr Bmax pages.length := by
  have hsum : pages.flatten.length ≤ pages.length * Bmax := by
    induction pages with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have h1 := hp p (by simp)
      have h2 := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      rw [Nat.succ_mul]; omega
  have hpad : pages.length * Bmax ≤ padCount b pages.length * Bmax :=
    Nat.mul_le_mul_right _ (le_padCount hb _)
  unfold frameLen
  simp only [List.length_append]
  omega

/-- **Theorem 2, byte form.**  Whatever the pages (each at most B_max bytes) and the envelope (at
most `hdr` bytes, written with fixed-width fields), the padded frame of a certificate of at most
b^K pages has one of K + 1 lengths, and two certificates with the same padded count give frames
of exactly the same length. -/
theorem theorem2_bytes {b K hdr Bmax : Nat} (hb : 2 ≤ b) :
    ∃ A : List Nat, A.length = K + 1 ∧
      ∀ (pages : List (List Nat)) (env : List Nat), pages.length ≤ b ^ K → env.length ≤ hdr →
        (∀ p ∈ pages, p.length ≤ Bmax) →
        (padFrame (frameLen b hdr Bmax pages.length) (env ++ pages.flatten)).length ∈ A := by
  refine ⟨(padSupport b K).map (fun P => hdr + P * Bmax), by simp [padSupport_length], ?_⟩
  intro pages env hs henv hp
  rw [padFrame_length (cert_fits hb pages env henv hp)]
  exact List.mem_map.2 ⟨_, padCount_mem hb hs, rfl⟩

theorem frameLen_eq_of_padCount_eq {b hdr Bmax s t : Nat} (h : padCount b s = padCount b t) :
    frameLen b hdr Bmax s = frameLen b hdr Bmax t := by
  unfold frameLen; rw [h]

/-! ### The lesson of U3 §0.1-M: a header of varying width breaks the bound -/

/-- Decimal digits of n (1 for 0), with fuel. -/
def decDigitsAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 10 then 1 else 1 + decDigitsAux fuel (n / 10)

def decDigits (n : Nat) : Nat := decDigitsAux n n

/-- A frame whose header prints the page count in decimal. -/
def frameLenDec (b hdr Bmax s : Nat) : Nat := hdr + decDigits s + padCount b s * Bmax

/-- **One-line counterexample.**  With b = 2, the certificates of 9 and 10 pages share the padded
count 16, yet a decimal page-count field gives their frames different lengths. -/
theorem decimal_header_leaks :
    padCount 2 9 = padCount 2 10 ∧ frameLenDec 2 64 1024 9 ≠ frameLenDec 2 64 1024 10 := by
  decide +kernel

/-- Counting the classes for b = 2 and at most 2^7 = 128 pages: the fixed-width frame has
K + 1 = 8 lengths; the decimal header gives 10, more than K + 2 = 9. -/
theorem decimal_header_classes :
    (dedup ((List.range 129).map (frameLen 2 64 1024))).length = 8 ∧
    (dedup ((List.range 129).map (frameLenDec 2 64 1024))).length = 10 := by
  decide +kernel

/-! ### Several queries -/

/-- The words of length q over an alphabet. -/
def words {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | q + 1 => A.flatMap fun a => (words A q).map (a :: ·)

theorem words_length {α : Type} (A : List α) : ∀ q, (words A q).length = A.length ^ q
  | 0 => rfl
  | q + 1 => by
      simp only [words]
      rw [length_flatMap_const A _ (A.length ^ q) (fun a _ => by rw [List.length_map, words_length A q]),
        Nat.pow_succ, Nat.mul_comm]

theorem mem_words {α : Type} {A : List α} : ∀ {q : Nat} {l : List α},
    l.length = q → (∀ x ∈ l, x ∈ A) → l ∈ words A q
  | 0, [], _, _ => by simp [words]
  | q + 1, x :: l, hl, hx => by
      simp only [words, List.mem_flatMap, List.mem_map]
      exact ⟨x, hx x (by simp), l, mem_words (by simpa using hl)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy)), rfl⟩

/-- **Theorem 2 (iv), combinatorial core.**  Over q queries, chosen in advance or adaptively, the
transcript of padded counts is one of at most (K + 1)^q words, whatever the hidden state:
hence at most q·log₂(K + 1) bits by the Hartley bound. -/
theorem theorem2_queries {b K q : Nat} (hb : 2 ≤ b) (counts : List Nat) (hq : counts.length = q)
    (hs : ∀ s ∈ counts, s ≤ b ^ K) :
    counts.map (padCount b) ∈ words (padSupport b K) q ∧
      (words (padSupport b K) q).length = (K + 1) ^ q := by
  refine ⟨mem_words (by simpa using hq) ?_, by rw [words_length, padSupport_length]⟩
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨s, hs', rfl⟩ := hx
  exact padCount_mem hb (hs s hs')

/-! ## Corollary 3: paced release -/

/-- Release instant of a server-side paced emitter: the first point t_req + jΔ (j ≥ 1) of the
grid at which the answer, computed in t_comp, is ready. -/
def pacedEmit (Δ tReq tComp : Nat) : Nat := tReq + Δ * max 1 ((tComp + Δ - 1) / Δ)

/-- **Corollary 3 (paced emission).**  If the computation takes at most Δ, the answer leaves at
t_req + Δ. -/
theorem cor3_paced {Δ tReq tComp : Nat} (hΔ : 0 < Δ) (h : tComp ≤ Δ) :
    pacedEmit Δ tReq tComp = tReq + Δ := by
  unfold pacedEmit
  have : (tComp + Δ - 1) / Δ < 2 := (Nat.div_lt_iff_lt_mul hΔ).2 (by omega)
  have : max 1 ((tComp + Δ - 1) / Δ) = 1 := by omega
  rw [this, Nat.mul_one]

/-- **Corollary 3 (invariance).**  For any hidden state space and any computation time that
stays within Δ, the emission instant does not depend on the hidden state (policy, request,
decision, certificate size): it is a constant. -/
theorem cor3_invariant {H : Type} {Δ : Nat} (hΔ : 0 < Δ) (tReq : Nat) (tComp : H → Nat)
    (h : ∀ x, tComp x ≤ Δ) (x y : H) : pacedEmit Δ tReq (tComp x) = pacedEmit Δ tReq (tComp y) := by
  rw [cor3_paced hΔ (h x), cor3_paced hΔ (h y)]

/-- Client-side pacing of the paper: B padded fetches at t₀ + iΔ, release at t₀ + BΔ + δ. -/
def releaseT (t0 Δ δ P : Nat) : Nat := t0 + P * Δ + δ

/-- **Corollary 3 (paced queries).**  The release instant is a function of the padded count, so it
takes at most K + 1 values over certificates of at most b^K pages; with up to J_max skipped grid
points it takes at most (K + 1)(J_max + 1) values. -/
theorem cor3_release {b K t0 Δ δ : Nat} (hb : 2 ≤ b) :
    (∃ A : List Nat, A.length = K + 1 ∧ ∀ s ≤ b ^ K, releaseT t0 Δ δ (padCount b s) ∈ A) ∧
    ∀ Jmax, ∃ A : List Nat, A.length = (K + 1) * (Jmax + 1) ∧
      ∀ s ≤ b ^ K, ∀ J ≤ Jmax, releaseT t0 Δ δ (padCount b s + J) ∈ A := by
  refine ⟨⟨(padSupport b K).map (releaseT t0 Δ δ), by simp [padSupport_length], fun s hs =>
    List.mem_map.2 ⟨_, padCount_mem hb hs, rfl⟩⟩, fun Jmax => ?_⟩
  refine ⟨(padSupport b K).flatMap (fun P => (List.range (Jmax + 1)).map (fun J => releaseT t0 Δ δ (P + J))),
    ?_, fun s hs J hJ => ?_⟩
  · rw [length_flatMap_const _ _ (Jmax + 1) (fun _ _ => by simp), padSupport_length]
  · exact List.mem_flatMap.2 ⟨_, padCount_mem hb hs, List.mem_map.2 ⟨J, List.mem_range.2 (by omega), rfl⟩⟩

/-! ## Corollary 4: the overhead of power-of-b padding -/

/-- **Corollary 4 (multiplicative overhead).**  For b ≥ 2 and s ≥ 1:
s ≤ B_b(s) ≤ b(s − 1) + 1 < b·s. -/
theorem cor4_overhead {b s : Nat} (hb : 2 ≤ b) (hs : 1 ≤ s) :
    s ≤ padCount b s ∧ padCount b s ≤ b * (s - 1) + 1 ∧ b * (s - 1) + 1 < b * s := by
  refine ⟨le_padCount hb s, ?_, ?_⟩
  · have hspec := (clog_spec (b := b) (s := s) hb).2
    unfold padCount
    cases hc : clog b s with
    | zero => simp
    | succ j =>
      have := hspec j (by omega)
      rw [Nat.pow_succ]
      have : b ^ j * b ≤ (s - 1) * b := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm (s - 1) b] at this
      omega
  · have : b * (s - 1) + b = b * s := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

/-- The sharper form for s ≥ 2: B_b(s) ≤ b(s − 1). -/
theorem cor4_sharp {b s : Nat} (hb : 2 ≤ b) (hs : 2 ≤ s) : padCount b s ≤ b * (s - 1) := by
  have hspec := (clog_spec (b := b) (s := s) hb)
  unfold padCount
  cases hc : clog b s with
  | zero => rw [hc] at hspec; simp at hspec; omega
  | succ j =>
    have := hspec.2 j (by omega)
    rw [Nat.pow_succ]
    have : b ^ j * b ≤ (s - 1) * b := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (s - 1) b] at this
    exact this

/-- b = 2: s ≤ B(s) ≤ 2s − 1 < 2s. -/
theorem cor4_two {s : Nat} (hs : 1 ≤ s) : s ≤ padCount 2 s ∧ padCount 2 s ≤ 2 * s - 1 ∧ 2 * s - 1 < 2 * s := by
  obtain ⟨h1, h2, _⟩ := cor4_overhead (b := 2) (s := s) (Nat.le_refl 2) hs
  refine ⟨h1, ?_, by omega⟩
  omega

end CertHier
