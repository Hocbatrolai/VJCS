/-
  CertHier.Refine — the header compiler in Lean, Proposition 5.2 (repair (ii) refines
  repair (i)) and the two security counterexamples of the naive header rule:
  Corollary 5.1 (the trap on a single DUP / PUD vertex) and the two-level
  AWS IAM identity + permissions-boundary tree of U2, on which the naive rule certifies a
  false Permit.
-/
import CertHier.Header

namespace CertHier

/-! ## The header compiler -/

/-- The header Section 1.4 prescribes for the page `ch` under the parent fold `p`. -/
def mkHdr (m : Mode) (p : Option Alg) (ch : Page) : Hdr :=
  { mask := Page.contrib staticCfg p ch
    own := canonOwn m ch
    lift := canonLiftCons m p ch
    lmask := canonLMask m p ch
    obP := ch.hasOb .P
    obD := ch.hasOb .D }

mutual
/-- Recompute every header below a page, bottom-up, in mode m. -/
def Page.canonize (m : Mode) : Page → Page
  | .rule pid e tg cond obs => .rule pid e tg cond obs
  | .policy pid a ord rc tg obs slots => .policy pid a ord rc tg obs (Slots.canonize m a slots)
  | .split pid a slots => .split pid a (Slots.canonize m a slots)
def Slots.canonize (m : Mode) (a : Alg) : Slots → Slots
  | .nil => .nil
  | .cons _ ch rest =>
      .cons (mkHdr m (some a) (Page.canonize m ch)) (Page.canonize m ch) (Slots.canonize m a rest)
end

/-- The index the compiler builds for a page tree (with its split layout) in mode m. -/
def Index.build (m : Mode) (root : Page) : Index :=
  { rootHdr := mkHdr m none (root.canonize m), root := root.canonize m }

mutual
/-- A well-formed skeleton: a split page carries the algorithm of the vertex it belongs to. -/
def Page.Skel : Page → Prop
  | .rule .. => True
  | .policy _ a _ _ _ _ slots => Slots.Skel a slots
  | .split _ a slots => Slots.Skel a slots
def Slots.Skel (a : Alg) : Slots → Prop
  | .nil => True
  | .cons _ ch rest => Page.splitOk a ch ∧ Page.Skel ch ∧ Slots.Skel a rest
end

theorem Page.canonize_splitOk (m : Mode) (a : Alg) (pg : Page) (h : pg.splitOk a) :
    (pg.canonize m).splitOk a := by
  cases pg <;> first | exact trivial | exact h

theorem Page.canonize_isSplit (m : Mode) (pg : Page) : (pg.canonize m).isSplit = pg.isSplit := by
  cases pg <;> rfl

theorem Page.canonize_polAlg (m : Mode) (pg : Page) : (pg.canonize m).polAlg = pg.polAlg := by
  cases pg <;> rfl

theorem Page.canonize_pid (m : Mode) (pg : Page) : (pg.canonize m).pid = pg.pid := by
  cases pg <;> rfl

theorem mkHdr_canon (m : Mode) (p : Option Alg) (ch : Page) : HdrCanon m p (mkHdr m p ch) ch :=
  ⟨SetEq.refl _, rfl, rfl, rfl⟩

mutual
/-- The compiler's output is canonical. -/
theorem Page.canonize_canon (m : Mode) : (pg : Page) → pg.Skel → (pg.canonize m).Canon m
  | .rule .., _ => trivial
  | .policy _ a _ _ _ _ slots, hs => Slots.canonize_canon m a slots hs
  | .split _ a slots, hs => Slots.canonize_canon m a slots hs
theorem Slots.canonize_canon (m : Mode) (a : Alg) :
    (ss : Slots) → ss.Skel a → (ss.canonize m a).Canon m a
  | .nil, _ => trivial
  | .cons _ ch rest, hs => by
      have hs' : Page.splitOk a ch ∧ Page.Skel ch ∧ Slots.Skel a rest := hs
      exact ⟨mkHdr_canon m (some a) _, Page.canonize_splitOk m a ch hs'.1,
        Page.canonize_canon m ch hs'.2.1, Slots.canonize_canon m a rest hs'.2.2⟩
end

theorem Index.build_canon (m : Mode) (root : Page) (hs : root.Skel) (hr : root.isSplit = false) :
    (Index.build m root).Canon m :=
  ⟨mkHdr_canon m none _, Page.canonize_canon m root hs, by
    simp only [Index.build]; rw [Page.canonize_isSplit]; exact hr⟩

/-- **Theorem 1 for the compiled index.**  For every page tree, every split layout and
header mode (i) or (ii): the standard value lies in E(C) ⊆ V(C), and an accepted
certificate carries the decision of the standard. -/
theorem theorem1_compiled {m : Mode} (hm : m ≠ .naive) (root : Page) (hs : root.Skel)
    (hr : root.isSplit = false) (c : Cfg) (hn : c.naive = false) (r : Req) (hag : Agrees c.K r) :
    let ix := Index.build m root
    ix.E c (.v (ix.value r)) ∧ (∀ x, ix.E c x → x ∈ ix.V c) ∧
    (∀ d, ix.accepts c d → ix.value r = d) :=
  theorem1_canonical hm _ (Index.build_canon m root hs hr) c hn r hag

/-! ## Proposition 5.2: repair (ii) refines repair (i) -/

/-- The header h₂ is at least as informative as h₁: same own constraints, a smaller mask,
and either the same lifted constraints with a smaller lifted mask, or h₁ has no lifted
constraint and the lifted mask of h₂ lies in the mask of h₁. -/
structure HdrRefines (h2 h1 : Hdr) : Prop where
  mask : h2.mask ⊆ h1.mask
  own : h2.own = h1.own
  lift : (h2.lift = h1.lift ∧ h2.lmask ⊆ h1.lmask) ∨ (h1.lift = [] ∧ h2.lmask ⊆ h1.mask)

mutual
/-- Two indexes over the same pages whose headers are related by `HdrRefines`. -/
def Page.Refines : Page → Page → Prop
  | .rule pid e tg cond obs, .rule pid' e' tg' cond' obs' =>
      pid = pid' ∧ e = e' ∧ tg = tg' ∧ cond = cond' ∧ obs = obs'
  | .policy pid a _ _ tg obs ss, .policy pid' a' _ _ tg' obs' ss' =>
      pid = pid' ∧ a = a' ∧ tg = tg' ∧ obs = obs' ∧ Slots.Refines ss ss'
  | .split pid a ss, .split pid' a' ss' => pid = pid' ∧ a = a' ∧ Slots.Refines ss ss'
  | _, _ => False
def Slots.Refines : Slots → Slots → Prop
  | .nil, .nil => True
  | .cons h ch r, .cons h' ch' r' => HdrRefines h h' ∧ Page.Refines ch ch' ∧ Slots.Refines r r'
  | _, _ => False
end

theorem Page.Refines.pid_eq : ∀ {t2 t1 : Page}, Page.Refines t2 t1 → t2.pid = t1.pid
  | .rule .., .rule .., h => h.1
  | .policy .., .policy .., h => h.1
  | .split .., .split .., h => h.1
  | .rule .., .policy .., h => by simp [Page.Refines] at h
  | .rule .., .split .., h => by simp [Page.Refines] at h
  | .policy .., .rule .., h => by simp [Page.Refines] at h
  | .policy .., .split .., h => by simp [Page.Refines] at h
  | .split .., .rule .., h => by simp [Page.Refines] at h
  | .split .., .policy .., h => by simp [Page.Refines] at h

/-- One slot: a more informative header over a page that contributes less gives a smaller
header set. -/
theorem slotSet_refines (c : Cfg) (hn : c.naive = false) (p : Option Alg) {h2 h1 : Hdr}
    {ch2 ch1 : Page} (hh : HdrRefines h2 h1) (hpid : ch2.pid = ch1.pid)
    (ih : Page.contrib c p ch2 ⊆ Page.contrib c p ch1) :
    slotSet c p h2 ch2 ⊆ slotSet c p h1 ch1 := by
  unfold slotSet
  rw [hpid]
  rcases headerSet_cases c hn p h2 (c.o ch1.pid) (fun _ => Page.contrib c p ch2) with
    ⟨ho2, e2⟩ | ⟨ho2, hop2, hne2, hl2, e2⟩ | ⟨ho2, hop2, hnl2, e2⟩ | ⟨ho2, hop2, e2⟩ <;>
  rcases headerSet_cases c hn p h1 (c.o ch1.pid) (fun _ => Page.contrib c p ch1) with
    ⟨ho1, e1⟩ | ⟨ho1, hop1, hne1, hl1, e1⟩ | ⟨ho1, hop1, hnl1, e1⟩ | ⟨ho1, hop1, e1⟩ <;>
  rw [e2, e1] <;> rw [hh.own] at ho2
  · exact fun _ hx => hx
  · rw [ho1] at ho2; cases ho2
  · rw [ho1] at ho2; cases ho2
  · rw [ho1] at ho2; cases ho2
  · rw [ho1] at ho2; cases ho2
  · rcases hh.lift with ⟨_, hl⟩ | ⟨he, _⟩
    · exact hl
    · exact absurd he hne1
  · rcases hh.lift with ⟨he, _⟩ | ⟨_, hl⟩
    · exact absurd ⟨he ▸ hne2, he ▸ hl2⟩ hnl1
    · exact hl
  · rw [hop1] at hop2; cases hop2
  · rw [ho1] at ho2; cases ho2
  · rcases hh.lift with ⟨he, _⟩ | ⟨he, _⟩
    · exact absurd ⟨he ▸ hne1, he ▸ hl1⟩ hnl2
    · exact absurd he hne1
  · exact hh.mask
  · rw [hop1] at hop2; cases hop2
  · rw [ho1] at ho2; cases ho2
  · rw [hop1] at hop2; cases hop2
  · rw [hop1] at hop2; cases hop2
  · exact ih

mutual
/-- A refined index has smaller abstract sets at every page, on every cut. -/
theorem Page.refines_contrib (c : Cfg) (hn : c.naive = false) (p : Option Alg) :
    (t2 t1 : Page) → Page.Refines t2 t1 → Page.contrib c p t2 ⊆ Page.contrib c p t1
  | .rule .., .rule .., h => by
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact fun _ hx => hx
  | .policy _ a _ _ tg obs ss, .policy _ _ _ _ _ _ ss', h => by
      obtain ⟨rfl, rfl, rfl, rfl, hs⟩ := h
      simp only [Page.contrib]
      have := Slots.refines_sets c hn a ss ss' hs
      exact contribOf_mono p (pairsOf_mono _ (fun _ hx => hx)
        (f5Set_mono (Known.le_refl _) obs (img_mono (foldSets_mono a this))))
  | .split _ a ss, .split _ _ ss', h => by
      obtain ⟨rfl, rfl, hs⟩ := h
      simp only [Page.contrib]
      exact foldSets_mono a (Slots.refines_sets c hn a ss ss' hs)
  | .rule .., .policy .., h => by simp [Page.Refines] at h
  | .rule .., .split .., h => by simp [Page.Refines] at h
  | .policy .., .rule .., h => by simp [Page.Refines] at h
  | .policy .., .split .., h => by simp [Page.Refines] at h
  | .split .., .rule .., h => by simp [Page.Refines] at h
  | .split .., .policy .., h => by simp [Page.Refines] at h
theorem Slots.refines_sets (c : Cfg) (hn : c.naive = false) (a : Alg) :
    (s2 s1 : Slots) → Slots.Refines s2 s1 → SubL (Slots.sets c a s2) (Slots.sets c a s1)
  | .nil, .nil, _ => SubL.nil
  | .cons h ch r, .cons h' ch' r', hr => by
      have hr' : HdrRefines h h' ∧ Page.Refines ch ch' ∧ Slots.Refines r r' := hr
      rw [Slots.sets_cons, Slots.sets_cons]
      exact SubL.cons (slotSet_refines c hn (some a) hr'.1 hr'.2.1.pid_eq
        (Page.refines_contrib c hn (some a) ch ch' hr'.2.1)) (Slots.refines_sets c hn a r r' hr'.2.2)
  | .nil, .cons .., h => by simp [Slots.Refines] at h
  | .cons .., .nil, h => by simp [Slots.Refines] at h
end

/-! ### The two repairs build related indexes -/

theorem rawLift_eq_of {m m' : Mode} {ch ch' : Page} (h1 : canonOwn m ch = canonOwn m' ch')
    (h2 : conLift m ch = conLift m' ch') : rawLift m ch = rawLift m' ch' := by
  unfold rawLift; rw [h1, h2]

theorem canonLiftCons_ii (p : Option Alg) (ch : Page) (hp : ch.polAlg.isSome = true) :
    canonLiftCons .ii p ch = rawLift .ii ch := by
  unfold canonLiftCons liftKept
  cases hpa : ch.polAlg with
  | none => rw [hpa] at hp; cases hp
  | some a' =>
    by_cases he : (rawLift .ii ch).isEmpty = true
    · simp [List.isEmpty_iff.1 he]
    · simp [he]

mutual
/-- Modes (i) and (ii) compute the same own constraints and the same Con_lift. -/
theorem Page.canon_eq : (pg : Page) →
    canonOwn .ii (pg.canonize .ii) = canonOwn .i (pg.canonize .i) ∧
    conLift .ii (pg.canonize .ii) = conLift .i (pg.canonize .i)
  | .rule .. => ⟨rfl, rfl⟩
  | .policy _ a _ _ _ _ slots => by
      simp only [Page.canonize, canonOwn, conLift]
      exact ⟨trivial, by rw [Slots.ccs_eq a slots]⟩
  | .split _ a slots => by
      simp only [Page.canonize, canonOwn, conLift]
      exact ⟨by rw [Slots.ccs_eq a slots], trivial⟩
theorem Slots.ccs_eq (a : Alg) : (ss : Slots) →
    Slots.ccs .ii a (ss.canonize .ii a) = Slots.ccs .i a (ss.canonize .i a)
  | .nil => rfl
  | .cons _ ch rest => by
      simp only [Slots.canonize, Slots.ccs]
      rw [Slots.ccs_eq a rest]
      congr 1
      obtain ⟨e1, e2⟩ := Page.canon_eq ch
      unfold ccSlot
      rw [Page.canonize_polAlg, Page.canonize_polAlg]
      cases hpa : ch.polAlg with
      | none => simp only [mkHdr]; exact e1
      | some a' =>
        simp only [mkHdr]
        by_cases hcond : (a != .OOA && ((Mode.ii == Mode.naive) || naStrict a')) = true
        · have hcond' : (a != .OOA && ((Mode.i == Mode.naive) || naStrict a')) = true := by
            simpa using hcond
          simp only [hcond, hcond', ite_true]
          rw [e1]
          congr 1
          rw [canonLiftCons_ii _ _ (by rw [Page.canonize_polAlg, hpa]; rfl)]
          have hr := rawLift_eq_of e1 e2
          rw [hr]
          unfold canonLiftCons liftKept
          rw [Page.canonize_polAlg, hpa]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at hcond
          have hs : naStrict a' = true := hcond.2.resolve_left (by decide)
          have ha : (some a != some Alg.OOA) = true := by simpa using hcond.1
          by_cases he : (rawLift .i (ch.canonize .i)).isEmpty = true
          · simp [List.isEmpty_iff.1 he]
          · simp [he, hs, ha]
        · have hcond' : ¬ (a != .OOA && ((Mode.i == Mode.naive) || naStrict a')) = true := by
            simpa using hcond
          simp only [hcond, hcond', Bool.false_eq_true, ite_false]
          exact e1
end

/-- The headers of the two repairs over related pages are related. -/
theorem mkHdr_refines (p : Option Alg) (ch : Page) (hs : ch.Skel)
    (hsp : ∀ pid a sl, ch = .split pid a sl → p = some a)
    (hr : Page.Refines (ch.canonize .ii) (ch.canonize .i)) :
    HdrRefines (mkHdr .ii p (ch.canonize .ii)) (mkHdr .i p (ch.canonize .i)) := by
  obtain ⟨e1, e2⟩ := Page.canon_eq ch
  have hmask : Page.contrib staticCfg p (ch.canonize .ii) ⊆ Page.contrib staticCfg p (ch.canonize .i) :=
    Page.refines_contrib staticCfg rfl p _ _ hr
  refine ⟨hmask, e1, ?_⟩
  simp only [mkHdr]
  by_cases hk : liftKept .i p (ch.canonize .i) = true
  · -- mode (i) keeps the constraint: both lists are rawLift, the lifted masks are {1_p}
    left
    have hk' := hk
    unfold liftKept at hk'
    rw [Page.canonize_polAlg] at hk'
    cases hpa : ch.polAlg with
    | none => rw [hpa] at hk'; simp at hk'
    | some a' =>
      rw [hpa] at hk'
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hk'
      obtain ⟨hne, hp, hstr⟩ := hk'
      have hraw := rawLift_eq_of e1 e2
      constructor
      · rw [canonLiftCons_ii _ _ (by rw [Page.canonize_polAlg, hpa]; rfl), hraw]
        unfold canonLiftCons; simp [hk]
      · unfold canonLMask
        have hk2 : liftKept .ii p (ch.canonize .ii) = true := by
          unfold liftKept
          rw [Page.canonize_polAlg, hpa, hraw]
          simp [hne]
        simp only [hk, hk2, ite_true]
        cases ch with
        | rule => simp [Page.polAlg] at hpa
        | split => simp [Page.polAlg] at hpa
        | policy pid a ord rc tg obs slots =>
          simp only [Page.polAlg, Option.some.injEq] at hpa
          subst hpa
          exact (liftedMask_strict p hp pid a ord rc tg obs _ hstr).subset
  · -- mode (i) drops the constraint: the lifted mask of (ii) lies in the mask (Lemma 3(c))
    right
    have hk' : liftKept .i p (ch.canonize .i) = false := by simpa using hk
    constructor
    · unfold canonLiftCons; simp [hk']
    · have hcan := Page.canonize_canon .ii ch hs
      have hval := Page.canon_valid (m := .ii) (by decide) _ hcan
      have hsp' : ∀ pid a sl, ch.canonize .ii = .split pid a sl → p = some a := by
        intro pid a sl he
        cases ch with
        | rule => simp [Page.canonize] at he
        | policy => simp [Page.canonize] at he
        | split pid' a' sl' =>
          simp only [Page.canonize, Page.split.injEq] at he
          obtain ⟨_, rfl, _⟩ := he
          exact hsp pid' a' sl' rfl
      have hsv := slotValid_of_canon (m := .ii) (by decide) p _ _ (mkHdr_canon .ii p _) hsp' hcan hval
      intro x hx
      by_cases hne : canonLiftCons .ii p (ch.canonize .ii) = []
      · have : canonLMask .ii p (ch.canonize .ii) = [] := by
          unfold canonLMask
          unfold canonLiftCons at hne
          by_cases hk2 : liftKept .ii p (ch.canonize .ii) = true
          · simp only [hk2, ite_true] at hne
            unfold liftKept at hk2
            simp [hne] at hk2
          · simp [hk2]
        rw [this] at hx; cases hx
      · exact hmask (hsv.lsub hne hx)

mutual
/-- The index of repair (ii) refines the index of repair (i), slot by slot. -/
theorem Page.canonize_refines : (pg : Page) → pg.Skel →
    Page.Refines (pg.canonize .ii) (pg.canonize .i)
  | .rule .., _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | .policy _ a _ _ _ _ slots, hs => ⟨rfl, rfl, rfl, rfl, Slots.canonize_refines a slots hs⟩
  | .split _ a slots, hs => ⟨rfl, rfl, Slots.canonize_refines a slots hs⟩
theorem Slots.canonize_refines (a : Alg) : (ss : Slots) → ss.Skel a →
    Slots.Refines (ss.canonize .ii a) (ss.canonize .i a)
  | .nil, _ => trivial
  | .cons _ ch rest, hs => by
      have hs' : Page.splitOk a ch ∧ Page.Skel ch ∧ Slots.Skel a rest := hs
      have hr := Page.canonize_refines ch hs'.2.1
      have hsp : ∀ pid a' sl, ch = .split pid a' sl → some a = some a' := by
        intro pid a' sl he
        have := hs'.1
        rw [he] at this
        simp only [Page.splitOk] at this
        rw [this]
      exact ⟨mkHdr_refines (some a) ch hs'.2.1 hsp hr, hr, Slots.canonize_refines a rest hs'.2.2⟩
end

/-- **Proposition 5.2 (repair (ii) refines repair (i)).**  For every page tree, every split
layout and every cut C:  V⁽ⁱⁱ⁾(C) ⊆ V⁽ⁱ⁾(C). -/
theorem proposition5_2 (root : Page) (hs : root.Skel) (hr : root.isSplit = false) (c : Cfg)
    (hn : c.naive = false) : (Index.build .ii root).V c ⊆ (Index.build .i root).V c := by
  have href := Page.canonize_refines root hs
  have hsp : ∀ pid a sl, root = .split pid a sl → (none : Option Alg) = some a := by
    intro pid a sl he; rw [he] at hr; simp [Page.isSplit] at hr
  exact slotSet_refines c hn none (mkHdr_refines none root hs hsp href) href.pid_eq
    (Page.refines_contrib c hn none _ _ href)

/-- **Proposition 5.2, consequence.**  Every (i)-certificate is a (ii)-certificate. -/
theorem proposition5_2_certificates (root : Page) (hs : root.Skel) (hr : root.isSplit = false)
    (c : Cfg) (hn : c.naive = false) (d : V6) (h : (Index.build .i root).accepts c d) :
    (Index.build .ii root).accepts c d := by
  have hsub := proposition5_2 root hs hr c hn
  have hv := Index.canon_valid (m := .ii) (by decide) _ (Index.build_canon .ii root hs hr)
  obtain hmem := Index.value_mem_V _ hv c hn c.K.completion c.K.agrees_completion
  unfold Index.accepts at *
  rw [setEq_singleton] at h ⊢
  have := h.2 _ (hsub hmem)
  exact ⟨this ▸ hmem, fun x hx => h.2 x (hsub hx)⟩

/-! ## Corollary 5.1: the trap of the naive header rule

Every statement below is a closed computation checked by the kernel (`decide`): the index
is built by `Index.build`, the cut is evaluated by the checker function `Index.V`, and the
standard value by `Index.value`. -/

namespace Trap

/-- The target `key = v` (an equality match on one key). -/
def keyIs (k : Key) (v : Int) : Fm :=
  .atom { kind := .match, fn := .eq, consts := [.int v], k0 := k, k1 := k,
          mbp0 := false, mbp1 := false, cf := false }

/-- A single vertex with family `a`, target `true`, over two rules of effect `e` with
targets `role = 1` and `role = 2` (the counterexample of Corollary 5.1; `a`, `b`, `c` of
the paper are the integers 1, 2, 3 and `role` is key 0). -/
def vertex (a : Alg) (e : Eff) : Page :=
  .policy 0 a false true .tt []
    (.cons default (.rule 1 e (keyIs 0 1) none [])
    (.cons default (.rule 2 e (keyIs 0 2) none []) .nil))

/-- The request holds role = {3}. -/
def req : Req := fun k => if k = 0 then [.int 3] else []

/-- The cut with zero pages: only the request attribute `role` is known. -/
def cut (naive : Bool) : Cfg := { K := full req, o := fun _ => false, naive := naive }

theorem vertex_skel (a : Alg) (e : Eff) : (vertex a e).Skel := ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- The standard denies: both rules are NA and φ_DUP(NA) = D. -/
theorem dup_standard : (Index.build .naive (vertex .DUP .P)).value req = .D := by decide

/-- Con_lift of the root is {(role, {1, 2})}, and the naive lifted mask is {NA}. -/
theorem dup_naive_header :
    (Index.build .naive (vertex .DUP .P)).rootHdr.lift = [{ key := 0, vals := [.int 1, .int 2] }] ∧
    (Index.build .naive (vertex .DUP .P)).rootHdr.lmask = [.v .NA] := by decide

/-- Naive headers: V(C) = {NA} on the zero-page cut, for a request the standard denies. -/
theorem dup_naive : (Index.build .naive (vertex .DUP .P)).V (cut true) = [.v .NA] := by decide

/-- Repair (i) drops the lifted constraint: the zero-page cut is undecided, {P, D}. -/
theorem dup_i : (Index.build .i (vertex .DUP .P)).V (cut false) = [.v .P, .v .D] := by decide

/-- Repair (ii) keeps it with the lifted mask {D}: the zero-page cut certifies Deny. -/
theorem dup_ii : (Index.build .ii (vertex .DUP .P)).V (cut false) = [.v .D] := by decide

/-- The mirror image under permit-unless-deny: the standard permits, naive says NA. -/
theorem pud_standard : (Index.build .naive (vertex .PUD .D)).value req = .P := by decide
theorem pud_naive : (Index.build .naive (vertex .PUD .D)).V (cut true) = [.v .NA] := by decide
theorem pud_i : (Index.build .i (vertex .PUD .D)).V (cut false) = [.v .D, .v .P] := by decide
theorem pud_ii : (Index.build .ii (vertex .PUD .D)).V (cut false) = [.v .P] := by decide

/-- The two-level form stored in `u1_golden_vectors.json` (`lemma5.trap`): a DUP set over
two first-applicable policies, each with one Permit rule. -/
def golden : Page :=
  .policy 0 .DUP false false .tt []
    (.cons default (.policy 1 .FA true true .tt [] (.cons default (.rule 2 .P (keyIs 0 1) none []) .nil))
    (.cons default (.policy 3 .FA true true .tt [] (.cons default (.rule 4 .P (keyIs 0 2) none []) .nil))
     .nil))

theorem golden_standard : (Index.build .naive golden).value req = .D := by decide
theorem golden_naive : (Index.build .naive golden).V (cut true) = [.v .NA] := by decide
theorem golden_i : (Index.build .i golden).V (cut false) = [.v .P, .v .D] := by decide
theorem golden_ii : (Index.build .ii golden).V (cut false) = [.v .D] := by decide

end Trap

/-- **Corollary 5.1 (the trap).**  The naive header rule is unsound on a single DUP vertex
and on a single PUD vertex: there are a page tree, a request and a cut for it on which the
naive checker accepts NotApplicable while the standard value is Deny (respectively
Permit).  On the same cut repair (ii) certifies the standard decision. -/
theorem corollary5_1 :
    (∃ (root : Page) (r : Req) (c : Cfg), root.Skel ∧ root.isSplit = false ∧ Agrees c.K r ∧
      (Index.build .naive root).accepts { c with naive := true } .NA ∧
      (Index.build .naive root).value r = .D ∧
      (Index.build .ii root).accepts { c with naive := false } .D) ∧
    (∃ (root : Page) (r : Req) (c : Cfg), root.Skel ∧ root.isSplit = false ∧ Agrees c.K r ∧
      (Index.build .naive root).accepts { c with naive := true } .NA ∧
      (Index.build .naive root).value r = .P ∧
      (Index.build .ii root).accepts { c with naive := false } .P) := by
  constructor
  · refine ⟨Trap.vertex .DUP .P, Trap.req, Trap.cut false, Trap.vertex_skel _ _, rfl,
      agrees_full _, ?_, Trap.dup_standard, ?_⟩
    · show SetEq ((Index.build .naive (Trap.vertex .DUP .P)).V (Trap.cut true)) _
      rw [Trap.dup_naive]; exact SetEq.refl _
    · show SetEq ((Index.build .ii (Trap.vertex .DUP .P)).V (Trap.cut false)) _
      rw [Trap.dup_ii]; exact SetEq.refl _
  · refine ⟨Trap.vertex .PUD .D, Trap.req, Trap.cut false, Trap.vertex_skel _ _, rfl,
      agrees_full _, ?_, Trap.pud_standard, ?_⟩
    · show SetEq ((Index.build .naive (Trap.vertex .PUD .D)).V (Trap.cut true)) _
      rw [Trap.pud_naive]; exact SetEq.refl _
    · show SetEq ((Index.build .ii (Trap.vertex .PUD .D)).V (Trap.cut false)) _
      rw [Trap.pud_ii]; exact SetEq.refl _

/-! ## The permissions-boundary counterexample of U2 (a false Permit)

AWS IAM with a permissions boundary is `DO[ DUP[DO[identity]], DUP[DO[boundary]] ]`: every
layer must allow.  Here the identity layer allows action 1 and the boundary layer allows
action 2 only; the request asks for action 1, so the boundary layer denies by default and
the standard decision is Deny. -/

namespace Boundary

/-- One layer `DUP[ DO[ Permit if action = act ] ]`. -/
def layer (base : Nat) (act : Int) : Page :=
  .policy base .DUP false false .tt []
    (.cons default (.policy (base + 1) .DO false true .tt []
      (.cons default (.rule (base + 2) .P (Trap.keyIs 0 act) none []) .nil)) .nil)

/-- `DO[ identity layer, boundary layer ]` (action is key 0). -/
def tree : Page :=
  .policy 0 .DO false false .tt [] (.cons default (layer 10 1) (.cons default (layer 20 2) .nil))

/-- The request asks for action 1. -/
def req : Req := fun k => if k = 0 then [.int 1] else []

/-- The cut a prover offers: the root page and the three pages of the identity layer are
opened, the boundary layer stays sealed; the action is a request attribute. -/
def cut (naive : Bool) : Cfg :=
  { K := full req, o := fun i => i == 0 || i == 10 || i == 11 || i == 12, naive := naive }

theorem tree_skel : tree.Skel :=
  ⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩

/-- The standard decision is Deny: the boundary does not allow the action. -/
theorem standard : (Index.build .naive tree).value req = .D := by decide

/-- Naive headers seal the boundary layer to NA by (H2); deny-overrides then ignores it and
the Permit of the identity layer becomes the certified value. -/
theorem naive_false_permit : (Index.build .naive tree).V (cut true) = [.v .P] := by decide

/-- Repair (i): the boundary slot has no lifted constraint, the cut is undecided. -/
theorem repair_i : (Index.build .i tree).V (cut false) = [.v .P, .v .D] := by decide

/-- Repair (ii): the sealed boundary slot contributes its lifted mask {D}; the same cut
certifies Deny. -/
theorem repair_ii : (Index.build .ii tree).V (cut false) = [.v .D] := by decide

end Boundary

/-- **The boundary counterexample.**  On the two-level tree
`DO[DUP[DO[identity]], DUP[DO[boundary]]]` there is a cut on which the naive checker
accepts **Permit** for a request the standard denies; on the same cut repair (ii) returns
exactly {Deny}. -/
theorem boundary_false_permit :
    ∃ (root : Page) (r : Req) (c : Cfg), root.Skel ∧ root.isSplit = false ∧ Agrees c.K r ∧
      (Index.build .naive root).accepts { c with naive := true } .P ∧
      (Index.build .naive root).value r = .D ∧
      (Index.build .ii root).accepts { c with naive := false } .D := by
  refine ⟨Boundary.tree, Boundary.req, Boundary.cut false, Boundary.tree_skel, rfl,
    agrees_full _, ?_, Boundary.standard, ?_⟩
  · show SetEq ((Index.build .naive Boundary.tree).V (Boundary.cut true)) _
    rw [Boundary.naive_false_permit]; exact SetEq.refl _
  · show SetEq ((Index.build .ii Boundary.tree).V (Boundary.cut false)) _
    rw [Boundary.repair_ii]; exact SetEq.refl _

end CertHier
