/-
  CertHier.Index — the page index: pages, slots, headers, cuts, the abstract value V(C)
  of rules (H1)–(H4) and the standard semantics on a request (U1, Sections 1.2, 1.4, 1.5).

  A page is a rule, a policy (or policy set) or a split page.  Every slot of a policy or
  split page carries a header and points to a child page.  A cut is a set of opened pages
  (pages are named by `pid`, which stands for the hash of the page) together with the
  knowledge of some keys.  The functions `Page.contrib` and `Index.V` are the ones the
  executable checker `u5_golden_check` runs.
-/
import CertHier.Model

namespace CertHier

/-- The header of a slot: static mask, own and lifted constraints, lifted mask and the two
hasOb bits (the hash of the child page is its `pid`). -/
structure Hdr where
  mask : List St
  own : List Con
  lift : List Con
  lmask : List St
  obP : Bool
  obD : Bool
  deriving Repr, Inhabited

mutual
/-- A page of the index. -/
inductive Page
  | rule (pid : Nat) (eff : Eff) (target : Fm) (cond : Option Fm) (obs : List ObExpr)
  | policy (pid : Nat) (alg : Alg) (ordered rc : Bool) (target : Fm) (obs : List ObExpr)
      (slots : Slots)
  | split (pid : Nat) (alg : Alg) (slots : Slots)
/-- The slots of a page, in document order. -/
inductive Slots
  | nil
  | cons (hdr : Hdr) (child : Page) (rest : Slots)
end

instance : Inhabited Page := ⟨.rule 0 .P .tt none []⟩
instance : Inhabited Slots := ⟨.nil⟩

def Page.pid : Page → Nat
  | .rule pid .. => pid
  | .policy pid .. => pid
  | .split pid .. => pid

def Page.isSplit : Page → Bool
  | .split .. => true
  | _ => false

/-- A split page continues the fold of the vertex it belongs to. -/
def Page.splitOk (a : Alg) : Page → Prop
  | .split _ a' _ => a' = a
  | _ => True

/-- Does a list of expressions hold one of effect d? -/
def obsHas (d : Eff) (obs : List ObExpr) : Bool := obs.any (·.eff == d)

mutual
/-- The hasOb bit ob_d of the subtree of a page: some vertex of it, the page included,
carries an obligation or advice expression of effect d. -/
def Page.hasOb (d : Eff) : Page → Bool
  | .rule _ _ _ _ obs => obsHas d obs
  | .policy _ _ _ _ _ obs slots => obsHas d obs || Slots.hasOb d slots
  | .split _ _ slots => Slots.hasOb d slots
def Slots.hasOb (d : Eff) : Slots → Bool
  | .nil => false
  | .cons _ ch rest => Page.hasOb d ch || Slots.hasOb d rest
end

/-- The hasOb bit of a header for effect d. -/
def Hdr.ob (h : Hdr) : Eff → Bool
  | .P => h.obP
  | .D => h.obD

/-- The contribution γ_p under a parent fold; for the root slot (`none`) contributions are
values. -/
def gammaP : Option Alg → T3 → V6 → St
  | none, _, v => .v v
  | some a, t, v => gamma a t v

/-- The unit of the parent fold; NA for the root slot. -/
def unitP : Option Alg → St
  | none => .v .NA
  | some a => unit a

/-- Value of a rule (`some e`) or policy (`none`) from its target value t and the value v
it takes when the target holds: Tables 4 and 6–7. -/
def valGiven (r : Option Eff) (t : T3) (v : V6) : V6 :=
  match t with
  | .T => v
  | .F => .NA
  | .U => match r with
    | some e => psi e.toV
    | none => psi v

theorem valGiven_policy (t : T3) (v : V6) : valGiven none t v = table7 t v := by
  cases t <;> rfl

theorem gammaP_F_NA : ∀ p : Option Alg, gammaP p .F .NA = unitP p := by
  intro p; cases p with
  | none => rfl
  | some a => exact gamma_F_NA a

/-- Abstract fold: every state reachable by choosing one element of each set
(`u1_algebra.fold_sets`). -/
def foldSets (a : Alg) (sets : List (List St)) : List St := sets.foldl (prod2 (op a)) [unit a]

/-! ## The standard semantics on a request -/

/-- (target value, value) of a rule: Table 4 followed by F5. -/
def ruleVal (ρ : Req) (e : Eff) (tg : Fm) (cond : Option Fm) (obs : List ObExpr) : T3 × V6 :=
  let t := tg.eval ρ
  (t, valGiven (some e) t (f5On ρ obs (match cond with
    | none => e.toV
    | some f => ruleValue .T (some (f.eval ρ)) e)))

/-- (target value, value) of a policy whose fold state is `st`: φ, F5, Tables 6–7. -/
def policyVal (ρ : Req) (a : Alg) (tg : Fm) (obs : List ObExpr) (st : St) : T3 × V6 :=
  let t := tg.eval ρ
  (t, valGiven none t (f5On ρ obs (final a st)))

mutual
/-- The contribution of a page to the fold `p` of its parent on the request ρ; for a split
page, the partial fold of its members. -/
def Page.cst (ρ : Req) (p : Option Alg) : Page → St
  | .rule _ e tg cond obs =>
      gammaP p (ruleVal ρ e tg cond obs).1 (ruleVal ρ e tg cond obs).2
  | .policy _ a _ _ tg obs slots =>
      gammaP p (policyVal ρ a tg obs (foldSt a (Slots.csts ρ a slots))).1
        (policyVal ρ a tg obs (foldSt a (Slots.csts ρ a slots))).2
  | .split _ a slots => foldSt a (Slots.csts ρ a slots)
def Slots.csts (ρ : Req) (a : Alg) : Slots → List St
  | .nil => []
  | .cons _ ch rest => Page.cst ρ (some a) ch :: Slots.csts ρ a rest
end

/-- (target value, value) of a rule or policy page on ρ. -/
def Page.tv (ρ : Req) : Page → T3 × V6
  | .rule _ e tg cond obs => ruleVal ρ e tg cond obs
  | .policy _ a _ _ tg obs slots => policyVal ρ a tg obs (foldSt a (Slots.csts ρ a slots))
  | .split .. => (.T, .NA)

/-- ⟦v⟧(r): the value of a rule or policy page. -/
def Page.value (ρ : Req) (pg : Page) : V6 := (pg.tv ρ).2

theorem Page.cst_eq (ρ : Req) (p : Option Alg) (pg : Page) (h : pg.isSplit = false) :
    pg.cst ρ p = gammaP p (pg.tv ρ).1 (pg.tv ρ).2 := by
  cases pg with
  | rule => simp only [Page.cst, Page.tv]
  | policy => simp only [Page.cst, Page.tv]
  | split => simp [Page.isSplit] at h

/-! ## Cuts and the abstract value -/

/-- A cut with its evaluation mode: the knowledge of the keys in ξ ∪ Q, the opened pages,
and whether the naive header rule of Milestones 1–4 is used. -/
structure Cfg where
  K : Known
  o : Nat → Bool
  naive : Bool := false

/-- The header set of a slot, rules (H1)–(H4).  `contrib` is the set computed from the
opened page; it is not inspected for a sealed slot. -/
def headerSet (c : Cfg) (p : Option Alg) (h : Hdr) (opened : Bool) (contrib : Unit → List St) :
    List St :=
  if violated c.K h.own then [unitP p]
  else if !h.lift.isEmpty && (c.naive || !opened) && violated c.K h.lift then h.lmask
  else if !opened then h.mask
  else contrib ()

/-- Values a rule can take when its target holds: Table 4 on the condition, then F5. -/
def ruleVT (K : Known) (e : Eff) (cond : Option Fm) (obs : List ObExpr) : List V6 :=
  f5Set K obs (match cond with
    | none => [e.toV]
    | some f => img (fun cv => ruleValue .T (some cv) e) (f.aset K))

/-- Values a policy can take when its target holds, from the set of its fold states. -/
def policyVT (K : Known) (a : Alg) (obs : List ObExpr) (states : List St) : List V6 :=
  f5Set K obs (img (final a) states)

/-- Abstract (target value, value) pairs from the target set and the set `vT`. -/
def pairsOf (r : Option Eff) (tvs : List T3) (vT : List V6) : List (T3 × V6) :=
  prod2 (fun t v => (t, valGiven r t v)) tvs vT

/-- Contribution set from the abstract pairs. -/
def contribOf (p : Option Alg) (pairs : List (T3 × V6)) : List St :=
  img (fun tv => gammaP p tv.1 tv.2) pairs

mutual
/-- (H4): the contribution set of an opened page to the fold `p` of its parent — the fold
of the header sets of its slots (all products), φ, F5, T7 over the possible target values
and γ_p (`u1_algebra.Cut.page_info` and `contribution`). -/
def Page.contrib (c : Cfg) (p : Option Alg) : Page → List St
  | .rule _ e tg cond obs =>
      contribOf p (pairsOf (some e) (tg.aset c.K) (ruleVT c.K e cond obs))
  | .policy _ a _ _ tg obs slots =>
      contribOf p (pairsOf none (tg.aset c.K)
        (policyVT c.K a obs (foldSets a (Slots.sets c a slots))))
  | .split _ a slots => foldSets a (Slots.sets c a slots)
/-- The header sets of the slots of a page, in order. -/
def Slots.sets (c : Cfg) (a : Alg) : Slots → List (List St)
  | .nil => []
  | .cons h ch rest =>
      headerSet c (some a) h (c.o ch.pid) (fun _ => Page.contrib c (some a) ch)
        :: Slots.sets c a rest
end

/-- The header set of one slot under the fold `p`. -/
def slotSet (c : Cfg) (p : Option Alg) (h : Hdr) (ch : Page) : List St :=
  headerSet c p h (c.o ch.pid) (fun _ => Page.contrib c p ch)

theorem Slots.sets_cons (c : Cfg) (a : Alg) (h : Hdr) (ch : Page) (rest : Slots) :
    Slots.sets c a (.cons h ch rest) = slotSet c (some a) h ch :: Slots.sets c a rest := by
  simp only [Slots.sets, slotSet]

/-- An index: the root header kept in the signed manifest and the root page. -/
structure Index where
  rootHdr : Hdr
  root : Page

/-- V(C): the header set of the root slot. -/
def Index.V (ix : Index) (c : Cfg) : List St := slotSet c none ix.rootHdr ix.root

/-- ⟦root⟧(r). -/
def Index.value (ix : Index) (ρ : Req) : V6 := ix.root.value ρ

/-- The cut C[ρ]: the same opened pages, every key read as in ρ. -/
def Cfg.withReq (c : Cfg) (ρ : Req) : Cfg := { c with K := full ρ }

/-- E(C), second description of Section 1.5: the union of V(C[ρ]) over the requests ρ that
agree with the known keys. -/
def Index.E (ix : Index) (c : Cfg) (x : St) : Prop :=
  ∃ ρ, Agrees c.K ρ ∧ x ∈ ix.V (c.withReq ρ)

/-- The checker accepts the decision d when V(C) = {d}. -/
def Index.accepts (ix : Index) (c : Cfg) (d : V6) : Prop := SetEq (ix.V c) [.v d]

/-! ## Valid headers

The three header rules are sound when the header of every slot bounds what the opened
page can contribute.  `SlotValid` states this on the abstract evaluation itself, so that
it covers every cut at once; `CertHier.Header` proves it for the headers the compiler
builds (Lemmas 2, 3 and 5). -/

structure SlotValid (p : Option Alg) (h : Hdr) (ch : Page) : Prop where
  /-- Lemma 3(a): the static mask contains whatever the opened page can contribute. -/
  mask : ∀ c : Cfg, c.naive = false → Page.contrib c p ch ⊆ h.mask
  /-- Lemma 2: under a violated own constraint the page contributes the unit. -/
  own : ∀ c : Cfg, c.naive = false → violated c.K h.own = true → unitP p ∈ Page.contrib c p ch
  /-- Lemma 5(5): under a violated lifted constraint the page contributes inside `lmask`. -/
  lift : ∀ c : Cfg, c.naive = false → violated c.K h.lift = true → Page.contrib c p ch ⊆ h.lmask
  /-- Lemma 3(c): the lifted mask is contained in the static mask. -/
  lsub : h.lift ≠ [] → h.lmask ⊆ h.mask

mutual
/-- Every slot below the page has a valid header and split pages continue their fold. -/
def Page.Valid : Page → Prop
  | .rule .. => True
  | .policy _ a _ _ _ _ slots => Slots.Valid a slots
  | .split _ a slots => Slots.Valid a slots
def Slots.Valid (a : Alg) : Slots → Prop
  | .nil => True
  | .cons h ch rest => SlotValid (some a) h ch ∧ Page.splitOk a ch ∧ Page.Valid ch ∧ Slots.Valid a rest
end

/-- A valid index: valid root header, valid pages, and the root is not a split page. -/
structure Index.Valid (ix : Index) : Prop where
  slot : SlotValid none ix.rootHdr ix.root
  pages : ix.root.Valid
  root : ix.root.isSplit = false

end CertHier
