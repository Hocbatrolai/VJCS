/-
  CertHier.Obligations — Theorem 7 (obligation-complete certificates) and Theorem 7′
  (rule L) (U1, Section 7; U3, `u3_obl.py`).

  * `Page.W` is the witness semantics W_μ of Definition 5 on a request, for the three
    semantics `first`, `all` and `fc` (first carrier), read through split pages.
  * `obProc` is the checker procedure Ob_μ(C, d) of Section 7.2 (`u1_algebra.Cut._ob`);
    with the flag `ruleL` it is the procedure of U3 (`u3_obl.CutL._ob`), which scans the
    later units before it asks for a refinement.
  * `theorem7_sound` / `theorem7'_sound`: if the procedure returns L on a cut that fixes
    the decision d, then W_μ(root) = L on every request that agrees with the known keys.

  WIRE v2.1 (U5b).  A first-applicable vertex is ordered by definition: `kindOf` and `obProc`
  walk it with a stop whatever its `ordered` flag says, and `Page.faCheck` is the page-level
  test that rejects a disclosed first-applicable page without the flag.  The v2.0 reading
  (`kindOf20`, `Page.W20`, `obProc20`: the flag alone decides) is kept for comparison; the
  two agree on every store whose first-applicable pages carry the flag (`CertHier.WireV21`).
-/
import CertHier.Header

namespace CertHier

/-! ## Instances of obligation and advice expressions -/

/-- An instance: kind (obligation or advice), identifier, sorted attribute assignments. -/
structure Inst where
  advice : Bool
  oid : String
  pairs : List (String × String)
  deriving DecidableEq, Repr, Inhabited

/-- Text of a value in an attribute assignment (`u1_algebra.text`). -/
def Val.text : Val → String
  | .str s => s
  | .int i => toString i
  | .bool b => if b then "true" else "false"
  | .date s => s

/-- Order of the pairs of an instance: by identifier, then by text. -/
def pairLe (a b : String × String) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && !decide (b.2 < a.2))

def insertPair (x : String × String) : List (String × String) → List (String × String)
  | [] => [x]
  | y :: l => if pairLe x y then x :: y :: l else y :: insertPair x l

def sortPairs : List (String × String) → List (String × String)
  | [] => []
  | x :: l => insertPair x (sortPairs l)

/-- The assignments one expression part produces: a constant gives one pair, a designator
one pair per element of the bag. -/
def Assign.pairsOn (x : Assign) (b : Bag) : List (String × String) :=
  match x.kind with
  | .const => [(x.aid, x.text)]
  | _ => b.map fun v => (x.aid, v.text)

/-- The instance of an expression on a request. -/
def ObExpr.inst (o : ObExpr) (ρ : Req) : Inst :=
  { advice := o.advice, oid := o.oid,
    pairs := sortPairs (o.assigns.flatMap fun x => x.pairsOn (ρ x.key)) }

/-- The instances of the own expressions of effect d, in document order. -/
def ownInst (ρ : Req) (obs : List ObExpr) (d : Eff) : List Inst :=
  (obs.filter (·.eff == d)).map (·.inst ρ)

/-- All designator keys of the expression are read. -/
def ObExpr.keysKnown (o : ObExpr) (K : Known) : Bool :=
  o.assigns.all fun x => x.kind == .const || (K x.key).isSome

/-- Step 3 of the procedure: the instances of the own expressions for d, or failure when a
designator key is unread (`u1_algebra.Cut._own`). -/
def ownInst? (K : Known) (obs : List ObExpr) (d : Eff) : Option (List Inst) :=
  if (obs.filter (·.eff == d)).all (·.keysKnown K) then
    some ((obs.filter (·.eff == d)).map (·.inst K.completion))
  else none

/-! ## The witness semantics W_μ (Definition 5) -/

/-- The three witness semantics a manifest can pin. -/
inductive ObMode | first | all | fc
  deriving DecidableEq, Repr, Inhabited

/-- How the children of one vertex are walked for the decision d. -/
inductive WalkKind | first | all | fc
  deriving DecidableEq, Repr, Inhabited

/-- The contribution of a child whose value is the effect d (target true). -/
def cdOf (a : Alg) (d : Eff) : St := gamma a .T d.toV

/-- The rule-combining algorithms with the first-carrier rule. -/
def isFcAlg : Alg → Bool
  | .DO | .PO | .DUP | .PUD => true
  | _ => false

/-- The walk at a vertex (WIRE v2.1): `fc` at a rule-combining DO / PO / DUP / PUD vertex
whose decision is its overriding effect (under the semantics `fc`); otherwise `first` when
the semantics has a stop (`first`, `fc`, an ordered vertex under `all`, and every
first-applicable vertex, which never evaluates the children after the first applicable
one); otherwise `all`. -/
def kindOf (μ : ObMode) (a : Alg) (ord rc : Bool) (d : Eff) : WalkKind :=
  if μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d) then .fc
  else if μ != .all || ord || a == .FA then .first
  else .all

/-- The walk at a vertex as WIRE v2.0 read it: the `ordered` flag of the page alone decides
whether a vertex has a stop under `all`. -/
def kindOf20 (μ : ObMode) (a : Alg) (ord rc : Bool) (d : Eff) : WalkKind :=
  if μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d) then .fc
  else if μ != .all || ord then .first
  else .all

/-- One child in the walk: `st` says the walk has already ended; v is the value of the
child, s its contribution, `carries` whether it has an own expression of effect d, and w
its own multiset W_μ. -/
def stepOf (k : WalkKind) (a : Alg) (d : Eff) (st : Bool) (v : V6) (s : St) (carries : Bool)
    (w : List Inst) : List Inst × Bool :=
  if st then ([], true)
  else match k with
    | .all => (if v = d.toV then w else [], false)
    | .first => (if v = d.toV then w else [], walkAbs a s)
    | .fc => if v = d.toV ∧ carries = true then (w, true) else ([], false)

mutual
/-- The walk through one slot: a child of the vertex, or — through a split page — a run of
its children.  Returns the instances collected and whether the walk has ended. -/
def Page.walkStep (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    Page → Bool → List Inst × Bool
  | .split _ _ inner, st => Slots.walk ρ μ d a k inner st
  | .rule pid e tg cond obs, st =>
      stepOf k a d st ((Page.rule pid e tg cond obs).tv ρ).2
        ((Page.rule pid e tg cond obs).cst ρ (some a)) (obsHas d obs) (ownInst ρ obs d)
  | .policy pid a' ord rc tg obs slots, st =>
      stepOf k a d st ((Page.policy pid a' ord rc tg obs slots).tv ρ).2
        ((Page.policy pid a' ord rc tg obs slots).cst ρ (some a)) (obsHas d obs)
        (ownInst ρ obs d ++ (Slots.walk ρ μ d a' (kindOf μ a' ord rc d) slots false).1)
/-- The walk over the slots of a page in document order. -/
def Slots.walk (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    Slots → Bool → List Inst × Bool
  | .nil, st => ([], st)
  | .cons _ ch rest, st =>
      ((Page.walkStep ρ μ d a k ch st).1 ++
          (Slots.walk ρ μ d a k rest (Page.walkStep ρ μ d a k ch st).2).1,
        (Slots.walk ρ μ d a k rest (Page.walkStep ρ μ d a k ch st).2).2)
end

/-- **Definition 5.**  W_μ(v) for a vertex v of value d: the instances of its own
expressions of effect d, followed by W_μ of its witness children in document order. -/
def Page.W (ρ : Req) (μ : ObMode) (d : Eff) : Page → List Inst
  | .rule _ _ _ _ obs => ownInst ρ obs d
  | .policy _ a ord rc _ obs slots =>
      ownInst ρ obs d ++ (Slots.walk ρ μ d a (kindOf μ a ord rc d) slots false).1
  | .split .. => []

mutual
/-- The walk of WIRE v2.0 through one slot (`kindOf20` at the vertices below). -/
def Page.walkStep20 (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    Page → Bool → List Inst × Bool
  | .split _ _ inner, st => Slots.walk20 ρ μ d a k inner st
  | .rule pid e tg cond obs, st =>
      stepOf k a d st ((Page.rule pid e tg cond obs).tv ρ).2
        ((Page.rule pid e tg cond obs).cst ρ (some a)) (obsHas d obs) (ownInst ρ obs d)
  | .policy pid a' ord rc tg obs slots, st =>
      stepOf k a d st ((Page.policy pid a' ord rc tg obs slots).tv ρ).2
        ((Page.policy pid a' ord rc tg obs slots).cst ρ (some a)) (obsHas d obs)
        (ownInst ρ obs d ++ (Slots.walk20 ρ μ d a' (kindOf20 μ a' ord rc d) slots false).1)
def Slots.walk20 (ρ : Req) (μ : ObMode) (d : Eff) (a : Alg) (k : WalkKind) :
    Slots → Bool → List Inst × Bool
  | .nil, st => ([], st)
  | .cons _ ch rest, st =>
      ((Page.walkStep20 ρ μ d a k ch st).1 ++
          (Slots.walk20 ρ μ d a k rest (Page.walkStep20 ρ μ d a k ch st).2).1,
        (Slots.walk20 ρ μ d a k rest (Page.walkStep20 ρ μ d a k ch st).2).2)
end

/-- W_μ as WIRE v2.0 read it: a first-applicable page without the `ordered` flag is walked
without a stop under `all`. -/
def Page.W20 (ρ : Req) (μ : ObMode) (d : Eff) : Page → List Inst
  | .rule _ _ _ _ obs => ownInst ρ obs d
  | .policy _ a ord rc _ obs slots =>
      ownInst ρ obs d ++ (Slots.walk20 ρ μ d a (kindOf20 μ a ord rc d) slots false).1
  | .split .. => []

/-! ## The checker procedure Ob_μ(C, d) and rule L -/

mutual
/-- The units of a page: its slots in document order, an opened split page being replaced
by its own units and a split slot in case (H1) being skipped (`u1_algebra.Cut._units`). -/
def Page.unitsOf (c : Cfg) (h : Hdr) : Page → List (Hdr × Page)
  | .split pid a inner =>
      if violated c.K h.own then []
      else if c.o pid then Slots.units c inner
      else [(h, .split pid a inner)]
  | .rule pid e tg cond obs => [(h, .rule pid e tg cond obs)]
  | .policy pid a ord rc tg obs slots => [(h, .policy pid a ord rc tg obs slots)]
def Slots.units (c : Cfg) : Slots → List (Hdr × Page)
  | .nil => []
  | .cons h ch rest => Page.unitsOf c h ch ++ Slots.units c rest
end

/-- Abstract (target value, value) pairs of an opened rule or policy page. -/
def Page.pairs (c : Cfg) : Page → List (T3 × V6)
  | .rule _ e tg cond obs => pairsOf (some e) (tg.aset c.K) (ruleVT c.K e cond obs)
  | .policy _ a _ _ tg obs slots =>
      pairsOf none (tg.aset c.K) (policyVT c.K a obs (foldSets a (Slots.sets c a slots)))
  | .split .. => []

/-- Does the contribution γ(d) identify the child value d? -/
def gammaInj (a : Alg) (d : Eff) : Bool :=
  a == .OOA || (Enum.all (α := V6)).all fun v => gV a v != gV a d.toV || v == d.toV

/-- What the walk knows about one unit. -/
structure UStat where
  anyAbs : Bool
  allAbs : Bool
  maybe : Bool
  sure : Bool
  deriving Repr

/-- A sealed split page hides its members: it *may* hold a child of value d with an
expression for d when its hasOb bit is set and its header set contains γ(d) (when γ(d) ends
a walk) or differs from {1} (otherwise). -/
def maybeSplit (c : Cfg) (a : Alg) (d : Eff) (u : Hdr × Page) : Bool :=
  u.1.ob d && (if walkAbs a (cdOf a d) then (slotSet c (some a) u.1 u.2).contains (cdOf a d)
               else (slotSet c (some a) u.1 u.2).any (· != unit a))

/-- The abstract value set of an opened rule or policy unit ({NA} in case (H1)). -/
def valueSet (c : Cfg) (u : Hdr × Page) : List V6 :=
  if violated c.K u.1.own then [V6.NA] else img (·.2) (Page.pairs c u.2)

def maybeOpen (c : Cfg) (d : Eff) (u : Hdr × Page) : Bool :=
  u.1.ob d && (valueSet c u).contains d.toV

def sureOpen (c : Cfg) (d : Eff) (u : Hdr × Page) : Bool :=
  (valueSet c u).all (· == d.toV) && !(valueSet c u).isEmpty

def maybeSealed (c : Cfg) (a : Alg) (d : Eff) (u : Hdr × Page) : Bool :=
  u.1.ob d && (slotSet c (some a) u.1 u.2).contains (cdOf a d)

def sureSealed (c : Cfg) (a : Alg) (d : Eff) (u : Hdr × Page) : Bool :=
  gammaInj a d && (slotSet c (some a) u.1 u.2).all (· == cdOf a d) && !(slotSet c (some a) u.1 u.2).isEmpty

/-- Status of a unit u under the fold a for the decision d: whether some / every element
of its header set ends a document-order walk, whether u *may* have value d and hold an
expression for d, and whether u is *sure* to have value d. -/
def unitStat (c : Cfg) (a : Alg) (d : Eff) (u : Hdr × Page) : UStat :=
  { anyAbs := (slotSet c (some a) u.1 u.2).any (walkAbs a)
    allAbs := (slotSet c (some a) u.1 u.2).all (walkAbs a)
    maybe := if u.2.isSplit then maybeSplit c a d u
             else if c.o u.2.pid then maybeOpen c d u else maybeSealed c a d u
    sure := if u.2.isSplit then false
            else if c.o u.2.pid then sureOpen c d u else sureSealed c a d u }

/-- Rule L: scan the later units in document order.  A unit that can contribute means the
outcome depends on the current unit (`false`); a unit that surely ends the walk, or the end
of the list, fixes the outcome (`true`). -/
def scanFixed (c : Cfg) (a : Alg) (d : Eff) : List (Hdr × Page) → Bool
  | [] => true
  | v :: vs =>
      if (unitStat c a d v).maybe then false
      else if (unitStat c a d v).allAbs then true
      else scanFixed c a d vs

/-- Step 4 of the procedure: the walk over the units of a page.  `rec` is the procedure
itself on a unit; `ruleL` switches the look-ahead of U3 on. -/
def walkUnits (ruleL : Bool) (c : Cfg) (a : Alg) (d : Eff) (first fc : Bool)
    (rec : Hdr → Page → Option (List Inst)) : List (Hdr × Page) → Option (List Inst)
  | [] => some []
  | u :: us =>
      if fc && !u.1.ob d then walkUnits ruleL c a d first fc rec us
      else if !(unitStat c a d u).maybe then
        if first && !fc && (unitStat c a d u).anyAbs then
          if (unitStat c a d u).allAbs then some []
          else if ruleL && scanFixed c a d us then some []
          else none
        else walkUnits ruleL c a d first fc rec us
      else if u.2.isSplit then none
      else if !(unitStat c a d u).sure then none
      else match rec u.1 u.2 with
        | none => none
        | some sub =>
            if fc || (first && (unitStat c a d u).allAbs) then some sub
            else (walkUnits ruleL c a d first fc rec us).map (sub ++ ·)

/-- **Procedure Ob_μ(C, d)** on the slot (h, pg), with a recursion bound `fuel` (the height
of the page suffices).  `none` is a failure: the prover must open a page or read a key. -/
def obProc (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) : Nat → Hdr → Page → Option (List Inst)
  | 0, _, _ => none
  | fuel + 1, h, pg =>
      if !h.ob d then some []
      else if !c.o pg.pid then none
      else match pg with
        | .rule _ _ _ _ obs => ownInst? c.K obs d
        | .split .. => none
        | .policy _ a ord rc _ obs slots =>
            match ownInst? c.K obs d with
            | none => none
            | some own =>
                let fc := μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d)
                let first := μ != .all || ord || a == .FA
                (walkUnits ruleL c a d first fc (obProc ruleL μ d c fuel) (Slots.units c slots)).map
                  (own ++ ·)

/-- The procedure of WIRE v2.0 (`u1_algebra.Cut._ob` as U1 and U3 shipped it): the walk of a
vertex has a stop under `all` only when the page carries the `ordered` flag. -/
def obProc20 (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) : Nat → Hdr → Page → Option (List Inst)
  | 0, _, _ => none
  | fuel + 1, h, pg =>
      if !h.ob d then some []
      else if !c.o pg.pid then none
      else match pg with
        | .rule _ _ _ _ obs => ownInst? c.K obs d
        | .split .. => none
        | .policy _ a ord rc _ obs slots =>
            match ownInst? c.K obs d with
            | none => none
            | some own =>
                let fc := μ == .fc && rc && isFcAlg a && walkAbs a (cdOf a d)
                let first := μ != .all || ord
                (walkUnits ruleL c a d first fc (obProc20 ruleL μ d c fuel) (Slots.units c slots)).map
                  (own ++ ·)

mutual
/-- **The page test of WIRE v2.1.**  No opened first-applicable page lacks the `ordered`
flag (a verifier sees the opened pages only; the walk never enters a sealed one). -/
def Page.faCheck (c : Cfg) : Page → Bool
  | .rule .. => true
  | .policy pid a ord _ _ _ slots => !c.o pid || ((a != .FA || ord) && Slots.faCheck c slots)
  | .split pid _ slots => !c.o pid || Slots.faCheck c slots
def Slots.faCheck (c : Cfg) : Slots → Bool
  | .nil => true
  | .cons _ ch rest => Page.faCheck c ch && Slots.faCheck c rest
end

mutual
/-- Every first-applicable page of the tree carries the `ordered` flag (what the compiler
of U1 always writes). -/
def Page.FAOrd : Page → Prop
  | .rule .. => True
  | .policy _ a ord _ _ _ slots => (a = .FA → ord = true) ∧ Slots.FAOrd slots
  | .split _ _ slots => Slots.FAOrd slots
def Slots.FAOrd : Slots → Prop
  | .nil => True
  | .cons _ ch rest => Page.FAOrd ch ∧ Slots.FAOrd rest
end

mutual
/-- Height of a page (split pages do not count: their units belong to the vertex). -/
def Page.height : Page → Nat
  | .rule .. => 1
  | .policy _ _ _ _ _ _ slots => Slots.height slots + 1
  | .split _ _ slots => Slots.height slots
def Slots.height : Slots → Nat
  | .nil => 0
  | .cons _ ch rest => max (Page.height ch) (Slots.height rest)
end

/-- The obligation test of a certificate: Ob_μ(C, d) on the root slot. -/
def Index.obligations (ix : Index) (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) :
    Option (List Inst) :=
  obProc ruleL μ d c (ix.root.height + 1) ix.rootHdr ix.root

/-- The obligation test of WIRE v2.0 on the root slot. -/
def Index.obligations20 (ix : Index) (ruleL : Bool) (μ : ObMode) (d : Eff) (c : Cfg) :
    Option (List Inst) :=
  obProc20 ruleL μ d c (ix.root.height + 1) ix.rootHdr ix.root

/-- The page test of WIRE v2.1 on the opened pages of a cut. -/
def Index.pageCheck21 (ix : Index) (c : Cfg) : Bool := ix.root.faCheck c

end CertHier
