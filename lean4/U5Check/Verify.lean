/-
  U5Check.Verify — the certificate checker (`u1_algebra.verify`) on top of the proved
  functions `Index.V` (Theorem 1) and `Index.obligations` (Theorem 7), the exact value set
  E(C) by enumeration (`u1_search.exact_set`) and the bag-free test of Theorem 4
  (`u1_search.bag_free`).
-/
import U5Check.Load

namespace U5Check
open CertHier

/-! ## Obligation lists as Python orders them -/

/-- (kind, identifier, pairs). -/
abbrev InstT := String × String × List (String × String)

def instT (i : Inst) : InstT := (if i.advice then "A" else "O", i.oid, i.pairs)

def pairLt (a b : String × String) : Bool := decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))

/-- Lexicographic ≤ on lists of pairs (Python tuple comparison). -/
def pairsLe : List (String × String) → List (String × String) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => if a == b then pairsLe l m else pairLt a b

def instLe (x y : InstT) : Bool :=
  if x.1 != y.1 then decide (x.1 < y.1)
  else if x.2.1 != y.2.1 then decide (x.2.1 < y.2.1)
  else pairsLe x.2.2 y.2.2

def sortInsts (l : List Inst) : List InstT := sortBy instLe (l.map instT)

def instsOfJson (j : Json) : List InstT :=
  j.asList.map fun o =>
    ((o.at! 0).asStr, (o.at! 1).asStr, (o.at! 2).asList.map fun p => ((p.at! 0).asStr, (p.at! 1).asStr))

def modeOf (s : String) : Option ObMode :=
  match s with
  | "first" => some .first | "all" => some .all | "fc" => some .fc
  | _ => none

def effOfName (s : String) : Option Eff :=
  match s with
  | "P" => some .P | "D" => some .D
  | _ => none

/-! ## Canonical support pages -/

def encVal (v : Val) : String :=
  match v with
  | .str s => Json.quote s
  | .int i => toString i
  | .bool b => if b then "true" else "false"
  | .date s => "[\"date\"," ++ Json.quote s ++ "]"

/-- The key `json.dumps(x)` by which the values of a support page are sorted. -/
def sortKeyVal (v : Val) : String :=
  match v with
  | .str s => Json.quote s (ascii := true)
  | .int i => toString i
  | .bool b => if b then "true" else "false"
  | .date s => "[\"date\", " ++ Json.quote s (ascii := true) ++ "]"

/-- Canonical support page of one key (`u1_algebra.support_page`). -/
def supportPage (kid : String) (bag : Bag) : String :=
  "{\"key\":" ++ Json.quote kid ++ ",\"values\":[" ++
    ",".intercalate ((sortBy (fun a b => strLe (sortKeyVal a) (sortKeyVal b)) bag).map encVal) ++ "]}"

/-- A list of strings as Python prints it. -/
def pyList (l : List String) : String := "[" ++ ", ".intercalate (l.map fun s => "'" ++ s ++ "'") ++ "]"

/-! ## The checker -/

structure Cert where
  decision : String
  pages : List String
  support : List (String × String)
  obMode : Option String
  obligations : List InstT

def optStr (j : Option Json) : Option String :=
  match j with
  | some (.str s) => some s
  | _ => none

def certOfJson (j : Json) : Cert :=
  { decision := (j.get! "decision").asStr
    pages := strList (j.get! "pages")
    support := (j.get! "support").asObj.toList.map fun (k, v) => (k, v.asStr)
    obMode := optStr (j.get? "ob_mode")
    obligations := instsOfJson (j.get! "obligations") }

def viewBag (view : Json) (kid : String) : R Bag :=
  match view.get? kid with
  | some b => bagOf b
  | none => pure []

/-- Pages reachable from the signed root through disclosed pages. -/
partial def reachFrom (st : Store) (todo : List String) (seen : List String) : List String :=
  match todo with
  | [] => seen
  | h :: rest =>
    match st.find? h with
    | some pg =>
      if seen.contains h then reachFrom st rest seen
      else reachFrom st (pg.slots.map (·.1) ++ rest) (seen ++ [h])
    | none => reachFrom st rest seen

/-- Check a certificate against a signed manifest and a request view; (accepted, reason).
The value test is `Index.V` and the obligation test is `Index.obligations` (the U1
procedure; `ruleL` switches the look-ahead of U3 on). -/
def verify (cert : Cert) (manifest view : Json) (ruleL : Bool := false) : R (Bool × String) := do
  let pinned := optStr (manifest.get? "ob_mode")
  if pinned.isSome && cert.obMode != pinned then
    return (false, "witness semantics differs from the one pinned in the manifest")
  let mut store : Store := []
  for data in cert.pages do
    let pg ← rawPageOf data
    if (store.find? pg.pid).isSome then return (false, "duplicate page")
    store := store ++ [pg]
  let root := manifest.get! "root"
  let reach := reachFrom store [(root.get! "h").asStr] []
  if reach.length != store.length then
    return (false, "a disclosed page is not linked to the signed root")
  let tree ← buildTree store root
  let keys := strList (manifest.get! "keys")
  let mut tbl : Array (Option Bag) := Array.replicate keys.length none
  for i in (manifest.get! "xi").asList.map Json.asNat do
    tbl := tbl.set! i (some (← viewBag view (keys.getD i "")))
  for (kid, data) in cert.support do
    match keys.idxOf? kid with
    | none => return (false, "unknown support key")
    | some idx =>
      let bag ← viewBag view kid
      if data != supportPage kid bag then return (false, "support page of " ++ kid)
      tbl := tbl.set! idx (some bag)
  let cfg : Cfg := { K := knownOf tbl, o := tree.marking reach, naive := false }
  let vs := sortedStates (tree.ix.V cfg)
  if vs != [cert.decision] then
    return (false, s!"abstract value {pyList vs} differs from the claim {cert.decision}")
  match cert.obMode with
  | none => return (true, "ok")
  | some m =>
    match effOfName cert.decision with
    | none =>
      if !cert.obligations.isEmpty then
        return (false, "obligations claimed for a decision that carries none")
      else return (true, "ok")
    | some d =>
      match modeOf m with
      | none => throw s!"unknown witness semantics {m}"
      | some μ =>
        match tree.ix.obligations ruleL μ d cfg with
        | none => return (false, "obligations are not fixed by the cut")
        | some obs =>
          if sortInsts obs != cert.obligations then
            return (false, "obligation set differs from the claim")
          else return (true, "ok")

/-! ## The verdict line of the wire verifiers (four-way check of U5b)

`verifyCode` is `verify` with the reason codes of WIRE_SPEC §9 and, for `v21 := true`, the
two rules of WIRE v2.1: a disclosed first-applicable page without the `ordered` flag is
rejected (code 3, as a page that does not parse), and the obligation walk is
`Index.obligations`.  With `v21 := false` it is the verifier of v2.0: no page rule, and the
walk `Index.obligations20`.  The checks come in the order of `u3_ref.verify_cert`. -/

/-- Unsigned LEB128, as `u3_wire.uv`. -/
partial def uvBytes (n : Nat) (acc : ByteArray := ByteArray.empty) : ByteArray :=
  if n < 128 then acc.push (UInt8.ofNat n) else uvBytes (n / 128) (acc.push (UInt8.ofNat (n % 128 + 128)))

def strBytes (s : String) : ByteArray := uvBytes s.toUTF8.size ++ s.toUTF8

/-- `u3_wire.enc_obligations`. -/
def encObligations (obs : List InstT) : ByteArray := Id.run do
  let mut out := uvBytes obs.length
  for (kind, oid, pairs) in obs do
    out := out ++ kind.toUTF8 ++ strBytes oid ++ uvBytes pairs.length
    for (a, t) in pairs do
      out := out ++ strBytes a ++ strBytes t
  return out

/-- `u3_ref.ob_digest`: the first 16 hexadecimal digits of the SHA-256 of the encoding. -/
def obDigest (obs : List InstT) : String :=
  String.ofList ((hexOfBytes (sha256 (encObligations obs))).toList.take 16)

/-- (reason code, obligations): 0 is acceptance. -/
def verifyCode (v21 : Bool) (cert : Cert) (manifest view : Json) (ruleL : Bool) : R (Nat × List InstT) := do
  let pinned := optStr (manifest.get? "ob_mode")
  if pinned.isSome && cert.obMode != pinned then return (2, [])
  let mut store : Store := []
  for data in cert.pages do
    let pg ← rawPageOf data
    if (store.find? pg.pid).isSome then return (4, [])
    store := store ++ [pg]
  if v21 && store.any (fun pg => pg.kind == "p" && pg.alg == .FA && !pg.ord) then return (3, [])
  let root := manifest.get! "root"
  let reach := reachFrom store [(root.get! "h").asStr] []
  if reach.length != store.length then return (5, [])
  let tree ← buildTree store root
  let keys := strList (manifest.get! "keys")
  let mut tbl : Array (Option Bag) := Array.replicate keys.length none
  for i in (manifest.get! "xi").asList.map Json.asNat do
    tbl := tbl.set! i (some (← viewBag view (keys.getD i "")))
  for (kid, data) in cert.support do
    match keys.idxOf? kid with
    | none => return (7, [])
    | some idx =>
      let bag ← viewBag view kid
      if data != supportPage kid bag then return (10, [])
      tbl := tbl.set! idx (some bag)
  let cfg : Cfg := { K := knownOf tbl, o := tree.marking reach, naive := false }
  if sortedStates (tree.ix.V cfg) != [cert.decision] then return (12, [])
  match cert.obMode with
  | none => return (0, [])
  | some m =>
    match effOfName cert.decision with
    | none => return (if cert.obligations.isEmpty then 0 else 13, [])
    | some d =>
      match modeOf m with
      | none => throw s!"unknown witness semantics {m}"
      | some μ =>
        let res := if v21 then tree.ix.obligations ruleL μ d cfg else tree.ix.obligations20 ruleL μ d cfg
        match res with
        | none => return (14, [])
        | some obs =>
          if sortInsts obs != cert.obligations then return (15, []) else return (0, sortInsts obs)

/-- The line every verifier prints for one certificate frame (`u3_ref.line`). -/
def verdictLine (v21 : Bool) (cert : Cert) (manifest view : Json) (ruleL : Bool) : String :=
  match verifyCode v21 cert manifest view ruleL with
  | .ok (0, obs) => s!"0 {cert.decision} {obDigest obs}"
  | .ok (code, _) => toString code
  | .error e => "error: " ++ e

/-! ## Occurrences, E(C) by enumeration and the bag-free test -/

inductive POcc
  | atom (a : Atom)
  | f5 (one : Bool)
  | sealed (vals : List Val)

def occAdd (occ : List (Nat × List POcc)) (k : Nat) (x : POcc) : List (Nat × List POcc) :=
  if occ.any (·.1 == k) then occ.map fun (k', l) => if k' == k then (k', l ++ [x]) else (k', l)
  else occ ++ [(k, [x])]

/-- Occurrences of the unread keys in a cut (`u1_search.occurrences`): atoms and fallible
assignments of the opened pages, constraints of the sealed slots. -/
def occurrences (st : Store) (rootSlot : String × String × Hdr) (opened : List String)
    (isKnown : Nat → Bool) : List (Nat × List POcc) := Id.run do
  let mut occ : List (Nat × List POcc) := []
  let mut holders : List (String × String × Hdr) := [rootSlot]
  for pid in sortStrings opened do
    match st.find? pid with
    | none => pure ()
    | some pg =>
      let atoms := pg.target.atoms ++ (match pg.cond with
        | some c => c.atoms
        | none => [])
      for a in atoms do
        for k in a.keys do
          if !isKnown k then occ := occAdd occ k (.atom a)
      for o in pg.obs do
        for x in o.assigns do
          if x.kind == .one || (x.kind == .des && x.mbp) then
            if !isKnown x.key then occ := occAdd occ x.key (.f5 (x.kind == .one))
      holders := holders ++ pg.slots
  for (child, _, hdr) in holders do
    if !opened.contains child then
      for c in hdr.own ++ hdr.lift do
        if !isKnown c.key then occ := occAdd occ c.key (.sealed c.vals)
  return occ

/-- p with: the atom is true iff some element of the bag satisfies p (`none` for
any-of-any). -/
def elementPred (a : Atom) : Option (Val → Bool) :=
  match a.kind with
  | .match => some fun x => match a.consts.head? with
      | some c => a.fn.app c x
      | none => false
  | .cmp1 => some fun x => match a.consts.head? with
      | some c => if a.cf then a.fn.app c x else a.fn.app x c
      | none => false
  | .isIn => some fun x => match a.consts.head? with
      | some c => Val.eqv c x
      | none => false
  | .member => some fun x => a.consts.any fun c => Val.eqv c x
  | .bool1 => some fun x => x == .bool true
  | .anyOfAny => none

def combs {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, r + 1 => (combs xs r).map (x :: ·) ++ combs xs (r + 1)

def subsetCap : Nat := 4096
def productCap : Nat := 60000

/-- Representative bags of one unread key (`u1_search._rep_bags`). -/
def repBags (occs : List POcc) (values : List Val) : List Bag × Bool := Id.run do
  let mut preds : List (Val → Bool) := []
  let mut sets : List (List Val) := []
  let mut pair := false
  let mut single := false
  for o in occs do
    match o with
    | .atom a =>
      match elementPred a with
      | none => pair := true
      | some p =>
        preds := preds ++ [p]
        if a.kind == .cmp1 || a.kind == .bool1 then single := true
    | .f5 _ => single := true
    | .sealed vals => sets := sets ++ [vals]
  let mut sigs : List (List Bool) := []
  let mut reps : List Val := []
  for v in values do
    if pair then reps := reps ++ [v]
    else
      let sig := preds.map (· v) ++ sets.map fun s => s.any fun c => Val.eqv c v
      if !sigs.contains sig then
        sigs := sigs ++ [sig]
        reps := reps ++ [v]
  let approx := decide (2 ^ reps.length > subsetCap)
  let mut bags : List Bag := [[]]
  for r in [1:(if approx then 2 else reps.length) + 1] do
    bags := bags ++ combs reps r
  if single then bags := bags ++ reps.map fun v => [v, v]
  return (bags, approx)

/-- The first `cap` tuples of the product, in the order of `itertools.product`. -/
def productCapped {α : Type} (lists : List (List α)) (cap : Nat) : List (List α) :=
  match lists with
  | [] => [[]]
  | l :: rest =>
    let tails := productCapped rest cap
    ((l.flatMap fun x => tails.map (x :: ·)).take cap)

structure ExactResult where
  status : String
  values : List String
  occ : List (Nat × List POcc)

/-- E(C) by enumeration of the bags of the unread keys (`u1_search.exact_set`): the union
of `Index.V` over the completions. -/
def exactSet (st : Store) (tree : Tree) (rootSlot : String × String × Hdr) (opened : List String)
    (actual : Array Bag) (isKnown : Nat → Bool) (domain : List Val) : ExactResult := Id.run do
  let occ := occurrences st rootSlot opened isKnown
  let keys := sortBy (fun a b => decide (a ≤ b)) (occ.map (·.1))
  let mut reps : List (List Bag) := []
  let mut approx := false
  let mut total : Nat := 1
  for k in keys do
    let occs := (occ.find? (·.1 == k)).map (·.2) |>.getD []
    let (b, ap) := repBags occs domain
    approx := approx || ap
    reps := reps ++ [b]
    total := total * b.length
  let o := tree.marking opened
  let mut seen : List St := []
  let assigns := (keys.map fun k => actual.getD k []) :: productCapped reps productCap
  for assign in assigns do
    let mut tbl : Array (Option Bag) := actual.map some
    for (k, b) in keys.zip assign do
      tbl := tbl.set! k (some b)
    let vs := tree.ix.V { K := knownOf tbl, o, naive := false }
    for x in vs do
      if !seen.contains x then seen := seen ++ [x]
  let status := if total > productCap then "capped" else if approx then "approx" else "exact"
  return { status, values := sortedStates seen, occ }

def keyReadOnce (occ : List (Nat × List POcc)) : Bool := occ.all fun (_, l) => l.length ≤ 1

/-- The condition of Theorem 4 on a cut (`u1_search.bag_free`). -/
def bagFree (occ : List (Nat × List POcc)) (domain : List Val) : Bool := Id.run do
  for (_, v) in occ do
    let atoms := v.filterMap fun o => match o with
      | .atom a => some a
      | _ => none
    let f5 := v.filter fun o => match o with
      | .f5 _ => true
      | _ => false
    let sealed := v.filterMap fun o => match o with
      | .sealed s => some s
      | _ => none
    if atoms.isEmpty && f5.isEmpty then continue
    if atoms.any (·.kind == .anyOfAny) then
      match atoms.head? with
      | none => return false
      | some a =>
        let lone (x : Nat) : Bool := match occ.find? (·.1 == x) with
          | some (_, l) => l.length == 1
          | none => false
        if v.length != 1 || a.k0 == a.k1 || !(lone a.k0 && lone a.k1) then return false
        continue
    let existential := atoms.all fun a =>
      (a.kind == .match || a.kind == .isIn || a.kind == .member) && !(a.mbp0 || a.mbp1)
    if atoms.length + f5.length == 1 then
      if !sealed.isEmpty && !(!atoms.isEmpty && existential) then return false
      continue
    if !f5.isEmpty || !existential || (dedup atoms).length < atoms.length then return false
    let preds := atoms.map fun a => (elementPred a).getD fun _ => false
    let cands := domain ++ atoms.flatMap (·.consts)
    let others (i : Nat) (x : Val) : Bool := (preds.zipIdx.any fun (p, j) => j != i && p x)
    let priv (i : Nat) (pool : List Val) : Bool := pool.any fun x => (preds.getD i fun _ => false) x && !others i x
    let tolerant (i : Nat) (pool : List Val) : Bool := pool.any fun x => !others i x
    if !((List.range atoms.length).all fun i => priv i cands) then return false
    if !(sealed.all fun s => (List.range atoms.length).all fun i => tolerant i s) then return false
  return true

/-- Definition 3 as the proof of Theorem 4 states it (`CertHier.Index.occs`) against the
occurrences of the reference (`u1_search.occurrences`), for every unread key.  The Lean
list leaves out the pages below a slot in case (H1), which the slot seals to the unit
whatever they hold; it must therefore be contained in the reference list as a multiset:
the same atoms and fallible assignments or fewer, and no sealed constraint that the
reference does not list.  Returns (contained, equal on atoms and assignments). -/
def occsAgree (ix : Index) (cfg : Cfg) (port : List (Nat × List POcc)) : Bool × Bool :=
  let lean := ix.occs cfg
  let keys := (dedup (port.map (·.1) ++ lean.flatMap fun o => match o with
    | .atom a => a.keys
    | .asg x => [x.key]
    | .con c => [c.key])).filter fun k => (cfg.K k).isNone
  let per := keys.map fun k =>
    let p := (port.find? (·.1 == k)).map (·.2) |>.getD []
    let pAtoms := p.filterMap fun o => match o with
      | .atom a => some a
      | _ => none
    let pF5 := (p.filter fun o => match o with
      | .f5 _ => true
      | _ => false).length
    let pSealed := p.filterMap fun o => match o with
      | .sealed s => some s
      | _ => none
    let lAtoms := lean.flatMap fun o => match o with
      | .atom a => (a.keys.filter (· == k)).map fun _ => a
      | _ => []
    let lAsg := (lean.filter fun o => match o with
      | .asg x => x.key == k
      | _ => false).length
    let lCons := lean.filterMap fun o => match o with
      | .con c => if c.key == k then some c.vals else none
      | _ => none
    ((lAtoms.all fun a => lAtoms.count a ≤ pAtoms.count a) && lAsg ≤ pF5 &&
        (lCons.all fun s => pSealed.contains s),
      lAtoms.isPerm pAtoms && lAsg == pF5)
  (per.all (·.1), per.all (·.2))

mutual
/-- The structural conditions of Theorem 7 on a store: a rule-combining vertex combines
rules and a first-applicable vertex is ordered. -/
partial def obWFPage : Page → Bool
  | .rule .. => true
  | .policy _ a ord rc _ _ slots => (!rc || Slots.rulesOnly slots) && (a != .FA || ord) && obWFSlots slots
  | .split _ _ slots => obWFSlots slots
partial def obWFSlots : Slots → Bool
  | .nil => true
  | .cons _ ch rest => obWFPage ch && obWFSlots rest
end

end U5Check
