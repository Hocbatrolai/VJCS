/-
  U5Check.Load — from the JSON of the vector files to the structures of `CertHier`:
  values, atoms, formulas, obligation expressions, slot headers, pages, and the page tree
  (`CertHier.Page`) of a store or of the pages a certificate discloses.

  A page is named by the SHA-256 of its canonical bytes.  In the tree every page gets a
  number `pid`; the table `ids` gives the hash behind each number, and a cut marks a page
  as opened through its hash.  A slot whose page is not available (a sealed slot of a
  certificate) points to a placeholder of the kind its header states; the abstract
  evaluation never looks inside a sealed slot.
-/
import CertHier
import U5Check.Json
import U5Check.Sha256

namespace U5Check
open CertHier

abbrev R := Except String

def valOf (j : Json) : R Val :=
  match j with
  | .str s => pure (.str s)
  | .bool b => pure (.bool b)
  | .int i => pure (.int i)
  | .arr a =>
    if a.size == 2 && (a[0]!).asStr == "date" then pure (.date (a[1]!).asStr)
    else throw "unsupported typed value"
  | _ => throw "unsupported value (doubles are outside wire format v2.0)"

def bagOf (j : Json) : R Bag := j.asList.mapM valOf

def v6Of (s : String) : R V6 :=
  match s with
  | "NA" => pure .NA | "P" => pure .P | "D" => pure .D
  | "IP" => pure .IP | "ID" => pure .ID | "IDP" => pure .IDP
  | _ => throw s!"unknown value {s}"

def stOf (s : String) : R St :=
  match s with
  | "N" => pure .n
  | "E" => pure .e
  | "1:NA" => pure (.one .NA) | "1:P" => pure (.one .P) | "1:D" => pure (.one .D)
  | "1:IP" => pure (.one .IP) | "1:ID" => pure (.one .ID) | "1:IDP" => pure (.one .IDP)
  | _ => do pure (.v (← v6Of s))

def v6Name : V6 → String
  | .NA => "NA" | .P => "P" | .D => "D" | .IP => "IP" | .ID => "ID" | .IDP => "IDP"

def stName : St → String
  | .v x => v6Name x
  | .n => "N"
  | .e => "E"
  | .one x => "1:" ++ v6Name x

def t3Of (s : String) : R T3 :=
  match s with
  | "T" => pure .T | "F" => pure .F | "U" => pure .U
  | _ => throw s!"unknown truth value {s}"

def t3Name : T3 → String
  | .T => "T" | .F => "F" | .U => "U"

def effOf (s : String) : R Eff :=
  match s with
  | "P" => pure .P | "D" => pure .D
  | _ => throw s!"unknown effect {s}"

def algOf (s : String) : R Alg :=
  match s with
  | "DO" => pure .DO | "PO" => pure .PO | "FA" => pure .FA | "OOA" => pure .OOA
  | "DUP" => pure .DUP | "PUD" => pure .PUD | "LDO_R" => pure .LDO_R | "LPO_R" => pure .LPO_R
  | "LDO_P" => pure .LDO_P | "LPO_P" => pure .LPO_P
  | _ => throw s!"unknown algorithm {s}"

def algName : Alg → String
  | .DO => "DO" | .PO => "PO" | .FA => "FA" | .OOA => "OOA" | .DUP => "DUP" | .PUD => "PUD"
  | .LDO_R => "LDO_R" | .LPO_R => "LPO_R" | .LDO_P => "LDO_P" | .LPO_P => "LPO_P"

def allAlgs : List Alg := [.DO, .PO, .FA, .OOA, .DUP, .PUD, .LDO_R, .LPO_R, .LDO_P, .LPO_P]
def allV6 : List V6 := [.NA, .P, .D, .IP, .ID, .IDP]

/-- The comparison function behind an XACML function name (`u1_algebra.PRED`). -/
def fnOf (j : Json) : R Fn :=
  match j with
  | .null => pure .eq
  | .str name =>
    if name == "" then pure .eq
    else if name == "string-equal-ignore-case" then throw "string-equal-ignore-case is refused (wire v2.0)"
    else if name.endsWith "-greater-than-or-equal" then pure .ge
    else if name.endsWith "-less-than-or-equal" then pure .le
    else if name.endsWith "-greater-than" then pure .gt
    else if name.endsWith "-less-than" then pure .lt
    else if name.endsWith "-equal" then pure .eq
    else throw s!"unknown function {name}"
  | _ => throw "bad function name"

def kindOfStr (s : String) : R AKind :=
  match s with
  | "match" => pure .match | "cmp1" => pure .cmp1 | "is_in" => pure .isIn
  | "member" => pure .member | "any_of_any" => pure .anyOfAny | "bool1" => pure .bool1
  | _ => throw s!"unknown atom kind {s}"

/-- `["a", kind, fn, consts, keys, mbp, cf]`. -/
def atomOf (a : Array Json) : R Atom := do
  let kind ← kindOfStr (a[1]!).asStr
  let fn ← fnOf a[2]!
  let consts ← (a[3]!).asList.mapM valOf
  let keys := (a[4]!).asList.map Json.asNat
  let mbp := (a[5]!).asList.map Json.asBool
  let k0 := keys.headD 0
  let two := kind == .anyOfAny
  pure { kind, fn, consts, k0, k1 := if two then keys.getD 1 k0 else k0,
         mbp0 := mbp.headD false, mbp1 := if two then mbp.getD 1 false else false,
         cf := (a[6]!).asBool }

/-- A formula of the page format: `true`, an atom, `["not", f]`, `["and", f…]`, `["or", f…]`.
The n-ary connectives are folded from the left, as the reference evaluator does. -/
partial def fmOf (j : Json) : R Fm :=
  match j with
  | .bool true => pure .tt
  | .arr a => do
    let tag := (a[0]!).asStr
    if tag == "a" then pure (.atom (← atomOf a))
    else if tag == "not" then pure (.not (← fmOf a[1]!))
    else if tag == "and" then
      let parts ← (a.toList.drop 1).mapM fmOf
      pure (parts.foldl (fun acc p => .and acc p) .tt)
    else if tag == "or" then
      let parts ← (a.toList.drop 1).mapM fmOf
      pure (parts.foldl (fun acc p => .or acc p) .ff)
    else throw s!"unknown formula tag {tag}"
  | _ => throw "bad formula"

/-- `[kind, id, effect, [[attribute id, x]…]]` with x = `["c", text]`, `["d", key, mbp]` or
`["1", key, mbp]`. -/
def obOf (j : Json) : R ObExpr := do
  let eff ← effOf (j.at! 2).asStr
  let assigns ← (j.at! 3).asList.mapM fun a => do
    let aid := (a.at! 0).asStr
    let x := a.at! 1
    let tag := (x.at! 0).asStr
    if tag == "c" then
      let text := match x.at! 1 with
        | .str s => s
        | other => other.render
      pure ({ aid, kind := .const, text, key := 0, mbp := false } : Assign)
    else if tag == "d" then
      pure { aid, kind := .des, text := "", key := (x.at! 1).asNat, mbp := (x.at! 2).asBool }
    else if tag == "1" then
      pure { aid, kind := .one, text := "", key := (x.at! 1).asNat, mbp := (x.at! 2).asBool }
    else throw s!"unknown assignment form {tag}"
  pure { advice := (j.at! 0).asStr == "A", oid := (j.at! 1).asStr, eff, assigns }

def consOf (j : Json) : R (List Con) :=
  j.asList.mapM fun c => do
    pure ({ key := (c.at! 0).asNat, vals := ← bagOf (c.at! 1) } : Con)

/-- A slot header: (hash of the child page, kind of the child, header). -/
def hdrOf (j : Json) : R (String × String × Hdr) := do
  let mask ← (j.get! "m").asList.mapM fun s => stOf s.asStr
  let own ← consOf (j.getD "own" (.arr #[]))
  let lift ← consOf (j.getD "lift" (.arr #[]))
  let lmask ← (j.getD "lm" (.arr #[])).asList.mapM fun s => stOf s.asStr
  let ob := j.getD "ob" (.arr #[.int 0, .int 0])
  pure ((j.get! "h").asStr, (j.get! "k").asStr,
    { mask, own, lift, lmask, obP := (ob.at! 0).asBool, obD := (ob.at! 1).asBool })

/-- A page as its canonical bytes describe it. -/
structure RawPage where
  pid : String
  kind : String
  alg : Alg
  ord : Bool
  rc : Bool
  effect : Eff
  target : Fm
  cond : Option Fm
  obs : List ObExpr
  slots : List (String × String × Hdr)
  size : Nat
  deriving Inhabited

def rawPageOf (text : String) : R RawPage := do
  let j ← Json.parse text
  let kind := (j.get! "kind").asStr
  let alg ← match j.get? "alg" with
    | some a => algOf a.asStr
    | none => pure .DO
  let effect ← match j.get? "effect" with
    | some e => effOf e.asStr
    | none => pure .P
  let target ← match j.get? "target" with
    | some t => if kind == "s" then pure Fm.tt else fmOf t
    | none => pure Fm.tt
  let cond ← match j.get? "cond" with
    | some .null => pure none
    | some c => do pure (some (← fmOf c))
    | none => pure none
  let obs ← (j.getD "ob" (.arr #[])).asList.mapM obOf
  let slots ← (j.getD "slots" (.arr #[])).asList.mapM hdrOf
  pure { pid := sha256Hex text, kind, alg, ord := (j.getD "ord" (.int 0)).asBool,
         rc := (j.getD "rc" (.int 0)).asBool, effect, target, cond, obs, slots,
         size := text.toUTF8.size }

/-- The pages at hand, by hash. -/
abbrev Store := List RawPage

def Store.find? (st : Store) (h : String) : Option RawPage := List.find? (·.pid == h) st

/-- Build the page tree below the page with hash `h`; a page that is not at hand becomes a
placeholder of the kind `kind` (and, for a split page, of the algorithm `alg`). -/
partial def buildPage (st : Store) (h kind : String) (alg : Alg) : StateM (Array String) Page := do
  let ids ← get
  let pid := ids.size
  set (ids.push h)
  match st.find? h with
  | none =>
    pure (if kind == "r" then .rule pid .P .tt none []
          else if kind == "s" then .split pid alg .nil
          else .policy pid .DO false false .tt [] .nil)
  | some pg =>
    if pg.kind == "r" then pure (.rule pid pg.effect pg.target pg.cond pg.obs)
    else do
      let mut children : List (Hdr × Page) := []
      for (ch, k, hdr) in pg.slots do
        let child ← buildPage st ch k pg.alg
        children := children ++ [(hdr, child)]
      let slots := children.foldr (fun hc acc => Slots.cons hc.1 hc.2 acc) Slots.nil
      pure (if pg.kind == "s" then .split pid pg.alg slots
            else .policy pid pg.alg pg.ord pg.rc pg.target pg.obs slots)

/-- An index with the hash of every page number. -/
structure Tree where
  ix : Index
  ids : Array String
  rootHash : String

def buildTree (st : Store) (rootHdr : Json) : R Tree := do
  let (h, kind, hdr) ← hdrOf rootHdr
  let (root, ids) := (buildPage st h kind .DO).run #[]
  pure { ix := { rootHdr := hdr, root }, ids, rootHash := h }

/-- The marking of a cut: the pages whose hash is in `opened`. -/
def Tree.marking (t : Tree) (opened : List String) : Nat → Bool :=
  let flags := t.ids.map fun h => opened.contains h
  fun pid => flags.getD pid false

/-- Knowledge from a table of bags by key index. -/
def knownOf (tbl : Array (Option Bag)) : Known := fun k => tbl.getD k none

def reqOf (tbl : Array (Option Bag)) : Req := fun k => (tbl.getD k none).getD []

/-- Bags of a request `{key id: [values]}` for the listed key ids; a key that the request
does not mention has the empty bag. -/
def tableOf (keys : List String) (request : Json) (known : String → Bool) : R (Array (Option Bag)) := do
  let mut out : Array (Option Bag) := #[]
  for kid in keys do
    if known kid then
      let bag ← match request.get? kid with
        | some b => bagOf b
        | none => pure []
      out := out.push (some bag)
    else out := out.push none
  pure out

/-! ### Sorting, as Python sorts strings and tuples (by code point) -/

def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: l => if le x y then x :: y :: l else y :: insertBy le x l

def sortBy {α : Type} (le : α → α → Bool) (l : List α) : List α := l.foldr (insertBy le) []

def strLe (a b : String) : Bool := !decide (b < a)

def sortStrings (l : List String) : List String := sortBy strLe l

def sortedStates (l : List St) : List String := sortStrings ((dedup l).map stName)

def strList (j : Json) : List String := j.asList.map Json.asStr

end U5Check
