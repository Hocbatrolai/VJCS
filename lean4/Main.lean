/-
  u5_golden_check — differential conformance of the Lean 4 development with the Python
  reference of U1 (and, through the same golden file, with the Java and Rust verifiers of
  U3).

      u5_golden_check <u1_golden_vectors.json> <u5_aux_vectors.json> <out.json> [tiers_offline.json]
      u5_golden_check fourway <u5b_fourway_cases.json> <out.json>
      u5_golden_check u5c <u5c_vectors.json> <out.json>

  The second form (U5b) prints, for every certificate of the case file, the verdict line the
  Java, Rust and Python verifiers of the wire format print for the same certificate — under
  WIRE v2.1 and under v2.0 — and checks the (B1) Pair vectors of Theorem 4.  The third form
  (U5c) checks the reductions, the tree programme, the padding rule, the RFC 9162 trees (with
  real SHA-256) and the epoch maintenance of `CertHier.Complexity`, `CertHier.Padding` and
  `CertHier.EpochCrypto` against the Python code of U1 and U3.

  Every check calls the functions the theorems of `CertHier` are about: `comb`, `op`,
  `gamma`, `final` (Lemma 1), `liftedMask` blocks and `Index.build` (Lemmas 3 and 5),
  `Index.V` and `Index.value` (Theorem 1), `Index.obligations` and `Page.W` (Theorems 7 and
  7′), `pxBag`, `ancBag` (Lemma U2.1), `runTier`, `countGe`, `profile` (tier law).
  Exit code 0 means zero mismatches.
-/
import U5Check

open U5Check CertHier

structure Sec where
  name : String
  checks : IO.Ref Nat
  bad : IO.Ref Nat
  notes : IO.Ref (List String)

def Sec.new (name : String) : IO Sec := do
  pure { name, checks := ← IO.mkRef 0, bad := ← IO.mkRef 0, notes := ← IO.mkRef [] }

def Sec.ok (s : Sec) (cond : Bool) (note : String) : IO Unit := do
  s.checks.modify (· + 1)
  if !cond then
    s.bad.modify (· + 1)
    s.notes.modify fun l => if l.length < 6 then l ++ [note] else l

def Sec.fail (s : Sec) (note : String) : IO Unit := s.ok false note

def dropS (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)
def takeS (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

def d4Name : D4 → String
  | .NA => "NA" | .P => "P" | .D => "D" | .I => "I"

def need {α : Type} (s : Sec) (what : String) (r : R α) (k : α → IO Unit) : IO Unit :=
  match r with
  | .ok a => k a
  | .error e => s.fail s!"{what}: {e}"

/-! ## 1. values -/

def checkValues (g : Json) : IO Sec := do
  let s ← Sec.new "values"
  let v := g.get! "values"
  s.ok (strList (v.get! "V6") == allV6.map v6Name) "V6"
  for x in allV6 do
    s.ok (((v.get! "phi").get! (v6Name x)).asStr == d4Name (phi4 x)) s!"phi {v6Name x}"
    s.ok (((v.get! "psi").get! (v6Name x)).asStr == v6Name (psi x)) s!"psi {v6Name x}"
    s.ok (((v.get! "swap").get! (v6Name x)).asStr == v6Name (swap x)) s!"swap {v6Name x}"
  for row in (v.get! "and3").asList do
    match t3Of (row.at! 0).asStr, t3Of (row.at! 1).asStr with
    | .ok a, .ok b => s.ok (t3Name (and3 a b) == (row.at! 2).asStr) "and3"
    | _, _ => s.fail "and3 row"
  for row in (v.get! "or3").asList do
    match t3Of (row.at! 0).asStr, t3Of (row.at! 1).asStr with
    | .ok a, .ok b => s.ok (t3Name (or3 a b) == (row.at! 2).asStr) "or3"
    | _, _ => s.fail "or3 row"
  for t in [T3.T, .F, .U] do
    s.ok (((v.get! "not3").get! (t3Name t)).asStr == t3Name (not3 t)) "not3"
  for row in (v.get! "table4_rule").asList do
    let cv : R (Option T3) := match row.at! 1 with
      | .null => pure none
      | c => do pure (some (← t3Of c.asStr))
    match t3Of (row.at! 0).asStr, cv, effOf (row.at! 2).asStr with
    | .ok tv, .ok c, .ok e => s.ok (v6Name (ruleValue tv c e) == (row.at! 3).asStr) "Table 4"
    | _, _, _ => s.fail "Table 4 row"
  for row in (v.get! "table7_policy").asList do
    match t3Of (row.at! 0).asStr, v6Of (row.at! 1).asStr with
    | .ok tv, .ok c => s.ok (v6Name (table7 tv c) == (row.at! 2).asStr) "Tables 6-7"
    | _, _ => s.fail "Table 7 row"
  pure s

/-! ## 2. folds -/

def allSt : List St := Enum.all

def childrenOf (a : Alg) (seq : Json) : R (List ChildInput) :=
  seq.asList.mapM fun x =>
    if a == .OOA then do pure ((← t3Of (x.at! 0).asStr), (← v6Of (x.at! 1).asStr))
    else do pure (T3.T, (← v6Of x.asStr))

/-- The pseudo-code of Appendix C for the family, on the reported decision for the legacy
forms. -/
def appendixC (a : Alg) (xs : List ChildInput) : String :=
  let vs := xs.map (·.2)
  match a with
  | .DO => v6Name (c2 vs)
  | .PO => v6Name (c4 vs)
  | .DUP => v6Name (c6 vs)
  | .PUD => v6Name (c7 vs)
  | .FA => v6Name (c8 vs)
  | .OOA => v6Name (c9 xs)
  | .LDO_R => d4Name (c10r vs)
  | .LPO_R => d4Name (c12r vs)
  | .LDO_P => d4Name (c10p vs)
  | .LPO_P => d4Name (c12p vs)

def isLegacy (a : Alg) : Bool := a == .LDO_R || a == .LPO_R || a == .LDO_P || a == .LPO_P

def checkFolds (g : Json) : IO Sec := do
  let s ← Sec.new "folds"
  let f := g.get! "folds"
  s.ok ((f.asObj.toList.map (·.1)) == allAlgs.map algName) "the ten families"
  for a in allAlgs do
    let row := f.get! (algName a)
    let nm := algName a
    let states := strList (row.get! "states")
    s.ok (sortStrings states == sortStrings ((allSt.filter (carrier a)).map stName)) s!"{nm} states"
    s.ok ((row.get! "unit").asStr == stName (unit a)) s!"{nm} unit"
    s.ok ((row.get! "na_strict").asBool == naStrict a) s!"{nm} na_strict"
    for x in allSt.filter (carrier a) do
      for y in allSt.filter (carrier a) do
        s.ok ((((row.get! "op").get! (stName x)).get! (stName y)).asStr == stName (op a x y))
          s!"{nm} op {stName x} {stName y}"
      s.ok (((row.get! "final").get! (stName x)).asStr == v6Name (final a x)) s!"{nm} final {stName x}"
    s.ok (sortStrings (strList (row.get! "absorbing"))
        == sortStrings ((allSt.filter fun x => carrier a x && absorbing a x).map stName)) s!"{nm} absorbing"
    s.ok (sortStrings (strList (row.get! "ends_document_order_walk"))
        == sortStrings ((allSt.filter fun x => carrier a x && walkAbs a x).map stName)) s!"{nm} walk_abs"
    if a == .OOA then
      for t in (row.get! "gamma_of_target_and_value").asList do
        match t3Of (t.at! 0).asStr, v6Of (t.at! 1).asStr with
        | .ok tv, .ok v => s.ok (stName (gamma a tv v) == (t.at! 2).asStr) "OOA gamma"
        | _, _ => s.fail "OOA gamma row"
    else
      for v in allV6 do
        s.ok (((row.get! "gamma").get! (v6Name v)).asStr == stName (gamma a .T v)) s!"{nm} gamma {v6Name v}"
    for c in (row.get! "combined").asList do
      need s s!"{nm} combined" (childrenOf a (c.at! 0)) fun xs => do
        let want := (c.at! 1).asStr
        s.ok (v6Name (comb a xs) == want) s!"{nm} comb {(c.at! 0).render}"
        -- Lemma 1: the fold is the pseudo-code of Appendix C (decision level for legacy forms)
        s.ok (appendixC a xs == (if isLegacy a then d4Name (phi4 (comb a xs)) else want))
          s!"{nm} Appendix C {(c.at! 0).render}"
  pure s

/-! ## 3. lemma5 -/

def fallibleObs : List ObExpr :=
  [{ advice := false, oid := "p", eff := .P, assigns := [{ aid := "x", kind := .one, text := "", key := 0, mbp := false }] },
   { advice := false, oid := "d", eff := .D, assigns := [{ aid := "x", kind := .one, text := "", key := 0, mbp := false }] }]

/-- LM_p(v) from the family a of v, the static target set and whether an own expression can
fail: the same blocks (`f5Set`, `pairsOf`, `contribOf`) as `CertHier.liftedMask`. -/
def liftedMaskOf (a : Alg) (p : Option Alg) (tvs : List T3) (fallible : Bool) : List St :=
  contribOf p (pairsOf none tvs (f5Set noKnowledge (if fallible then fallibleObs else []) [final a (unit a)]))

def splitOn (s : String) (c : Char) : List String := (s.splitOn (String.singleton c))

def checkLemma5 (g : Json) : IO Sec := do
  let s ← Sec.new "lemma5"
  let l := g.get! "lemma5"
  for a in allAlgs do
    s.ok (((l.get! "final_of_unit").get! (algName a)).asStr == v6Name (final a (unit a))) "final of unit"
    s.ok (((l.get! "na_strict").get! (algName a)).asBool == naStrict a) "na_strict"
  let masks := l.get! "lifted_mask__family|parent|static_target_values|own_expression_can_fail"
  s.ok (masks.asObj.size == 1540) "1540 lifted masks"
  for (key, want) in masks.asObj.toList do
    match splitOn key '|' with
    | [fa, pa, tv, fl] =>
      let parent : R (Option Alg) := if pa == "root" then pure none else do pure (some (← algOf pa))
      match algOf fa, parent, tv.toList.mapM (fun c => t3Of (String.singleton c)) with
      | .ok a, .ok p, .ok tvs =>
        s.ok (sortedStates (liftedMaskOf a p tvs (fl == "1")) == strList want) s!"LM {key}"
      | _, _, _ => s.fail s!"LM key {key}"
    | _ => s.fail s!"LM key {key}"
  -- the trap: three root headers, the zero-page cut
  let trap := l.get! "trap"
  let kid := ((trap.get! "request_attributes_xi").at! 0).asStr
  s.ok ((trap.get! "standard_decision").asStr == v6Name ((Index.build .ii Trap.golden).value Trap.req))
    "trap: standard decision = the mechanised one"
  for (mode, m) in [("naive", Mode.naive), ("i", Mode.i), ("ii", Mode.ii)] do
    let row := (trap.get! "modes").get! mode
    let hdr := row.get! "root_header"
    need s s!"trap {mode}" (do
        let tree ← buildTree [] hdr
        let tbl ← tableOf [kid] (trap.get! "request") (fun _ => true)
        pure (tree, tbl)) fun (tree, tbl) => do
      let cfg : Cfg := { K := knownOf tbl, o := fun _ => false, naive := m == .naive }
      let want := strList (row.get! "V_of_empty_cut")
      s.ok (sortedStates (tree.ix.V cfg) == want) s!"trap {mode}: V of the zero-page cut"
      -- the mechanised counterexample (integers 1, 2, 3 for a, b, c) gives the same sets
      s.ok (sortedStates ((Index.build m Trap.golden).V (Trap.cut (m == .naive))) == want)
        s!"trap {mode}: Lean theorem value"
      -- headers built by the Lean compiler have the same masks
      let lh := (Index.build m Trap.golden).rootHdr
      s.ok (sortedStates lh.mask == strList (hdr.get! "m")) s!"trap {mode}: mask of Index.build"
      s.ok (sortedStates lh.lmask == strList (hdr.getD "lm" (.arr #[]))) s!"trap {mode}: lifted mask of Index.build"
      s.ok (lh.lift.isEmpty == (hdr.get? "lift").isNone) s!"trap {mode}: lifted constraint kept or dropped"
      let manifest := Json.obj #[("root", hdr), ("keys", .arr #[.str kid]), ("xi", .arr #[.int 0])]
      let claim : Cert := { decision := "NA", pages := [], support := [], obMode := none, obligations := [] }
      need s s!"trap {mode} verify" (verify claim manifest (trap.get! "request")) fun (ok, why) => do
        s.ok (ok == (row.get! "checker_accepts_NotApplicable_with_zero_pages").asBool) s!"trap {mode}: verdict"
        s.ok (why == (row.get! "checker_reason").asStr) s!"trap {mode}: reason {why}"
  pure s

/-! ## Shared: stores with cuts (theorem1 of the golden file, theorem4 of the aux file) -/

structure LoadedStore where
  store : Store
  tree : Tree
  keys : List String
  rootSlot : String × String × Hdr

def loadStore (st : Json) : R LoadedStore := do
  let manifest := st.get! "manifest"
  let mut store : Store := []
  for (pid, raw) in (st.get! "pages").asObj.toList do
    let pg ← rawPageOf raw.asStr
    if pg.pid != pid then throw s!"SHA-256 of a page differs from its identifier {pid}"
    store := store ++ [pg]
  let tree ← buildTree store (manifest.get! "root")
  let rootSlot ← hdrOf (manifest.get! "root")
  pure { store, tree, keys := strList (manifest.get! "keys"), rootSlot }

def domainABCZ : List Val := [.str "a", .str "b", .str "c", .str "z"]

mutual
/-- Compare every stored header with the header `mkHdr` computes from the child page. -/
partial def canonPage (s : Sec) (m : Mode) (where_ : String) : Page → IO Unit
  | .rule .. => pure ()
  | .policy _ a _ _ _ _ slots => canonSlots s m where_ a slots
  | .split _ a slots => canonSlots s m where_ a slots
partial def canonSlots (s : Sec) (m : Mode) (where_ : String) (a : Alg) : Slots → IO Unit
  | .nil => pure ()
  | .cons h ch rest => do
    canonHdr s m where_ (some a) h ch
    canonPage s m where_ ch
    canonSlots s m where_ a rest
partial def canonHdr (s : Sec) (m : Mode) (where_ : String) (p : Option Alg) (h : Hdr) (ch : Page) : IO Unit := do
  let c := mkHdr m p ch
  let conKey (l : List Con) : List String :=
    sortStrings (l.map fun x => s!"{x.key}:" ++ ",".intercalate (sortStrings (x.vals.map encVal)))
  s.ok (sortedStates h.mask == sortedStates c.mask) s!"{where_}: static mask"
  s.ok (conKey h.own == conKey c.own) s!"{where_}: own constraints: stored {conKey h.own} computed {conKey c.own} page {ch.pid}"
  s.ok (conKey h.lift == conKey c.lift) s!"{where_}: lifted constraints"
  s.ok (sortedStates h.lmask == sortedStates c.lmask) s!"{where_}: lifted mask"
  s.ok (h.obP == c.obP && h.obD == c.obD) s!"{where_}: hasOb bits"
end

/-- Returns (cuts that are key-read-once and not bag-free, those among them with E(C) ≠ V(C)):
both are 0 unless a two-key atom has exactly one of its keys read. -/
def checkStoreCuts (s : Sec) (canon : Sec) (label : String) (stores : Json) : IO (Nat × Nat) := do
  let sameOcc ← IO.mkRef (0 : Nat)
  let kroNotBf ← IO.mkRef (0 : Nat)
  let kroInexact ← IO.mkRef (0 : Nat)
  let mut si := 0
  for st in stores.asList do
    si := si + 1
    need s s!"{label} store {si}" (loadStore st) fun ls => do
      s.ok true s!"{label} store {si}: every page hashes to its identifier"
      -- the Lean header compiler against the stored headers (mode (ii))
      canonHdr canon .ii s!"{label} store {si}" none ls.tree.ix.rootHdr ls.tree.ix.root
      canonPage canon .ii s!"{label} store {si}" ls.tree.ix.root
      canon.ok (obWFPage ls.tree.ix.root) s!"{label} store {si}: rule-combining vertices over rules, FA ordered"
      let mut ci := 0
      for cut in (st.get! "cuts").asList do
        ci := ci + 1
        let tag := s!"{label} store {si} cut {ci}"
        let readKeys := strList (cut.get! "read_keys")
        let opened := strList (cut.get! "opened")
        need s tag (do
            let full ← tableOf ls.keys (cut.get! "request") (fun _ => true)
            let part ← tableOf ls.keys (cut.get! "request") (fun k => readKeys.contains k)
            pure (full, part)) fun (full, part) => do
          let o := ls.tree.marking opened
          let cfg : Cfg := { K := knownOf part, o, naive := false }
          let v := sortedStates (ls.tree.ix.V cfg)
          let wantV := strList (cut.get! "V")
          let std := v6Name (ls.tree.ix.value (reqOf full))
          s.ok (v == wantV) s!"{tag}: V(C)"
          s.ok (std == (cut.get! "standard_value").asStr) s!"{tag}: standard value"
          let isKnown : Nat → Bool := fun k => (part.getD k none).isSome
          let ex := exactSet ls.store ls.tree ls.rootSlot opened (full.map fun b => b.getD []) isKnown domainABCZ
          let wantE := strList (cut.get! "E")
          s.ok (ex.status == (cut.get! "E_status").asStr) s!"{tag}: status of the enumeration"
          s.ok (ex.values == wantE) s!"{tag}: E(C)"
          -- Theorem 1 on the vector: standard value ∈ E(C) ⊆ V(C)
          s.ok (ex.values.contains std) s!"{tag}: standard value in E(C)"
          s.ok (ex.values.all v.contains) s!"{tag}: E(C) within V(C)"
          -- Definition 3 of the Lean proof against the occurrences of the reference
          let (contained, same) := occsAgree ls.tree.ix cfg ex.occ
          s.ok contained s!"{tag}: occurrences of the Lean proof within those of Definition 3"
          if same then sameOcc.modify (· + 1)
          let bf := bagFree ex.occ domainABCZ
          s.ok (bf == (cut.get! "bag_free").asBool) s!"{tag}: bag_free"
          s.ok (keyReadOnce ex.occ == (cut.get! "key_read_once").asBool) s!"{tag}: key_read_once"
          -- Theorem 4 on the vector: a bag-free cut has E(C) = V(C)
          if bf then s.ok (ex.values == v) s!"{tag}: bag-free cut with E(C) ≠ V(C)"
          -- key-read-once implies bag-free, unless a two-key atom has one key read and one
          -- unread (U5b: then (B1) fails, and E(C) may be smaller than V(C))
          let halfRead := ex.occ.any fun (_, l) => l.any fun o => match o with
            | .atom a => a.kind == .anyOfAny && (isKnown a.k0 || isKnown a.k1)
            | _ => false
          if keyReadOnce ex.occ then
            if !halfRead then s.ok bf s!"{tag}: key-read-once without a half-read pair, but not bag-free"
            if !bf then
              s.ok halfRead s!"{tag}: key-read-once and not bag-free without a half-read pair"
              kroNotBf.modify (· + 1)
              if ex.values != v then kroInexact.modify (· + 1)
  let n ← sameOcc.get
  s.notes.modify fun l => l ++ [s!"cuts whose Lean occurrence list equals that of the reference: {n}"]
  let a ← kroNotBf.get
  let b ← kroInexact.get
  if a > 0 then
    s.notes.modify fun l => l ++ [s!"key-read-once cuts that are not bag-free (a two-key atom with one key read): {a}, of which E(C) ≠ V(C): {b}"]
  pure (a, b)

/-! ## 4. proposition6 -/

def checkProp6 (g aux : Json) : IO Sec := do
  let s ← Sec.new "proposition6"
  let p := g.get! "proposition6"
  for x in allV6 do
    s.ok (((p.get! "kappa_P").get! (v6Name x)).asStr == v6Name (kappaP x)) "kappa_P"
    s.ok (((p.get! "kappa_D").get! (v6Name x)).asStr == v6Name (kappaD x)) "kappa_D"
  for row in (p.get! "iam_cedar__statements_to_decision").asList do
    need s "iam row" ((row.at! 0).asList.mapM fun x => v6Of x.asStr) fun stmts => do
      let want := (row.at! 1).asStr
      s.ok (v6Name (comb .DUP [(.T, comb .DO (stmts.map fun x => (T3.T, x)))]) == want) "IAM / Cedar = DUP[DO[..]]"
      s.ok (v6Name (iamDecide stmts) == want) "IAM decision procedure"
  for (alg, a) in [("PO", Alg.PO), ("DUP", Alg.DUP)] do
    let gr := (p.get! "counterexample_item2").get! alg
    let ar := (aux.get! "prop6_cex").get! alg
    need s s!"counterexample {alg}" (loadStore ar) fun ls => do
      let readKeys := strList (gr.get! "read_keys")
      need s s!"counterexample {alg}" (do
          let full ← tableOf ls.keys (gr.get! "request") (fun _ => true)
          let part ← tableOf ls.keys (gr.get! "request") (fun k => readKeys.contains k)
          pure (full, part)) fun (full, part) => do
        let cfg : Cfg := { K := knownOf part, o := fun _ => true, naive := false }
        let want := strList (gr.get! "V")
        s.ok (sortedStates (ls.tree.ix.V cfg) == want) s!"counterexample {alg}: V on the compiled pages"
        s.ok (v6Name (ls.tree.ix.value (reqOf full)) == (gr.get! "standard_value_on_the_request").asStr)
          s!"counterexample {alg}: standard value"
        -- the mechanised counterexample (CertHier.CollapseCex) gives the same set
        s.ok (sortedStates ((Index.build .ii (CollapseCex.tree a)).V CollapseCex.cut) == want)
          s!"counterexample {alg}: Lean theorem value"
        s.ok (v6Name ((Index.build .ii (CollapseCex.tree a)).value CollapseCex.req)
          == (gr.get! "standard_value_on_the_request").asStr) s!"counterexample {alg}: Lean standard value"
  pure s

/-! ## 6. theorem7 -/

def checkTheorem7 (g aux : Json) : IO Sec := do
  let s ← Sec.new "theorem7"
  let cases := g.get! "theorem7"
  for (nm, c) in cases.asObj.toList do
    need s s!"case {nm}" (loadStore ((aux.get! "theorem7_stores").get! nm)) fun ls => do
      let mut ri := 0
      for row in (c.get! "rows").asList do
        ri := ri + 1
        let tag := s!"{nm} row {ri}"
        need s tag (tableOf ls.keys (row.get! "request") (fun _ => true)) fun full => do
          let ρ := reqOf full
          let std := ls.tree.ix.value ρ
          s.ok (v6Name std == (row.get! "standard").asStr) s!"{tag}: standard decision"
          let cfg : Cfg := { K := knownOf full, o := fun _ => true, naive := false }
          s.ok (sortedStates (ls.tree.ix.V cfg) == [v6Name std]) s!"{tag}: V of the full cut"
          for (mn, μ) in [("first", ObMode.first), ("fc", ObMode.fc), ("all", ObMode.all)] do
            let want := instsOfJson (row.get! mn)
            match effOfName (v6Name std) with
            | none => s.ok want.isEmpty s!"{tag} {mn}: no obligations without Permit / Deny"
            | some d =>
              -- Definition 5 in Lean against the tree-level reference of U1
              s.ok (sortInsts (ls.tree.ix.root.W ρ μ d) == want) s!"{tag} {mn}: W (Definition 5)"
              -- the checker procedure on the full cut, U1 form and rule L
              for l in [false, true] do
                match ls.tree.ix.obligations l μ d cfg with
                | none => s.fail s!"{tag} {mn}: the procedure fails on the full cut (rule L = {l})"
                | some obs => s.ok (sortInsts obs == want) s!"{tag} {mn}: Ob procedure (rule L = {l})"
                -- WIRE v2.1 changes nothing on a compiled store: page test passes, same walk
                s.ok (ls.tree.ix.obligations20 l μ d cfg == ls.tree.ix.obligations l μ d cfg)
                  s!"{tag} {mn}: walk of v2.0 = walk of v2.1 (rule L = {l})"
              s.ok (ls.tree.ix.pageCheck21 cfg) s!"{tag} {mn}: page test of v2.1"
              s.ok (sortInsts (ls.tree.ix.root.W20 ρ μ d) == want) s!"{tag} {mn}: W of v2.0 = W of v2.1"
  pure s

/-! ## 7. certificates -/

def replaceFirst (s pat rep : String) : String :=
  match s.splitOn pat with
  | [] => s
  | [_] => s
  | first :: rest => first ++ rep ++ pat.intercalate rest

def swapName (d : String) : String := if d == "P" then "D" else if d == "D" then "P" else "P"

def forge (c : Cert) (change : String) : Option Cert :=
  match change with
  | "decision flipped" => some { c with decision := swapName c.decision }
  | "spurious obligation added" => some { c with obligations := c.obligations ++ [("O", "zz-forged", [])] }
  | "obligations stripped" => some { c with obligations := [] }
  | "decision-only against a pinned manifest" => some { c with obMode := none, obligations := [] }
  | "other witness semantics claimed" =>
      some { c with obMode := some (if c.obMode != some "all" then "all" else "first") }
  | "deepest page withheld" => some { c with pages := c.pages.dropLast }
  | "last page tampered" =>
      match c.pages.reverse with
      | last :: before => some { c with pages := before.reverse ++ [replaceFirst last "\"salt\":\"" "\"salt\":\"0"] }
      | [] => none
  | _ => none

def checkCertificates (g : Json) : IO Sec := do
  let s ← Sec.new "certificates"
  let mut i := 0
  for e in (g.get! "certificates").asList do
    i := i + 1
    let tag := s!"certificate {i} ({(e.get! "case").asStr}, {(e.get! "mode").asStr})"
    let cert := certOfJson (e.get! "certificate")
    let manifest := e.get! "manifest"
    let view := e.get! "request_view"
    need s tag (verify cert manifest view) fun (ok, why) => do
      s.ok (ok == (e.get! "accepted").asBool) s!"{tag}: honest certificate ({why})"
    -- rule L accepts what the U1 test accepts
    need s tag (verify cert manifest view (ruleL := true)) fun (ok, why) => do
      s.ok ok s!"{tag}: honest certificate under rule L ({why})"
    for f in (e.get! "forged").asList do
      let change := (f.get! "change").asStr
      match forge cert change with
      | none => s.fail s!"{tag}: unknown forgery {change}"
      | some c2 =>
        need s s!"{tag}: {change}" (verify c2 manifest view) fun (ok, why) => do
          s.ok (ok == (f.get! "accepted").asBool) s!"{tag}: {change}: verdict"
          s.ok (why == (f.get! "reason").asStr) s!"{tag}: {change}: reason '{why}'"
  pure s

/-! ## Aux: rule L -/

def checkRuleL (aux : Json) : IO Sec := do
  let s ← Sec.new "rule_L"
  let rl := aux.get! "rule_l"
  let mut randomStores : Array LoadedStore := #[]
  for st in (rl.get! "stores").asList do
    match loadStore st with
    | .ok ls => randomStores := randomStores.push ls
    | .error e => s.fail s!"rule L store: {e}"
  let mut caseStores : List (String × LoadedStore) := []
  for (nm, st) in (aux.get! "theorem7_stores").asObj.toList do
    match loadStore st with
    | .ok ls => caseStores := caseStores ++ [(nm, ls)]
    | .error e => s.fail s!"case store {nm}: {e}"
  let mut i := 0
  let differ ← IO.mkRef (0 : Nat)
  for r in (rl.get! "records").asList do
    i := i + 1
    let tag := s!"rule L record {i}"
    let ls? : Option LoadedStore := match r.get! "store" with
      | .int k => randomStores[k.toNat]?
      | .str ref => (caseStores.find? (·.1 == dropS ref 5)).map (·.2)
      | _ => none
    match ls?, effOfName (r.get! "decision").asStr, modeOf (r.get! "mode").asStr with
    | some ls, some d, some μ =>
      let readKeys := strList (r.get! "read_keys")
      need s tag (do
          let full ← tableOf ls.keys (r.get! "request") (fun _ => true)
          let part ← tableOf ls.keys (r.get! "request") (fun k => readKeys.contains k)
          pure (full, part)) fun (full, part) => do
        let cfg : Cfg := { K := knownOf part, o := ls.tree.marking (strList (r.get! "opened")), naive := false }
        s.ok (sortedStates (ls.tree.ix.V cfg) == [(r.get! "decision").asStr]) s!"{tag}: V(C) = decision"
        let u1 := (ls.tree.ix.obligations false μ d cfg).map sortInsts
        let l := (ls.tree.ix.obligations true μ d cfg).map sortInsts
        let want (j : Json) : Option (List InstT) := if j.isNull then none else some (instsOfJson j)
        s.ok (u1 == want (r.get! "u1")) s!"{tag}: U1 obligation test"
        s.ok (l == want (r.get! "rule_l")) s!"{tag}: rule L"
        -- WIRE v2.1 changes nothing on a compiled store: page test passes, same walk
        s.ok (ls.tree.ix.pageCheck21 cfg) s!"{tag}: page test of v2.1"
        s.ok ((ls.tree.ix.obligations20 false μ d cfg).map sortInsts == u1 &&
            (ls.tree.ix.obligations20 true μ d cfg).map sortInsts == l) s!"{tag}: walk of v2.0 = walk of v2.1"
        if u1.isNone && l.isSome then differ.modify (· + 1)
        -- Theorem 7': rule L accepts whatever the U1 test accepts, with the same result
        if u1.isSome then s.ok (l == u1) s!"{tag}: rule L differs from an accepted U1 answer"
        -- Theorems 7 and 7' on the vector: an accepted answer is W_μ on the request itself
        let w := sortInsts (ls.tree.ix.root.W (reqOf full) μ d)
        if let some x := u1 then s.ok (x == w) s!"{tag}: U1 answer is not W_μ"
        if let some x := l then s.ok (x == w) s!"{tag}: rule L answer is not W_μ"
    | _, _, _ => s.fail s!"{tag}: bad record"
  let nd ← differ.get
  s.ok (nd > 0) "some cut is settled by rule L and not by the U1 test"
  s.notes.modify fun n => n ++ [s!"cuts settled by rule L only: {nd}"]
  pure s

/-! ## Aux: closure bags -/

def tokOf (t : String) : Tok Char :=
  if t.startsWith "=" then .exact (t.toList.drop 1) else .pre (t.toList.drop 1)

def tokName : Tok Char → String
  | .exact x => "=" ++ String.ofList x
  | .pre p => "^" ++ String.ofList p

def tokMatchesB (t : Tok Char) (x : List Char) : Bool :=
  match t with
  | .exact y => y == x
  | .pre p => p.isPrefixOf x

def checkClosure (aux : Json) : IO Sec := do
  let s ← Sec.new "closure_bag"
  let c := aux.get! "closure"
  let mut i := 0
  for v in (c.get! "px").asList do
    i := i + 1
    let x := (v.get! "x").asStr.toList
    let bag := pxBag x
    s.ok (sortStrings (bag.map tokName) == sortStrings (strList (v.get! "bag"))) s!"px {i}: bag"
    let pats := (strList (v.get! "patterns")).map tokOf
    let m := pats.any fun t => tokMatchesB t x
    let meets := bag.any fun y => pats.contains y
    s.ok (m == (v.get! "some_pattern_matches").asBool) s!"px {i}: some pattern matches"
    s.ok (m == meets) s!"px {i}: Lemma U2.1 (match iff the bag meets the pattern set)"
    let coarse := (strList (v.get! "coarse_patterns")).map tokOf
    let mc := bag.any fun y => coarse.contains y
    s.ok (mc == (v.get! "some_coarse_pattern_matches").asBool) s!"px {i}: coarse patterns"
    s.ok (!m || mc) s!"px {i}: coarsening lost a match"
  i := 0
  for v in (c.get! "ancestors").asList do
    i := i + 1
    let parents : String → List String := fun e => strList ((v.get! "parents").getD e (.arr #[]))
    let bag := ancBag parents (v.get! "depth_bound").asNat (v.get! "x").asStr
    s.ok (sortStrings (dedup bag) == sortStrings (strList (v.get! "ancestors"))) s!"ancestors {i}: bag"
    let groups := strList (v.get! "groups")
    s.ok ((bag.any fun y => groups.contains y) == (v.get! "in_some_group").asBool) s!"ancestors {i}: in some group"
  pure s

/-! ## Aux: tier law -/

/-- A strategy that replays a script of batches. -/
def scripted : Strategy Nat Nat (List (List Nat)) :=
  { next := fun s => s.head?, absorb := fun s _ => s.tail }

/-- A decimal as millionths (rounded down), e.g. "3.14" ↦ 3140000. -/
def micro (j : Json) : Option Int :=
  match j with
  | .int i => some (i * 1000000)
  | .flt raw =>
    match raw.splitOn "." with
    | [a, b] =>
      let neg := a.startsWith "-"
      let ip := (if neg then dropS a 1 else a)
      if ip.all Char.isDigit && b.all Char.isDigit && !ip.isEmpty then
        let frac := takeS (b ++ "000000") 6
        let v : Int := Int.ofNat (ip.toNat! * 1000000 + frac.toNat!)
        some (if neg then -v else v)
      else none
    | _ => none
  | _ => none

def checkTier (aux : Json) (u4 : Option Json) : IO Sec := do
  let s ← Sec.new "tier_law"
  let mut i := 0
  for v in (aux.get! "tier").asList do
    i := i + 1
    let level := (v.get! "level").asList.map Json.asNat
    let depth : Nat → Nat := fun id => level.getD id 0
    let batches := (v.get! "batches").asList.map fun b => b.asList.map Json.asNat
    let rts := (v.get! "round_trips_by_L").asList.map Json.asNat
    let prof := (v.get! "profile").asList.map Json.asNat
    let trace := runTrace scripted id (batches.length + 1) batches
    s.ok (trace == batches) s!"tier {i}: trace of the cache-free run"
    let mut l := 0
    for want in rts do
      let r := runTier scripted depth id id l (batches.length + 1) batches
      s.ok (r.1 == batches) s!"tier {i} L={l}: the batches do not depend on L"
      s.ok (r.2 == want) s!"tier {i} L={l}: round trips of the run"
      s.ok (countGe depth l trace == want) s!"tier {i} L={l}: tier law"
      s.ok (profile depth l trace == prof.getD l 0) s!"tier {i} L={l}: profile"
      s.ok (countGe depth l trace == countGe depth (l + 1) trace + profile depth l trace)
        s!"tier {i} L={l}: rt(L) - rt(L+1) = profile(L)"
      l := l + 1
  -- the measured means of U4: rt(L) − rt(L+1) = profile(L) up to the rounding of the file
  match u4 with
  | none => pure ()
  | some j =>
    for (store, st) in j.asObj.toList do
      for strat in ["S1H", "S2"] do
        let rts := (st.get! "by_L").asList.map fun b => micro (b.get! (strat ++ "_round_trips"))
        let prof := (((st.get! "tier_identity").get! "batch_level_profile").get! strat).asList.map micro
        let mut l := 0
        for p in prof do
          match rts.getD l none, rts.getD (l + 1) none, p with
          | some a, some b, some q =>
            let diff := a - b - q
            s.ok (diff.natAbs ≤ 200) s!"U4 {store} {strat} L={l}: rt(L) - rt(L+1) - profile(L) = {diff} millionths"
          | _, _, _ => s.fail s!"U4 {store} {strat} L={l}: unreadable number"
          l := l + 1
  pure s

def secJson (s : Sec) : IO Json := do
  pure (.obj #[("name", .str s.name), ("checks", .int (← s.checks.get)), ("mismatches", .int (← s.bad.get)),
    ("notes", .arr ((← s.notes.get).map Json.str).toArray)])

/-! ## U5b: the four-way check -/

/-- Verdict lines of the certificates of the case file under WIRE v2.1 and v2.0, and the
(B1) Pair vectors: V(C), E(C) by enumeration, the bag-free test with its pair branch. -/
def fourWay (casesPath outPath : String) : IO UInt32 := do
  let text ← IO.FS.readFile casesPath
  match Json.parse text with
  | .error e => IO.println s!"case file: {e}"; return 2
  | .ok j =>
    let mut l21 : Array Json := #[]
    let mut l20 : Array Json := #[]
    for c in (j.get! "cases").asList do
      let cert := certOfJson (c.get! "certificate")
      let manifest := c.get! "manifest"
      let view := c.get! "view"
      let ruleL := (c.getD "rule_l" (.bool false)).asBool
      l21 := l21.push (.str (verdictLine true cert manifest view ruleL))
      l20 := l20.push (.str (verdictLine false cert manifest view ruleL))
    let pair ← Sec.new "theorem4_pair_B1"
    let canon ← Sec.new "header_compiler_pair"
    let (kro, kroBad) ← checkStoreCuts pair canon "pair" (j.getD "pair_stores" (.arr #[]))
    let bad := (← pair.bad.get) + (← canon.bad.get)
    let out := Json.obj #[("tool", .str "u5_golden_check fourway"), ("lean", .str Lean.versionString),
      ("cases_sha256", .str (sha256Hex text)), ("lines_v21", .arr l21), ("lines_v20", .arr l20),
      ("pair", ← secJson pair), ("pair_headers", ← secJson canon),
      ("pair_key_read_once_not_bag_free", .int kro), ("pair_key_read_once_not_bag_free_inexact", .int kroBad)]
    IO.FS.writeFile outPath (out.render ++ "\n")
    IO.println s!"fourway: {l21.size} certificates; pair vectors: {← pair.checks.get} checks, {← pair.bad.get} mismatches; headers: {← canon.checks.get} checks, {← canon.bad.get} mismatches"
    for n in (← pair.notes.get) do IO.println s!"   {n}"
    for n in (← canon.notes.get) do IO.println s!"   {n}"
    IO.println (if bad == 0 then "U5B_FOURWAY_LEAN PASS" else "U5B_FOURWAY_LEAN FAIL")
    return (if bad == 0 then 0 else 1)

/-! ## U5c: reductions, tree programme, padding, RFC 9162 trees, epochs -/

def hexNib (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0

def hexBytes (s : String) : List Nat :=
  let rec go : List Char → List Nat
    | a :: b :: rest => (hexNib a * 16 + hexNib b) :: go rest
    | _ => []
  go s.toList

def bytesHex (l : List Nat) : String := hexOfBytes (ByteArray.mk (l.map (·.toUInt8)).toArray)

/-- SHA-256 as the hash function of `CertHier.EpochCrypto`. -/
def shaH : CertHier.Hash := fun l => (sha256 (ByteArray.mk (l.map (·.toUInt8)).toArray)).toList.map (·.toNat)

def asgOfBits (bits : List Bool) : Nat → Bool := fun k => bits.getD k false

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap fun b => [b ++ [false], b ++ [true]]

def sortedNames (l : List V6) : List String := sortStrings (dedup (l.map v6Name))

def litOfJson (j : Json) : Lit := { var := (j.at! 0).asNat, pos := (j.at! 1).asBool }

def checkCnf (vec : Json) : IO Sec := do
  let s ← Sec.new "theorem3a_cnf"
  let mut i := 0
  for row in (vec.get! "cnf").asList do
    i := i + 1
    let φ : CNF := (row.get! "clauses").asList.map fun cl => cl.asList.map litOfJson
    let n := (row.get! "n").asNat
    let sat := (row.get! "sat").asBool
    let worlds := (allBits n).map fun b => worldOf (asgOfBits b)
    -- the Lean satisfiability agrees with the brute force of U1
    s.ok (((allBits n).any fun b => φ.holds (asgOfBits b)) == sat) s!"cnf {i}: satisfiable"
    -- condition form: E(C) by the values of the worlds, V(C) by the abstract evaluation
    let eC := sortedNames (worlds.map (cnfIndex φ).value)
    s.ok (eC == strList ((row.get! "condition").get! "E")) s!"cnf {i}: E(C), condition form {eC}"
    s.ok ((eC == ["D"]) == !sat) s!"cnf {i}: Theorem 3(a), condition form"
    let vC := sortedStates ((cnfIndex φ).V (Cfg.allOpen noKnowledge))
    s.ok (vC == strList ((row.get! "condition").get! "V")) s!"cnf {i}: V(C), condition form {vC}"
    -- tree form
    let eT := sortedNames (worlds.map (cnfTreeIndex φ).value)
    s.ok (eT == strList ((row.get! "tree").get! "E")) s!"cnf {i}: E(C), tree form {eT}"
    let vT := sortedStates ((cnfTreeIndex φ).V (Cfg.allOpen noKnowledge))
    s.ok (vT == strList ((row.get! "tree").get! "V")) s!"cnf {i}: V(C), tree form {vT}"
    if φ.all (fun cl => !cl.isEmpty) then
      s.ok ((eT == ["D"]) == !sat) s!"cnf {i}: Theorem 3(a), tree form"
    else
      -- the boundary condition: an empty clause breaks the tree form (and only the tree form)
      s.ok (!sat && eT != ["D"]) s!"cnf {i}: an empty clause, tree form"
  pure s

def knowSet (S : List Nat) (b : Bag) : Known := fun k => if S.contains k then some b else none

def subsetsOf : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (subsetsOf xs).flatMap fun s => [s, x :: s]

def checkVc (vec : Json) : IO Sec := do
  let s ← Sec.new "theorem3b_vc"
  let mut i := 0
  for row in (vec.get! "vc").asList do
    i := i + 1
    let n := (row.get! "n").asNat
    let edges := (row.get! "edges").asList.map fun e => ((e.at! 0).asNat, (e.at! 1).asNat)
    let G : Graph := { n, edges }
    let ix := vcIndex G
    s.ok (v6Name (ix.value vcReq) == (row.get! "decision").asStr) s!"vc {i}: decision of the request"
    -- MIN-CERT by the tree programme over every key set
    let mut best : Option Nat := none
    for S in subsetsOf (List.range n) do
      match optPages ix (knowSet S [zVal]) .P with
      | some k =>
        let c := S.length + k
        best := some (match best with | some b => min b c | none => c)
      | none => pure ()
    let opt := (row.get! "opt").asNat
    let tau := (row.get! "tau").asNat
    s.ok (best == some opt) s!"vc {i}: optimum {best} vs {opt}"
    s.ok (best == some (edges.length + 1 + tau)) s!"vc {i}: Theorem 3(b), optimum = m + 1 + tau"
    s.ok (optPages ix (knowSet (List.range n) [zVal]) .P == some (row.get! "index_pages").asNat) s!"vc {i}: index pages"
  pure s

def qlitOf (j : Json) : QLit :=
  if (j.at! 0).asStr == "x" then .x (j.at! 1).asNat (j.at! 2).asBool else .y (j.at! 1).asNat (j.at! 2).asBool

def bagClasses : List Bag := [[], [tVal], [cVal], [tVal, cVal]]

/-- Every assignment of the four classes of bags to the listed keys. -/
def worldsOver (base : Req) : List Key → List Req
  | [] => [base]
  | k :: ks => (worldsOver base ks).flatMap fun ρ => bagClasses.map fun b => fun q => if q == k then b else ρ q

def checkQsat (vec : Json) : IO Sec := do
  let s ← Sec.new "theorem3bstar_qsat"
  let mut i := 0
  for row in (vec.get! "qsat").asList do
    i := i + 1
    let n := (row.get! "n").asNat
    let m := (row.get! "m").asNat
    let terms := (row.get! "terms").asList.map fun t => t.asList.map qlitOf
    let Φ : QBF2 := { n, m, terms }
    let xs := allBits n
    let ys := allBits m
    let witness := xs.find? fun xb => ys.all fun yb => Φ.psi (asgOfBits xb) (asgOfBits yb)
    let truth := witness.isSome
    s.ok (truth == (row.get! "truth").asBool) s!"qsat {i}: truth"
    if (row.get! "gadget").asBool then
      -- the reduction of U1, run by brute force on its side: a cut of n + 2 elements with E(C) = {P}
      s.ok ((row.get! "semantic_total").isNull == !truth) s!"qsat {i}: Theorem 3(b*) on the reference"
      let tm? := terms.find? fun t => t.all fun l => match l with
        | .y j true => !t.contains (.y j false)
        | _ => true
      match tm? with
      | none => s.fail s!"qsat {i}: no consistent term"
      | some tm =>
        let r := Φ.req tm
        s.ok (v6Name ((qIndex Φ).value r) == (row.get! "decision").asStr) s!"qsat {i}: decision of the request"
        match witness with
        | none => pure ()
        | some xb =>
          -- the certificate of the proof: the policy page, the Permit rule, one key of every pair
          let readK := (List.range n).map fun j => if asgOfBits xb j then Φ.pK j else Φ.nK j
          let L : List CutElem := [.page 0, .page 1] ++ readK.map CutElem.key
          let c := cutOf r [] L
          let unread := ((List.range n).map fun j => if asgOfBits xb j then Φ.nK j else Φ.pK j) ++
            (List.range m).map Φ.qK
          let mut allP := true
          for ρ in worldsOver r unread do
            for x in (qIndex Φ).V (c.withReq ρ) do
              if x != .v .P then allP := false
          s.ok allP s!"qsat {i}: E(C) = \{P} on the certificate of n + 2 elements"
          s.ok (L.length == n + 2) s!"qsat {i}: certificate size"
    else
      s.ok (!truth) s!"qsat {i}: no consistent term and yet true"
  pure s

def checkDp (vec : Json) : IO Sec := do
  let s ← Sec.new "theorem3c_dp"
  let mut si := 0
  for st in (vec.get! "dp").asList do
    si := si + 1
    need s s!"dp store {si}" (loadStore st) fun ls => do
      let ix := ls.tree.ix
      let pidsNodup := (Page.pids ix.root).length == (dedup (Page.pids ix.root)).length
      s.ok pidsNodup s!"dp store {si}: distinct page numbers"
      let mut ci := 0
      for cs in (st.get! "cases").asList do
        ci := ci + 1
        let readKeys := strList (cs.get! "read_keys")
        need s s!"dp store {si} case {ci}" (do
            let part ← tableOf ls.keys (cs.get! "request") (fun k => readKeys.contains k)
            let full ← tableOf ls.keys (cs.get! "request") (fun _ => true)
            pure (part, full)) fun (part, full) => do
          let best (K : Known) : Option (Nat × V6) :=
            allV6.foldl (fun acc d => match optPages ix K d, acc with
              | some k, none => some (k, d)
              | some k, some (k', d') => if k < k' then some (k, d) else some (k', d')
              | none, acc => acc) none
          let got := best (knownOf part)
          let want := cs.get! "min_pages"
          match got with
          | none => s.ok want.isNull s!"dp store {si} case {ci}: none vs {want.render}"
          | some (k, d) =>
            s.ok (!want.isNull && want.asNat == k) s!"dp store {si} case {ci}: {k} pages vs {want.render}"
            s.ok (v6Name d == (cs.get! "decision").asStr) s!"dp store {si} case {ci}: decision"
          -- Proposition 9: lb_idx is the optimum with every key read
          let lb := best (knownOf full)
          let wantLb := cs.get! "lb_idx"
          s.ok ((lb.map (·.1)) == (if wantLb.isNull then none else some wantLb.asNat)) s!"dp store {si} case {ci}: lb_idx"
          match lb, got with
          | some (l, _), some (k, _) => s.ok (l ≤ k) s!"dp store {si} case {ci}: Proposition 9, |O| ≥ lb_idx"
          | _, _ => pure ()
  pure s

def verifyInclB (m n : Nat) (lh : List Nat) (path : List (List Nat)) (root : List Nat) : Bool :=
  m < n && rootFrom shaH m n lh path == some root

def verifyConsB (m n : Nat) (old new : List Nat) (proof : List (List Nat)) : Bool :=
  0 < m && m ≤ n && consRec shaH m n true old proof == some (old, new)

def checkMerkle (vec : Json) : IO Sec := do
  let s ← Sec.new "merkle_rfc9162"
  let mut ti := 0
  for row in (vec.get! "merkle").asList do
    ti := ti + 1
    let leaves := (row.get! "leaf_hashes").asList.map fun h => hexBytes h.asStr
    let data := (row.get! "data").asList.map fun d => hexBytes d.asStr
    let n := leaves.length
    s.ok (data.map (fun d => shaH (leafIn d)) == leaves) s!"tree {ti}: leaf hashes (domain byte 0x00)"
    let root := mth shaH leaves
    s.ok (bytesHex root == (row.get! "root").asStr) s!"tree {ti}: MTH"
    for inc in (row.get! "inclusion").asList do
      let m := (inc.get! "m").asNat
      let path := inclPath shaH m leaves
      s.ok (path.map bytesHex == strList (inc.get! "path")) s!"tree {ti} m={m}: PATH"
      s.ok (verifyInclB m n (leaves.getD m []) path root == (inc.get! "verifies").asBool) s!"tree {ti} m={m}: inclusion verdict"
    for cs in (row.get! "consistency").asList do
      let m := (cs.get! "m").asNat
      let proof := consProof shaH m leaves
      s.ok (proof.map bytesHex == strList (cs.get! "proof")) s!"tree {ti} m={m}: PROOF"
      let old := hexBytes (cs.get! "old_root").asStr
      s.ok (bytesHex (mth shaH (leaves.take m)) == (cs.get! "old_root").asStr) s!"tree {ti} m={m}: old root"
      s.ok (verifyConsB m n old root proof == (cs.get! "verifies").asBool) s!"tree {ti} m={m}: consistency verdict"
    for mu in (row.get! "mutants").asList do
      let kind := (mu.get! "kind").asStr
      let m := (mu.get! "m").asNat
      if kind == "consistency" then
        let proof := (mu.get! "proof").asList.map fun h => hexBytes h.asStr
        let old := hexBytes (mu.get! "old_root").asStr
        s.ok (verifyConsB m n old root proof == (mu.get! "verifies").asBool) s!"tree {ti} m={m}: mutated consistency proof"
      else
        let path := (mu.get! "path").asList.map fun h => hexBytes h.asStr
        let claimed := (mu.getD "claimed" (.int m)).asNat
        s.ok (verifyInclB claimed n (leaves.getD m []) path root == (mu.get! "verifies").asBool)
          s!"tree {ti} m={m}: mutated inclusion proof ({kind})"
  pure s

def checkPadding (vec : Json) : IO Sec := do
  let s ← Sec.new "theorem2_padding"
  let pad := vec.get! "padding"
  let hdr := (pad.get! "header_bytes").asNat
  for row in (pad.get! "rows").asList do
    let x := (row.get! "s").asNat
    s.ok (padCount 2 x == (row.get! "pow2").asNat) s!"s={x}: power-of-two rule of U3"
    s.ok (padCount 2 x == (row.get! "pow2_int").asNat) s!"s={x}: integer form"
    s.ok (frameLen 2 hdr 4096 x == (row.get! "frame_bytes_bmax_4096").asNat) s!"s={x}: frame length"
    if x ≤ 512 then s.ok ((padSupport 2 9).contains (padCount 2 x)) s!"s={x}: support of 10 values"
    if 1 ≤ x then s.ok (x ≤ padCount 2 x && padCount 2 x ≤ 2 * x - 1) s!"s={x}: Corollary 4"
  -- Corollary 3: the emission instant within the step
  for tc in [0, 1, 7, 50, 99, 100] do
    s.ok (pacedEmit 100 1000 tc == 1100) s!"paced emission at t_comp = {tc}"
  pure s

def trieLeafH (v : List Nat) : List Nat := shaH (keyIn v)
def trieNodeH (hs : List (List Nat)) : List Nat := shaH (1 :: hs.flatten)

def checkTrie (vec : Json) : IO Sec := do
  let s ← Sec.new "epoch_trie"
  let mut ti := 0
  for row in (vec.get! "trie").asList do
    ti := ti + 1
    let k := (row.get! "k").asNat
    let depth := (row.get! "depth").asNat
    let events : List (Event (List Nat)) := (row.get! "events").asList.map fun e =>
      ((e.at! 0).asList.map Json.asNat, (e.at! 1).asList.map Json.asNat)
    let st0 : List Nat → List Nat := fun _ => []
    let mut finals : List String := []
    for (per, sch) in (row.get! "schedules").asObj.toList do
      let p := (String.toNat? per).getD 1
      let rec chunks (fuel : Nat) (l : List (Event (List Nat))) : List (List (Event (List Nat))) :=
        match fuel with
        | 0 => []
        | fuel + 1 => if l.isEmpty then [] else l.take p :: chunks fuel (l.drop p)
      let batches := chunks (events.length + 1) events
      let roots := strList (sch.get! "roots")
      let dirtyW := (sch.get! "dirty").asList.map Json.asNat
      s.ok (batches.length == roots.length) s!"stream {ti} schedule {per}: number of epochs"
      let mut state : (List Nat → List Nat) × (Nat → List Nat → List Nat) := (st0, trieHash trieLeafH trieNodeH k st0)
      let mut j := 0
      for b in batches do
        state := maintainStep trieLeafH trieNodeH k state b
        let full := trieHash trieLeafH trieNodeH k state.1 depth []
        s.ok (bytesHex (state.2 depth []) == bytesHex full) s!"stream {ti} schedule {per} epoch {j}: incremental = full rebuild"
        s.ok (bytesHex full == roots.getD j "") s!"stream {ti} schedule {per} epoch {j}: root of the reference"
        let dn := (dedup (dirtyNodes (b.map (·.1)))).length
        s.ok (dn == dirtyW.getD j 0) s!"stream {ti} schedule {per} epoch {j}: dirty nodes"
        s.ok (dn ≤ b.length * depth + 1) s!"stream {ti} schedule {per} epoch {j}: dirty region ≤ Δ·D + 1"
        j := j + 1
      finals := finals ++ [bytesHex (trieHash trieLeafH trieNodeH k state.1 depth [])]
    s.ok (finals.all (· == finals.headD "")) s!"stream {ti}: the same root for every epoch schedule"
  pure s

def runU5c (vecPath outPath : String) : IO UInt32 := do
  let text ← IO.FS.readFile vecPath
  match Json.parse text with
  | .error e => IO.println s!"vector file: {e}"; return 2
  | .ok vec =>
    let secs := [← checkCnf vec, ← checkVc vec, ← checkQsat vec, ← checkDp vec, ← checkMerkle vec,
      ← checkPadding vec, ← checkTrie vec]
    let mut total := 0
    let mut bad := 0
    let mut js : Array Json := #[]
    for s in secs do
      let c ← s.checks.get
      let b ← s.bad.get
      total := total + c
      bad := bad + b
      js := js.push (← secJson s)
      IO.println s!"{s.name}: {c} checks, {b} mismatches"
      for n in (← s.notes.get) do IO.println s!"   {n}"
    let out := Json.obj #[("tool", .str "u5_golden_check u5c"), ("lean", .str Lean.versionString),
      ("vectors_sha256", .str (sha256Hex text)), ("sections", .arr js), ("total_checks", .int total),
      ("total_mismatches", .int bad)]
    IO.FS.writeFile outPath (out.render ++ "\n")
    IO.println s!"TOTAL {total} checks, {bad} mismatches"
    IO.println (if bad == 0 then "U5C_CHECK PASS" else "U5C_CHECK FAIL")
    return (if bad == 0 then 0 else 1)

/-! ## Main -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fourway", casesPath, outPath] => fourWay casesPath outPath
  | ["u5c", vecPath, outPath] => runU5c vecPath outPath
  | goldenPath :: auxPath :: outPath :: rest =>
    let gText ← IO.FS.readFile goldenPath
    let aText ← IO.FS.readFile auxPath
    match Json.parse gText, Json.parse aText with
    | .ok g, .ok aux =>
      let u4 ← match rest with
        | p :: _ => do
          match Json.parse (← IO.FS.readFile p) with
          | .ok j => pure (some j)
          | .error _ => pure none
        | [] => pure none
      let t1 ← Sec.new "theorem1"
      let canon ← Sec.new "header_compiler"
      let _ ← checkStoreCuts t1 canon "theorem1" (g.get! "theorem1")
      let t4 ← Sec.new "theorem4_bag_free"
      let _ ← checkStoreCuts t4 canon "theorem4" (aux.get! "theorem4")
      let secs := [← checkValues g, ← checkFolds g, ← checkLemma5 g, ← checkProp6 g aux, t1,
        ← checkTheorem7 g aux, ← checkCertificates g, t4, canon, ← checkRuleL aux, ← checkClosure aux,
        ← checkTier aux u4]
      let mut total := 0
      let mut bad := 0
      let mut js : Array Json := #[]
      for s in secs do
        let c ← s.checks.get
        let b ← s.bad.get
        total := total + c
        bad := bad + b
        js := js.push (← secJson s)
        IO.println s!"{s.name}: {c} checks, {b} mismatches"
        for n in (← s.notes.get) do IO.println s!"   {n}"
      let out := Json.obj #[("tool", .str "u5_golden_check"), ("lean", .str Lean.versionString),
        ("golden", .str goldenPath), ("golden_sha256", .str (sha256Hex gText)),
        ("aux_sha256", .str (sha256Hex aText)),
        ("sections", .arr js), ("total_checks", .int total), ("total_mismatches", .int bad)]
      IO.FS.writeFile outPath (out.render ++ "\n")
      IO.println s!"TOTAL {total} checks, {bad} mismatches"
      IO.println (if bad == 0 then "U5_GOLDEN_CHECK PASS" else "U5_GOLDEN_CHECK FAIL")
      return (if bad == 0 then 0 else 1)
    | .error e, _ => IO.println s!"golden file: {e}"; return 2
    | _, .error e => IO.println s!"aux file: {e}"; return 2
  | _ =>
    IO.println "usage: u5_golden_check <u1_golden_vectors.json> <u5_aux_vectors.json> <out.json> [tiers_offline.json]"
    return 2
