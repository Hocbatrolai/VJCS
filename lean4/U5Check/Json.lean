/-
  U5Check.Json — a small recursive-descent JSON reader and writer (Init only).
  It reads `u1_golden_vectors.json` and the auxiliary vector file, and writes the result
  file of `u5_golden_check`.  Integers are kept exact; a number with a fraction or an
  exponent is kept as its text.
-/

namespace U5Check

inductive Json
  | null
  | bool (b : Bool)
  | int (i : Int)
  | flt (raw : String)
  | str (s : String)
  | arr (a : Array Json)
  | obj (kv : Array (String × Json))
  deriving Inhabited

namespace Json

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\r' || c == '\t'

partial def skipWs (s : Array Char) (i : Nat) : Nat :=
  if h : i < s.size then (if isWs s[i] then skipWs s (i + 1) else i) else i

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hex4 (s : Array Char) (i : Nat) : Option Nat := do
  if i + 4 > s.size then none
  let a ← hexVal s[i]!
  let b ← hexVal s[i + 1]!
  let c ← hexVal s[i + 2]!
  let d ← hexVal s[i + 3]!
  pure (((a * 16 + b) * 16 + c) * 16 + d)

/-- Parse a string literal; `i` is just after the opening quote. -/
partial def parseStr (s : Array Char) (i : Nat) (acc : String) : Except String (String × Nat) :=
  if h : i < s.size then
    let c := s[i]
    if c == '"' then .ok (acc, i + 1)
    else if c == '\\' then
      if h2 : i + 1 < s.size then
        let e := s[i + 1]
        if e == 'n' then parseStr s (i + 2) (acc.push '\n')
        else if e == 't' then parseStr s (i + 2) (acc.push '\t')
        else if e == 'r' then parseStr s (i + 2) (acc.push '\r')
        else if e == 'b' then parseStr s (i + 2) (acc.push (Char.ofNat 8))
        else if e == 'f' then parseStr s (i + 2) (acc.push (Char.ofNat 12))
        else if e == 'u' then
          match hex4 s (i + 2) with
          | none => .error "bad \\u escape"
          | some hi =>
            if 0xD800 ≤ hi ∧ hi < 0xDC00 then
              if i + 7 < s.size ∧ s[i + 6]! == '\\' ∧ s[i + 7]! == 'u' then
                match hex4 s (i + 8) with
                | some lo =>
                  if 0xDC00 ≤ lo ∧ lo < 0xE000 then
                    parseStr s (i + 12) (acc.push (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))))
                  else .error "bad low surrogate"
                | none => .error "bad \\u escape"
              else .error "lone surrogate"
            else parseStr s (i + 6) (acc.push (Char.ofNat hi))
        else parseStr s (i + 2) (acc.push e)
      else .error "unterminated escape"
    else parseStr s (i + 1) (acc.push c)
  else .error "unterminated string"

partial def scanNum (s : Array Char) (i : Nat) : Nat :=
  if h : i < s.size then
    let c := s[i]
    if c.isDigit || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E' then scanNum s (i + 1) else i
  else i

def strOfSlice (s : Array Char) (i j : Nat) : String := Id.run do
  let mut out := ""
  for k in [i:j] do
    out := out.push s[k]!
  return out

def intOfString (t : String) : Option Int :=
  let cs := t.toList
  let (neg, ds) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  if ds.isEmpty || !(ds.all Char.isDigit) then none
  else
    let n := ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
    some (if neg then -(Int.ofNat n) else Int.ofNat n)

mutual
partial def parseVal (s : Array Char) (i0 : Nat) : Except String (Json × Nat) :=
  let i := skipWs s i0
  if h : i < s.size then
    let c := s[i]
    if c == '{' then parseObj s (skipWs s (i + 1)) #[]
    else if c == '[' then parseArr s (skipWs s (i + 1)) #[]
    else if c == '"' then
      match parseStr s (i + 1) "" with
      | .ok (t, j) => .ok (.str t, j)
      | .error e => .error e
    else if c == 't' then .ok (.bool true, i + 4)
    else if c == 'f' then .ok (.bool false, i + 5)
    else if c == 'n' then .ok (.null, i + 4)
    else
      let j := scanNum s i
      if j == i then .error s!"unexpected character at {i}"
      else
        let t := strOfSlice s i j
        match intOfString t with
        | some n => .ok (.int n, j)
        | none => .ok (.flt t, j)
  else .error "unexpected end of input"

partial def parseArr (s : Array Char) (i : Nat) (acc : Array Json) : Except String (Json × Nat) :=
  if h : i < s.size then
    if s[i] == ']' then .ok (.arr acc, i + 1)
    else
      match parseVal s i with
      | .error e => .error e
      | .ok (v, j) =>
        let j := skipWs s j
        if h2 : j < s.size then
          if s[j] == ',' then parseArr s (skipWs s (j + 1)) (acc.push v)
          else if s[j] == ']' then .ok (.arr (acc.push v), j + 1)
          else .error s!"expected , or ] at {j}"
        else .error "unterminated array"
  else .error "unterminated array"

partial def parseObj (s : Array Char) (i : Nat) (acc : Array (String × Json)) : Except String (Json × Nat) :=
  if h : i < s.size then
    if s[i] == '}' then .ok (.obj acc, i + 1)
    else if s[i] == '"' then
      match parseStr s (i + 1) "" with
      | .error e => .error e
      | .ok (k, j) =>
        let j := skipWs s j
        if h2 : j < s.size then
          if s[j] == ':' then
            match parseVal s (j + 1) with
            | .error e => .error e
            | .ok (v, j2) =>
              let j2 := skipWs s j2
              if h3 : j2 < s.size then
                if s[j2] == ',' then parseObj s (skipWs s (j2 + 1)) (acc.push (k, v))
                else if s[j2] == '}' then .ok (.obj (acc.push (k, v)), j2 + 1)
                else .error s!"expected , or } at {j2}"
              else .error "unterminated object"
          else .error s!"expected : at {j}"
        else .error "unterminated object"
    else .error s!"expected a key at {i}"
  else .error "unterminated object"
end

def parse (text : String) : Except String Json :=
  let s := text.toList.toArray
  match parseVal s 0 with
  | .ok (v, _) => .ok v
  | .error e => .error e

/-! ### Accessors -/

def get? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kv => (kv.find? (·.1 == k)).map (·.2)
  | _ => none

def getD (j : Json) (k : String) (d : Json) : Json := (j.get? k).getD d
def get! (j : Json) (k : String) : Json := (j.get? k).getD .null

def asArr (j : Json) : Array Json :=
  match j with
  | .arr a => a
  | _ => #[]

def asList (j : Json) : List Json := j.asArr.toList

def asObj (j : Json) : Array (String × Json) :=
  match j with
  | .obj kv => kv
  | _ => #[]

def asStr (j : Json) : String :=
  match j with
  | .str s => s
  | _ => ""

def asInt (j : Json) : Int :=
  match j with
  | .int i => i
  | .bool b => if b then 1 else 0
  | _ => 0

def asNat (j : Json) : Nat := j.asInt.toNat

def asBool (j : Json) : Bool :=
  match j with
  | .bool b => b
  | .int i => i != 0
  | _ => false

def isNull (j : Json) : Bool :=
  match j with
  | .null => true
  | _ => false

def at! (j : Json) (i : Nat) : Json := j.asArr.getD i .null

/-! ### Writer (compact; strings escaped as JSON requires, non-ASCII kept) -/

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

def hex4Str (n : Nat) : String :=
  (((("".push (hexDigit ((n / 4096) % 16))).push (hexDigit ((n / 256) % 16))).push
    (hexDigit ((n / 16) % 16))).push (hexDigit (n % 16)))

/-- A JSON string literal as Python's `json.dumps` writes it.  With `ascii`, non-ASCII
characters are written as \uXXXX escapes (surrogate pairs above the BMP). -/
def quote (s : String) (ascii : Bool := false) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else if c.toNat == 8 then out := out ++ "\\b"
    else if c.toNat == 12 then out := out ++ "\\f"
    else if c.toNat < 32 then out := out ++ "\\u" ++ hex4Str c.toNat
    else if ascii && c.toNat > 126 then
      if c.toNat < 0x10000 then out := out ++ "\\u" ++ hex4Str c.toNat
      else
        let v := c.toNat - 0x10000
        out := out ++ "\\u" ++ hex4Str (0xD800 + v / 0x400) ++ "\\u" ++ hex4Str (0xDC00 + v % 0x400)
    else out := out.push c
  return out.push '"'

partial def render (j : Json) : String :=
  match j with
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int i => toString i
  | .flt r => r
  | .str s => quote s
  | .arr a => "[" ++ ",".intercalate (a.toList.map render) ++ "]"
  | .obj kv => "{" ++ ",".intercalate (kv.toList.map fun (k, v) => quote k ++ ":" ++ render v) ++ "}"

end Json

end U5Check
