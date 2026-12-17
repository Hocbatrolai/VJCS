# Wire format v2 — certificates, manifests, epoch bundles (U3)

Normative for `src/u3_wire.py` + `src/u3_ref.py` (Python reference), `src/java/StandaloneVerifier.java`
and `src/rust/verifier.rs`. The three implementations must print the same verdict line for the same
input; `run_u31_build_and_crosscheck.py` checks that on honest and adversarial inputs.

The semantics of a certificate is that of U1 (`u1_algebra.verify`, Theorems 1 and 7, Lemma 5 fix (ii));
v2 fixes the bytes, adds what U1 left abstract (signature, transparency evidence, key table, the
request view) and one optional sharpening of the obligation test (rule L).

## 1. Primitives

| Name | Encoding |
|---|---|
| `u8` | one byte |
| `uv` | unsigned LEB128, at most 9 bytes, value < 2^63, **minimal** (the last byte of a multi-byte `uv` is not 0) |
| `bytes` | `uv n`, then `n` bytes |
| `str` | `bytes` holding well-formed UTF-8 (Unicode Table 3-7: no overlong form, no surrogate) |
| `h32` | 32 raw bytes |
| index | a `uv` not above 2^31 − 1 (key indices, counts of keys) |

A decoder rejects trailing bytes, unknown tags, flag bits that are not defined, and a count that
cannot fit in the bytes that remain. Strings are compared as byte strings; byte order equals code
point order.

## 2. Hash domains

Every SHA-256 input starts with one domain byte:

| Byte | Object |
|---|---|
| `0x00` | leaf of the transparency log (RFC 9162): the manifest bytes |
| `0x01` | interior node of an RFC 9162 tree (log and key table) |
| `0x02` | policy page: `page id = SHA-256(0x02 ‖ page)` |
| `0x03` | leaf of the key-table tree: one encoded key entry |

The publisher signs `"u3/manifest/v2\n" ‖ manifest` with Ed25519.

## 3. Values, formulas

`Value`: `0x01 str` · `0x02 u8` (boolean, 0 or 1) · `0x03 uv` (integer, zig-zag, |v| < 2^62) ·
`0x05` + ten ASCII bytes `YYYY-MM-DD` (a valid Gregorian date, year ≥ 1). Tag `0x04` (double) is
reserved: no data set of the paper uses it.

Equality: boolean and integer compare as integers (U1 inherits this from Python); otherwise equal
tags and equal payloads. Ordering: integer/boolean numerically, string and date by bytes; any other
pair is ill-typed and the certificate is refused (`R_ILLTYPED`).

`Formula`: `0x00` true · `0x01 Atom` · `0x02 Formula` (not) · `0x03 uv n, n × Formula` (and) ·
`0x04 uv n, n × Formula` (or); nesting depth at most 64. Kleene connectives; a conjunction stops at
the first part whose value set is {F}, a disjunction at {T} (the order of evaluation is part of the
format because an ill-typed atom that is never reached does not refuse the certificate).

`Atom`: `u8 kind` (0 match, 1 cmp1, 2 is_in, 3 member, 4 any_of_any, 5 bool1) · `u8 fn` · `uv n,
n × Value` (constants) · `u8 nk` (2 for any_of_any, else 1) · `nk × index` (keys) · `u8 mbp` (bit i:
MustBePresent of key i) · `u8 cf` (constant first). `fn`: 0 none; 1–8 the equality functions; 9
`string-equal-ignore-case` — **refused in v2.0** (Unicode case mapping is not the same function in
Python, Java and Rust); 10–25 `{integer, double, date, string} × {>, <, ≥, ≤}`. Kinds 0, 1, 4 need
`fn ≠ 0`; kinds 0, 1, 2 need at least one constant. Evaluation is that of `u1_algebra.Atom.eval`.

## 4. Slot headers and pages

States (bit positions of a 16-bit mask, big-endian): `NA, P, D, IP, ID, IDP` (0–5), the
only-one-applicable states `N, E` (6, 7) and `1:NA … 1:IDP` (8–13).

`Slot`: `h32 child` · `u8 kind` (0 rule, 1 policy, 2 split) · `mask` · `u8 hasOb` (bit 0 Permit, bit 1
Deny) · `ConList own` · `ConList lift` · `mask lm` **iff `lift` is not empty**.
`ConList`: `uv n, n × (index key, uv m, m × Value)`.

`Page`: `"P2"` · `u8 kind` · 16 bytes salt · `u8 flags` (1 target, 2 condition, 4 ordered, 8
rule-combining) · rule: `u8 effect` (1 Permit, 2 Deny); policy / split: `u8 algorithm` (0 DO, 1 PO,
2 FA, 3 OOA, 4 DUP, 5 PUD, 6 LDO_R, 7 LPO_R, 8 LDO_P, 9 LPO_P) · rule / policy: `[target] [condition]`,
then `uv n, n × ObExpr` · policy / split: `uv n, n × Slot`.
`ObExpr`: `u8` (`'O'` or `'A'`) · `str id` · `u8 effect` · `uv m, m × (str attribute id, u8 xk, …)` with
`xk = 0`: `str` constant; `1`: designator `index key, u8 mustBePresent`; `2`: one-and-only `index key, u8`.

Flag rules: a rule page has no `ordered` / `rule-combining` bit, a policy page no condition, a split
page no flag at all. The masks of the slots of a page (and their lifted masks) must lie in the state
space of the page's algorithm: V6 for DO, PO, FA, DUP, PUD; the OOA states for OOA; the chain of each
legacy algorithm. The root slot of a manifest is not a split slot and its masks lie in V6.

## 5. Key entries and the request view

A verifier is given the **raw request** and derives every bag itself:

`RawRequest`: `"CHR2"` · `uv n, n × (str name, uv m, m × Value)` (names strictly ascending) ·
`uv e, e × (str entity, uv p, p × str parent)` (entities strictly ascending; the slice of the Cedar
hierarchy above the request's entities).

`KeyEntry` (`u8` tag first):

| Tag | Entry | Bag |
|---|---|---|
| 0 | RAW `str name` | the values of `name` (XACML attributes under their key identifier, `vtime`, Cedar leaf predicates `cl:<text>`) |
| 1 | PX `str base, u8 fold` | for each value x (a string; ASCII-lowered if `fold`): `=x` and `^p` for every prefix p of x that ends on a character boundary, the empty prefix included |
| 2 | HPX `str base` | the same closure over `h(x)~x`, h = first six hexadecimal digits of SHA-256(x) (x a string, or an integer in decimal) |
| 3 | GLOB `str base, u8 fold, Pattern` | `{'1' if the value matches else '0'}` over the values, sorted, no repetition; empty if the base has no value |
| 4 | ELEM `u8 op, str base, uv n, n × operand` | op 0 Any: `['1']` if the base has a value, else `[]`; otherwise as GLOB with "some operand matches" |
| 5, 6, 7 | CID / CTYPE / ANC `u8 var` (0 principal, 1 action, 2 resource) | the entity identifier; its type (the text before the first `::"`); the identifiers of the entity and of all its ancestors, sorted |
| 8 | UNSUP `str` | none: a certificate that needs this bag is refused (`R_UNSUPPORTED`) |

`Pattern`: `uv n, n × token`; token `0x00 str text, u8 wild` (if `wild`, `*` is any run and `?` any one
character) or `0x01 str key, u8 d [, str default]` (the single value of raw attribute `key`; the default
if the attribute is absent and a default is given; otherwise the pattern matches nothing).
ELEM operands: op 1 StringEquals, 2 StringEqualsIgnoreCase, 3 StringLike: a `Pattern` (whole-string
match); op 4 ARN: `uv 6, 6 × Pattern` against the value split at its first five colons; op 5 Bool: `str`
(ASCII-lowered value is `true` or `false` and equals the ASCII-lowered operand); op 6–10 Numeric
`=, <, ≤, >, ≥`: `str`, both sides must match `[+-]?(digits[.digits]|.digits)([eE][+-]?digits)?` and are
compared as IEEE doubles (correctly rounded).

Case folding is ASCII only. A fold over a string with a non-ASCII byte refuses the certificate
(`R_UNSUPPORTED`): fail closed instead of three different Unicode tables. IAM `Date*` and `IpAddress`
are carried as UNSUP in v2.0 (no packaged store uses them).

Cedar leaf predicates are RAW inputs: the enforcement point evaluates them with its Cedar evaluator
(checked against `cedar` 4.15.0 in U3.0); the verifier checks everything above the leaves.

## 6. Manifest, bundle, trust anchors

`Manifest`: `"CHM2"` · `str store` · `uv epoch` · `uv recorded_at` (seconds; the transaction-time axis) ·
`u8 k` (≥ 2) · `u8 header mode` (1 = (i), 2 = (ii); 0, the naive rule, is refused) · `u8 ob_mode`
(0 unpinned, 1 first, 2 all, 3 fc) · `u8 flags` · `uv token cap` (information) · `Slot root` · `index nkeys` ·
key table · request attributes · `[bytes root page]`.

| Flag | Meaning |
|---|---|
| 1 `S1D` | the S1H bit: provers open the root page before reading the keys of its header |
| 2 `RI` | root_inline: the manifest carries the root page; it is opened for every certificate and must not be repeated in one |
| 4 `OBL` | the obligation test uses rule L (section 8) |
| 8 `KM` | Merkle key table |

Key table without `KM`: `nkeys × KeyEntry`, then `uv n, n × index` (the request attributes ξ, strictly
ascending). With `KM`: `h32 keys_root` (RFC 9162 tree over the entries, leaf domain `0x03`; the table is
append-only, so two epochs can be linked by a consistency proof), then `uv n, n × (index, KeyEntry)`.

`Bundle`: `"CHB2"` · `bytes manifest` · 64 bytes signature · `u8 t` · if `t = 1`: `bytes checkpoint` ·
`uv leaf index` · `u8 n, n × h32` (inclusion proof) · `u8 c` · if `c = 1`: `uv old size` · `u8 n, n × h32`
(consistency proof).

`Trust`: `"CHT2"` · 32 bytes publisher key · `u8 t` · if `t = 1`: `str origin` · 32 bytes log key ·
`u8 threshold` · `u8 n, n × (str witness name, 32 bytes key)`.

Checking a bundle, in this order: decode (`R_BUNDLE_PARSE`); Ed25519 signature (`R_SIG`); decode the
manifest, and with `RI` check `SHA-256(0x02 ‖ root page) = root.child` (`R_MANIFEST`); if the trust
anchors name a log: evidence present (`R_TRANSPARENCY_MISSING`); the checkpoint is a C2SP
tlog-checkpoint note with exactly three text lines, for that origin, with an Ed25519 log signature
(type `0x01`) (`R_CHECKPOINT`); at least `threshold` distinct trusted witnesses have a valid
`cosignature/v1` (type `0x04`, 8-byte timestamp, extension lines refused) (`R_WITNESS`); the manifest
is the leaf at `leaf index` (`R_INCLUSION`, RFC 9162 §2.1.3.2); if the enforcement point holds a
pinned checkpoint, the bundle proves consistency from exactly that size (`R_CONSISTENCY`, §2.1.4.2).
Signature lines of unknown keys are ignored; two lines with the same name and key id refuse the note.
A line of a trusted witness whose signature does not verify is not counted and does not by itself
refuse the note: the rule is a threshold of valid cosignatures, so one faulty or tampered witness
line cannot block an epoch that `threshold` other witnesses vouch for. (Go's `note.Open` is stricter
here and refuses a note with a bad signature of a known key; a deployment may add that check.)

**Ed25519, one rule** (so that two enforcement points never disagree): key and `R` are canonical
encodings of curve points (y < p; x = 0 with the sign bit set is refused), S < L, and
`[S]B = R + [k]A` holds as an equation of group elements (no cofactor).

## 7. Certificates

`Cert`: `"CHC2"` · `u8 decision` (0–5) · `u8 ob_mode` · `uv n, n × Ob` · `uv n, n × bytes page` ·
`uv n, n × Support`.
`Ob`: `u8` (`'O'`/`'A'`) · `str id` · `uv m, m × (str attribute id, str text)`. A decision-only certificate
(`ob_mode = 0`) carries no `Ob`.
`Support`: `index key` (strictly ascending) · `u8 flags` · if bit 0: `KeyEntry`, `u8 n, n × h32` (inclusion
proof of the entry at position `key` in the key table) · if bit 1: `uv m, m × Value` (a bag the prover
claims).

Checking a certificate against a verified epoch and a raw request, in this order:

1. decode the request (`R_REQUEST`) and the certificate (`R_PARSE`);
2. a manifest that pins `ob_mode` refuses any other value (`R_OBMODE`);
3. page ids strictly ascending, none equal to an inline root (`R_PAGE_ORDER`); every page decodes
   (`R_PAGE_PARSE`); every page is reachable from the signed root through disclosed pages
   (`R_UNLINKED`); a disclosed child has the kind its header states, and a split child the algorithm
   of its parent (`R_KIND`);
4. support keys: index below `nkeys`; with `KM`, a key outside ξ carries its entry and a valid proof
   (`R_KEY`, `R_KEYPROOF`); without, it carries none;
5. the bag of every support key and of every key of ξ is derived from the raw request
   (`R_UNSUPPORTED`); a claimed bag must equal it as a multiset (`R_BAG`) — **a bag is never trusted**;
6. `V(C)` (U1: own constraint violated → unit of the parent's fold; sealed, lifted constraint violated →
   lifted mask; sealed → mask; opened → fold of the children, rule F5) must be `{decision}` (`R_VALUE`);
7. with `ob_mode ≠ 0`: a decision other than Permit / Deny carries no obligation (`R_OB_CLAIM`); the cut
   fixes the obligation multiset under that semantics (`R_OB_OPEN`) and it equals the claim, sorted by
   (kind, id, pairs) (`R_OB_DIFF`).

Verdict line: `0 <decision> <first 16 hex digits of SHA-256(encoded obligation list)>`, or the reason code.

## 8. Rule L (flag `OBL`)

In the document-order walk of Theorem 7, at a unit that cannot contribute for the decision d but
whose abstract value may or may not end the walk, U1 asks for refinement. Rule L first scans the
later units in order: a unit that can contribute keeps the U1 behaviour; a unit that surely ends
the walk, or the end of the list, fixes the outcome without refinement (soundness: `src/u3_obl.py`).
No header field is added. A certificate built with rule L is refused under a manifest without the flag.

## 9. Reason codes

`0 OK · 1 R_PARSE · 2 R_OBMODE · 3 R_PAGE_PARSE · 4 R_PAGE_ORDER · 5 R_UNLINKED · 6 R_KIND · 7 R_KEY ·
8 R_KEYPROOF · 9 R_UNSUPPORTED · 10 R_BAG · 11 R_ILLTYPED · 12 R_VALUE · 13 R_OB_CLAIM · 14 R_OB_OPEN ·
15 R_OB_DIFF · 16 R_REQUEST · 20 R_BUNDLE_PARSE · 21 R_SIG · 22 R_MANIFEST · 23 R_TRANSPARENCY_MISSING ·
24 R_CHECKPOINT · 25 R_WITNESS · 26 R_INCLUSION · 27 R_CONSISTENCY · 28 R_NO_EPOCH · 29 R_TRUST`

## 10. Test streams

A stream is a sequence of records `u32 length (big-endian), u8 kind, parts as bytes`:
`T` trust · `P` pin (`size` as decimal text, `root`) or no part to clear · `B` bundle (verdict; installs
the epoch when accepted) · `C` certificate, request · `F` bundle, certificate, request from scratch ·
`S` Ed25519 key, message, signature (prints 1 or 0).
`java -cp <classes> StandaloneVerifier stream f` and `verifier stream f` print one line per `B`, `C`, `F`, `S`.

## 11. Padded transport profile (outside the verifier)

Padding is a property of the transport, not of the certificate; a verifier never sees it. The profile
measured in U3 (A1): a request travels as `bytes(request)` followed by zeros up to `2048 × 2^j` bytes,
the smallest such size that holds it; a one-shot response travels as `bytes(certificate)` followed by
zeros up to `P × B_max + 64` bytes, where `P` is the number of pages of the certificate rounded up to
a power of two and `B_max` is the largest page of the epoch. **Every header of a padded message has a
fixed width.** A decimal field of varying length (a duration, a page count) puts what it prints back
into the size channel: with such headers the number of distinct padded sizes roughly doubled in the
measurement. Pacing (the response leaves a fixed time after the request arrived) hides the proving
time, not the transfer time of the size bucket.

## 12. What v2.0 does not cover

Doubles; `string-equal-ignore-case`; IAM `Date*` / `IpAddress`; case folding beyond ASCII; freshness of
the cosignature timestamp (a verifier has no clock in its trusted base; an enforcement point may
compare it with its own); revocation of witness keys.
