# WIRE v2.1 — delta to `03_u3_systems/WIRE_SPEC.md` (v2.0)

**Status.** Proposed by milestone U5b; `WIRE_SPEC.md` itself is read-only here and is not
changed. Milestone U6 decides whether the two rules below enter the normative text.
**Byte format.** Unchanged: every v2.0 store, manifest and certificate whose
first-applicable pages carry the `ordered` flag is a v2.1 object, bit for bit.

## Why

In v2.0 the obligation walk of a policy vertex has a stop under the witness semantics `all`
only when the page carries the `ordered` flag (value 4 in the page flags, §4). The compiler of
U1 always sets the flag on a first-applicable page, but the format does not force it. The
fold of first-applicable is not commutative: the header of a sealed split page gives the
state of its *first* applicable member and hides a later member of another value. Without
the stop, the walk skips such a page although it holds a child of value `d` with an
obligation for `d`. On a five-rule store (Deny + obligation, Permit, Deny + obligation,
Permit, Deny + obligation; fan-out 2) the Python, Java and Rust verifiers of v2.0 all accept
a certificate whose obligation list is neither what the policy prescribes nor what the page
as written prescribes (`results/u5b_four_way.json`, section `fa_exploit`; Lean theorem
`CertHier.theorem7_v20_needs_ordered_FA`).

## The two rules

**Rule 2.1-a (page test; add to §4, flag rules).** A policy page whose algorithm is
first-applicable MUST have the `ordered` bit set. A verifier rejects a page that violates
this as a page that does not decode: reason `R_PAGE_PARSE` (3) for a page of a certificate,
`R_MANIFEST` (22) for a root page inlined in the manifest.

**Rule 2.1-b (walk; replace the definition of `first` in §7, obligation test).**

    first := (semantics ≠ all) ∨ page.ordered ∨ (page.algorithm = first-applicable)

A first-applicable vertex is walked in document order with a stop under every semantics,
whatever its flag says. Deny-overrides, permit-overrides, the two `unless` algorithms,
only-one-applicable and the four legacy algorithms are not affected (the Lean proof uses
document order for first-applicable only).

Either rule alone is sufficient for soundness (Lean: `theorem7_v21` for 2.1-b,
`theorem7_v21_page_test` for 2.1-a); together they are defence in depth. Where 2.1-a passes,
2.1-b changes no result (`Index.obligations20_eq`); on a store whose first-applicable pages
carry the flag nothing changes at all (`v21_no_regression`).

## Implementations

| Language | File | Change against v2.0 |
|---|---|---|
| Java | `StandaloneVerifier.java` | one test in `decPage`, one disjunct in the walk |
| Rust | `verifier.rs` | one test in `dec_page`, one disjunct in the walk |
| Python | `u3_ref_v21.py` | `dec_page21`, classes `Cut21` / `CutL21` (the walk of U1 / rule L, one line changed) |
| Lean 4 | `lean/CertHier/Obligations.lean`, `WireV21.lean` | `Page.faCheck`, `kindOf`, `obProc`; proofs |

The three source files are generated from the v2.0 sources by `src/u5b_make_v21.py`; the
complete difference is `V21_PATCH.diff`, the hashes are in `v21_manifest.json`.
