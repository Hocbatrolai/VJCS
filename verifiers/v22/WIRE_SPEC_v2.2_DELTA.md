# WIRE v2.2 — delta to WIRE v2.1 (`05_u5_lean_core/v21_verifiers/WIRE_SPEC_v2.1_DELTA.md`)

**Status.** Introduced by milestone U7 (phase 7A). `03_u3_systems/WIRE_SPEC.md` (v2.0) and the v2.1 delta are
read-only and unchanged; this file is the normative difference. **Byte format of pages, manifests, bundles and
certificates: unchanged.** Only the trust anchors gain an optional tail, and two checks and two reason codes are added.

## Why

Theorem 6 of the manuscript (Lean `CertHier.no_split_view`, `CertHier.pep_agreement`) needs two hypotheses that no
verifier of v2.0 or v2.1 checked (U5c, finding K):

1. both enforcement points look for the manifest of an epoch at the leaf that the epoch fixes (positional binding);
2. the witness threshold `t` satisfies `|trusted| + f < 2t`, where `f` bounds the corrupt trusted witnesses and the
   trusted witnesses are counted as distinct witnesses (Lean: a quorum is a `Nodup` list of witness identities).

Without (1), a publisher key that signs two manifests of epoch 7 and logs both, at leaves 7 and 8 of one log under a
checkpoint cosigned by three of three witnesses, makes every verifier of v2.0 / v2.1 accept both. Without (2), one
corrupt witness that cosigns two branches of a forked log splits the view under a 2-of-3 threshold. And because the
verifiers of v2.0 count distinct `(name, key)` entries, one witness key listed under two names meets a threshold of two
by itself (U7 measured this: v2.0 and v2.1 accept such a bundle).

## Trust anchors (§6 of WIRE_SPEC.md)

`Trust`: `"CHT2"` · 32 bytes publisher key · `u8 t` · if `t = 1`: `str origin` · 32 bytes log key · `u8 threshold` ·
`u8 n, n × (str witness name, 32 bytes key)` · **v2.2, optional:** `uv epoch0` · `u8 max_faulty`.

Without the tail, `epoch0 = 0` and `max_faulty = 0`. The tail is allowed only when a log is named. A v2.0 or v2.1
verifier refuses anchors with the tail (trailing bytes, `R_TRUST`): the upgrade fails closed.

## The two rules

**Rule 2.2-a (quorum; on the anchors, right after they decode).** The trusted witnesses are the distinct
`(name, key)` entries of the anchors (an entry listed twice counts once, as in v2.0). If two of them share a key, or
if `|trusted| + max_faulty >= 2 · threshold`, the anchors are refused with **`R_QUORUM` (31)** before the bundle is
read. With three trusted witnesses and threshold two this tolerates `max_faulty = 0` only; tolerating `f` corrupt
witnesses needs `threshold > (|trusted| + f) / 2`.

**Rule 2.2-b (position; Profile T).** After the witness threshold (`R_WITNESS`) and before the inclusion proof
(`R_INCLUSION`): the manifest of epoch `e` must be the leaf `e − epoch0` of the log; `e < epoch0` or a leaf index other
than `e − epoch0` is refused with **`R_POSITION` (30)**. A publisher therefore logs exactly one manifest per epoch, in
epoch order, in a log of its own (leaf `i` holds epoch `epoch0 + i`).

Order of the bundle checks in v2.2 (identical in the three languages, checked by `audit/a2`):
`R_TRUST → R_QUORUM → R_BUNDLE_PARSE → R_SIG → R_MANIFEST → R_TRANSPARENCY_MISSING → R_CHECKPOINT → R_WITNESS →
R_POSITION → R_INCLUSION → R_CONSISTENCY`.

## What the rules give, and what they do not

- With both rules and at most `max_faulty` corrupt trusted witnesses, two enforcement points that hold the same anchors
  never accept different manifests of one epoch (`no_split_view`), and therefore certify the same decision and the
  same obligations for one request (`pep_agreement`).
- The rules make the **first manifest logged at the epoch's leaf** the only acceptable one; they do not decide whether
  that manifest is the "right" one. A publisher that equivocates leaves a second manifest of the epoch in the log,
  visible to any auditor of the log; no enforcement point accepts it.
- `max_faulty` is a declaration: if more trusted witnesses are corrupt than declared, the guarantee is void (U7 part D:
  a fork cosigned by one corrupt witness passes a 2-of-3 configuration with `max_faulty = 0`).

## Implementations

| Language | File | Change against v2.1 |
|---|---|---|
| Java (`javac --release 21`) | `StandaloneVerifier.java` | reason codes 30/31, two anchor fields and the tail, `quorumOk`, two checks in `verifyBundle` |
| Rust (`std` only) | `verifier.rs` | the same, and the manifest epoch kept by `dec_manifest` |
| Python | `u3_ref_v22.py` | `dec_trust22`, `enc_trust22`, `quorum_ok`, `position_ok`, two checks in `verify_bundle` |

The three files are generated from the v2.1 files by `src/u7_make_v22.py` (exact, once-only text replacements); the
complete difference is `V22_PATCH.diff` and the hashes and line counts are in `v22_manifest.json`.

## Evidence (`results/u7_v22_verification.json`, `src/u7_v22_verify.py`)

- **A.** Finding K replayed on 16 configurations of v2.0 / v2.1 (the ten of U5c and the Java / Rust runs with a pin):
  all accept both manifests. The six v2.2 configurations (three languages, with and without a pin) accept leaf 7 and
  refuse leaf 8 with `R_POSITION`; with the order swapped they accept the manifest at leaf 7 again.
- **B.** The A4 campaign of U3 on positional logs over 123 stores (the 118 fixed cases of U1 and five real policy sets),
  13,312 bundles, extended by the family *second manifest also logged at a shifted leaf index* (shifts 1, 2, 3, with and
  without a pin): 2,952 of 2,952 refused by v2.2 in three languages, all accepted by v2.1; in 3,936 of 3,936 pairs of
  manifests of one epoch, v2.2 accepts exactly one. The only verdicts that change from v2.1 to v2.2 are these
  acceptances and 493 refusals that move from `R_INCLUSION` to `R_POSITION`: no regression.
- **C.** 168 anchor configurations (`n = 0..5`, `t = 0..6`, `f = 0..3`): rule 2.2-a refuses exactly the 66 with
  `n + f >= 2t` (63 of which v2.1 accepts), and one key under two names.
- **D.** A forked log with one corrupt witness: accepted under `(t, f) = (2, 0)`, refused under `(2, 1)` (`R_QUORUM`) and
  under `t = 3` (`R_WITNESS`).
- **E.** The 2,422 certificates of the four-way check of U5b: Lean (executable rebuilt from a byte-exact copy of the
  sources), Python, Java and Rust v2.2 print the same line on every certificate, on the stream of U5b and with every
  bundle rewritten to Profile T; v2.2 prints the same lines as v2.1.
- **F.** The transparency suite of U3 (inclusion, consistency, pins, forks, rollback; 4,131 cases) under v2.2 anchors
  `epoch0 = 1`: the same verdicts as v2.1, honest cases accepted.
