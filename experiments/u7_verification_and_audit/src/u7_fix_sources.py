import sys; sys.dont_write_bytecode = True
r"""U7 phase 7C, step 2: the corrections F1 .. F34 of the red-team audit and the integration of WIRE v2.2, applied to
the copies of the U6 sources in manuscript_src/ (06_u6_manuscript is never touched).

    python -I -B -X utf8 src/u7_fix_sources.py          apply (idempotent: an edit already in place is skipped)
    python -I -B -X utf8 src/u7_fix_sources.py check    report which edits are in place

Every edit is an exact text replacement that must match its file exactly once; it carries the finding numbers it
closes (see audit/FINDINGS_F1_Fn.md) or the tag V22 for the integration of phase 7A.  The list is the change log of
the manuscript in U7.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MS = HERE.parent / 'manuscript_src'
LOG = HERE.parent / 'work' / 'fix_log.json'

E = []          # (file, old, new, tags)


def edit(f, old, new, *tags):
    E.append((f, old, new, tags))


M, S = 'source_main/', 'source_esm/'
# ------------------------------------------------------------------ abstract, introduction
edit(M + '00_front.tex',
     r"All ⟦abs_main⟧ main results are mechanized in Lean 4, which corrected ⟦lean_cex_w⟧ paper statements.",
     r"Lean 4 proofs cover all ⟦abs_main⟧ main results (hardness of the source problems cited) and refuted ⟦lean_cex_w⟧ earlier statements.",
     'F9')
edit(M + '01_introduction.tex',
     r"the latency of a lazy certificate is its number of round trips times the round-trip time, so",
     r"the latency of a lazy certificate grows linearly with its number of round trips, at about one round-trip time each, so",
     'F20')
edit(M + '01_introduction.tex',
     r"\item A semantics of XACML 3.0 policy trees with six values and the ten combining families of the standard as monoid folds (Lemma~\ref{lem:folds}); a repaired header rule with lifted masks that is sound for all ten, never weaker than dropping the constraints (Proposition~\ref{prop:refine}), and covers AWS IAM and Cedar through a collapse identity and closure bags (Section~\ref{sec:model}).",
     r"\item A semantics of XACML 3.0 policy trees with six values, in which the ten combining families of the standard are monoid folds (Lemma~\ref{lem:folds}). A repaired header rule with lifted masks is sound for all ten and never weaker than dropping the constraints (Proposition~\ref{prop:refine}); a collapse identity and closure bags carry it to AWS IAM and Cedar (Section~\ref{sec:model}).",
     'F33')
edit(M + '01_introduction.tex',
     r"\item A deployment with three trust profiles: verifiable, store-private through private information retrieval, and transparent through an RFC~9162 log whose leaf position is bound to the epoch (Theorem~\ref{thm:binding}); padding with a $\log_2 m$ bound on the size channel (Theorem~\ref{thm:pad}) and a closed form for caching index levels (Proposition~\ref{prop:tier}).",
     r"\item A deployment with three trust profiles: verifiable, store-private through private information retrieval, and transparent through an RFC~9162 log whose leaf position is bound to the epoch (Theorem~\ref{thm:binding}), a rule that WIRE v2.2 adds to all three verifiers. Padding bounds the size channel by $\log_2 m$ bits (Theorem~\ref{thm:pad}), and a closed form gives what caching index levels saves (Proposition~\ref{prop:tier}).",
     'F33', 'V22')
edit(M + '01_introduction.tex',
     r"\item A mechanization of all ⟦lean_main⟧ main results in Lean~4 (⟦lean_theorems⟧ theorems, no unproved step), three independent verifiers, and an evaluation on ⟦n_xacml⟧ XACML policy sets, ⟦iam_policies⟧ AWS managed policies, ⟦cedar_sets_w⟧ Cedar policy sets, two real permission histories and a real Vietnam to Hong Kong link (Sections~\ref{sec:impl} and~\ref{sec:eval}).",
     r"\item A mechanization of all ⟦lean_main⟧ main results in Lean~4 (⟦lean_theorems⟧ theorems, none left unproved; the hardness of the source problems is cited) and three independent verifiers (Section~\ref{sec:impl}). The evaluation covers ⟦n_xacml⟧ XACML policy sets, ⟦iam_policies⟧ AWS managed policies, ⟦cedar_sets_w⟧ Cedar policy sets, two real permission histories and a real Vietnam to Hong Kong link (Section~\ref{sec:eval}).",
     'F8', 'F9', 'F33')
# ------------------------------------------------------------------ model
edit(M + '03_model.tex',
     r"The naive rule is unsound as soon as a vertex with non-empty lifted constraints uses DUP or PUD, or has such a vertex below it through which constraints are merged.",
     r"The naive rule is unsound for DUP and PUD: there are a DUP (PUD) vertex with non-empty lifted constraints, a request and a cut on which the naive checker accepts NotApplicable while the standard value is Deny (Permit); on the same cut repair (ii) certifies the standard value.",
     'F2')
edit(M + '03_model.tex',
     r"the naive root header is $\{\NA\}$, so a checker accepts NotApplicable with no page opened.",
     r"the naive root header is $\{\NA\}$, so a checker accepts NotApplicable with no page opened, whereas the lifted mask of repair (ii) is $\{\Dn\}$. PUD is the mirror case.",
     'F2')
edit(M + '03_model.tex',
     r"Let $\le$ be a transitive relation on values and let the closure bag of $x$ be $B(x)=\{c: c\le x\}$.",
     r"Let $\le$ be a transitive relation on values with finite down-sets, and let the closure bag of $x$ be $B(x)=\{c: c\le x\}$.",
     'F23')
edit(M + '03_model.tex',
     r"lies in the prefix bag of the action; with $\le$ the ancestor relation of a Cedar entity hierarchy,",
     r"lies in the prefix bag of the action. With $\le$ the ancestor relation of a Cedar entity hierarchy,",
     'F33')
# ------------------------------------------------------------------ certificates
edit(M + '04_certificates.tex',
     r"The exact value $\EC$ is the set of the values of all worlds; equivalently, $\EC=\bigcup_\rho V(C[\rho])$, where $C[\rho]$ reads every key as in $\rho$.",
     r"The exact value $\EC$ is the set of the values of all worlds; equivalently, $\EC=\bigcup_\rho V(C[\rho])$, where $C[\rho]$ reads every key as in $\rho$, since every sealed slot occurs once and every step of the evaluation acts element by element.",
     'F26')
edit(M + '04_certificates.tex',
     r"Let the index be built in mode (i) or (ii) from families that satisfy (F1)--(F3). For every request",
     r"Let the index be built in mode (i) or (ii) from families that satisfy (F1)--(F3); it suffices that every slot satisfies the four header invariants these modes establish, Lemma~\ref{lem:inv}(a) and (c), Lemma~\ref{lem:own} and the last claim of Lemma~\ref{lem:nastrict}. For every request",
     'F22')
edit(M + '04_certificates.tex',
     r"The cut is \emph{bag-free} when every unread key $k$ with an occurrence of kind (a) or (b) satisfies one of:" + '\n'
     r"(B1) \emph{Pair}: the only occurrence of $k$ is a two-key atom whose other key differs from $k$, is unread, and has no other occurrence;" + '\n'
     r"(B2) \emph{Single}: $k$ has one occurrence of kind (a) or (b), and if it also has occurrences of kind (c), that occurrence is an existential atom (\texttt{match}, \texttt{is\_in} or \texttt{member} without MustBePresent);" + '\n'
     r"(B3) \emph{Free}: the occurrences of kind (a) are distinct existential atoms",
     r"The cut is \emph{bag-free} when every two-key atom with an unread key satisfies (B1), and every unread key $k$ with a one-key occurrence of kind (a) or (b) satisfies (B2) or (B3):" + '\n'
     r"(B1) \emph{Pair}: the two keys of the atom differ, both are unread, and neither has another occurrence;" + '\n'
     r"(B2) \emph{Single}: $k$ has one occurrence of kind (a) or (b), a one-key atom or an assignment, and if it also has occurrences of kind (c), that occurrence is an existential atom (\texttt{match}, \texttt{is\_in} or \texttt{member} without MustBePresent) and every constraint set of kind (c) is non-empty;" + '\n'
     r"(B3) \emph{Free}: the occurrences of kind (a) are distinct existential one-key atoms",
     'F1', 'F21')
edit(M + '04_certificates.tex',
     r"membership in a non-empty constant set and every two-key atom are rich, and \texttt{string-less-than}$(x,s)$ is rich exactly when $s$ is not the empty string, the least string.",
     r"membership in a non-empty constant set and every two-key atom are rich. The test \texttt{string-less-than}$(x,s)$ is rich exactly when $s$ is not the empty string, the least string.",
     'F33')
# (the F33 split of 'First, the domain assumption ...' is superseded by the PAGE edit of that paragraph below)
edit(M + '04_certificates.tex',
     r"On the traces of our provers this does not occur: ⟦exact_bf⟧ of ⟦exact_cuts⟧ cuts are bag-free against ⟦exact_ro⟧ that have a single occurrence per unread key, and enumeration of the completions,",
     r"On the traces of our provers this does not occur: ⟦exact_bf⟧ of ⟦exact_cuts⟧ cuts are bag-free against ⟦exact_ro⟧ that have a single occurrence per unread key. Enumeration of the completions,",
     'F33')
# ------------------------------------------------------------------ obligations
edit(M + '06_obligations.tex',
     r"The three semantics are not a design taste. Balana~1.2.29 computes first",
     r"The three semantics come from deployed engines: Balana~1.2.29 computes first",
     'F32')
edit(M + '06_obligations.tex',
     r"\State \textbf{if} the page is a rule \textbf{then return} $L$" + '\n',
     r"\State \textbf{if} the page is a rule \textbf{then return} $L$" + '\n'
     r"\State $\mathit{first}\gets$ $\mu\neq$ all, or the vertex is ordered or first-applicable; $\mathit{fc}\gets$ $\mu=$ fc, the vertex combines rules by DO, PO, DUP or PUD, and $\gamma(d)$ is absorbing" + '\n',
     'F3', 'F10')
edit(M + '06_obligations.tex',
     r"\State \textbf{if} the walk may stop at $u$ \textbf{then} stop when every state of $u$ is absorbing, else \textbf{fail}",
     r"\State \textbf{if} $\mathit{first}$, not $\mathit{fc}$, and some state of $u$ is absorbing \textbf{then} stop if all are, else \textbf{fail} (refine $u$)",
     'F10')
edit(M + '06_obligations.tex',
     r"\Else\ $L\gets L+\Ob_\mu(u,d)$; stop if $\gamma(d)$ is absorbing or $\mu=$ fc",
     r"\Else\ $L\gets L+\Ob_\mu(u,d)$; stop if $\mathit{fc}$, or if $\mathit{first}$ and every state of $u$ is absorbing",
     'F3')
edit(M + '06_obligations.tex',
     r"Under WIRE v2.1, let the signed store have exact obligation bits and let every rule-combining vertex combine rules.",
     r"Under WIRE v2.1 and later, let the signed store have exact obligation bits, and let every vertex flagged as rule-combining have only rules as children.",
     'F24')
# ------------------------------------------------------------------ deployment
edit(M + '07_deployment.tex',
     r"WIRE v2.1 fixes the bytes. Every SHA-256 input",
     r"WIRE v2.2 fixes the bytes. Every SHA-256 input",
     'V22')
edit(M + '07_deployment.tex',
     r"\Require trust anchors (publisher key; log key, witness keys, threshold $t$), pinned checkpoint, bundle, raw request, certificate" + '\n',
     r"\Require trust anchors (publisher key; log key, witness keys, threshold $t$, first epoch $e_0$, tolerated faults $f$), pinned checkpoint, bundle, raw request, certificate" + '\n'
     r"\State refuse the anchors if one witness key has two names or $|\mathit{trusted}|+f\ge 2t$ (rule 2.2-a)" + '\n',
     'F5', 'F11')
edit(M + '07_deployment.tex',
     r"\State Profile T: check the log signature of the checkpoint and at least $t$ valid cosignatures of trusted witnesses; check the inclusion of the manifest at leaf $e-e_0$, and consistency from the pinned checkpoint",
     r"\State Profile T: check the log signature of the checkpoint and at least $t$ valid cosignatures of trusted witnesses; check that the manifest of epoch $e$ is the leaf $e-e_0$ (rule 2.2-b), its inclusion, and consistency from the pinned checkpoint",
     'F4')
edit(M + '07_deployment.tex',
     r"$B_b$ takes exactly $K+1$ values; with a cap of $N$ pages it takes at most $\lceil\log_b N\rceil+1$;",
     r"$B_b$ takes exactly $K+1$ values; the capped count $\min(N,B_b(s))$ of a cap of $N$ pages takes at most $\lceil\log_b N\rceil+1$;",
     'F25')
edit(M + '07_deployment.tex',
     r"so the frame takes more than $K+1$ lengths. A paced answer leaves a fixed time $\Delta$ after the request whenever the computation takes at most $\Delta$, so its release time is a function of the padded count, and the timing channel adds nothing to the bound. The cost of padding is bounded: $s\le B_b(s)\le b(s-1)+1<bs$, at most twice the pages for $b=2$.",
     r"so the frame takes more than $K+1$ lengths." + '\n\n'
     r"\begin{corollary}[Paced answers]\label{cor:paced}" + '\n'
     r"If an answer leaves a fixed time $\Delta$ after its request whenever the computation takes at most $\Delta$, its release time is a function of the padded count, and the timing channel adds nothing to the bound of Theorem~\ref{thm:pad}." + '\n'
     r"\end{corollary}" + '\n\n'
     r"\begin{corollary}[Cost of padding]\label{cor:overhead}" + '\n'
     r"For $b\ge 2$ and $s\ge 1$, $s\le B_b(s)\le b(s-1)+1<bs$: padding to a power of two at most doubles the pages." + '\n'
     r"\end{corollary}",
     'F7')
edit(M + '07_deployment.tex',
     r"whose deepest page lies at level $L$ or below; with $L=0$ they are all its batches. Hence $\mathrm{rt}(L)-\mathrm{rt}(L+1)=\mathrm{profile}(L)$,",
     r"whose deepest page lies at level $L$ or below; with $L=0$ they are all its non-empty batches. Hence, for $L\ge 1$, and for $L=0$ when every batch is non-empty, $\mathrm{rt}(L)-\mathrm{rt}(L+1)=\mathrm{profile}(L)$,",
     'F6')
edit(M + '07_deployment.tex',
     r"(b) if the leaf index of every manifest of epoch $e$ is $e-e_0$ and the witness threshold $t$ satisfies $|\mathit{trusted}|+f<2t$ for at most $f$ corrupt trusted witnesses, then two enforcement points never accept different manifests of one epoch;",
     r"(b) if the leaf index of every manifest of epoch $e$ is $e-e_0$ and the witness threshold $t$ satisfies $|\mathit{trusted}|+f<2t$, counting distinct trusted witnesses of which at most $f$ are corrupt, then two enforcement points with the same anchors never accept different manifests of one epoch;",
     'F5')
edit(M + '07_deployment.tex',
     r"lets two enforcement points accept different manifests: all ⟦sv_configs_w⟧ verifier configurations we ran (Python, Java and Rust under v2.0 and v2.1, plus the first binaries and two pinned runs) accept both, and the position rule accepts exactly one. With ⟦sv_witnesses_w⟧ trusted witnesses and threshold ⟦sv_threshold_w⟧, the quorum condition tolerates no corrupt witness; a deployment that must tolerate $f$ of them needs $t>(|\mathit{trusted}|+f)/2$. The verifiers measured in Section~\ref{sec:eval} predate the position rule, which is a comparison of two integers.",
     r"lets two enforcement points accept different manifests. All ⟦sv_configs_w⟧ configurations of WIRE v2.0 and v2.1 that we ran (Python, Java and Rust, the binaries first shipped, and two pinned runs) accept both. With ⟦sv_witnesses_w⟧ trusted witnesses and threshold ⟦sv_threshold_w⟧, the quorum condition tolerates no corrupt witness; a deployment that must tolerate $f$ of them needs $t>(|\mathit{trusted}|+f)/2$. WIRE v2.2 puts both conditions into the three verifiers. The anchors carry $e_0$ and $f$; rule 2.2-a refuses anchors that break the quorum condition or give one key two names, and rule 2.2-b refuses a manifest of epoch $e$ that is not the leaf $e-e_0$. On the log above all three accept leaf ⟦sv_leaf_a⟧ and refuse leaf ⟦sv_leaf_b⟧. A second manifest of an epoch logged one to three leaves after the first is refused in ⟦v22_family⟧ of ⟦v22_family⟧ bundles, all accepted by v2.1, and in each of ⟦v22_pairs⟧ pairs of manifests of one epoch exactly one is accepted; elsewhere v2.2 agrees with v2.1 (ESM, Section~S4).",
     'F4', 'F5', 'F33', 'V22')
# ------------------------------------------------------------------ implementation
edit(M + '08_implementation.tex',
     r"A Python reference implements the folds, the headers in the three modes and the checker; provers in Python and Java implement",
     r"A Python reference implements the folds, the headers in the three modes and the checker. Provers in Python and Java implement",
     'F33')
edit(M + '08_implementation.tex',
     r"Three verifiers decode WIRE v2.1 independently:",
     r"Three verifiers decode WIRE v2.2 independently:",
     'F13', 'V22')
edit(M + '08_implementation.tex',
     r"{\it Agreement of the verifiers.} The three verifiers print the same verdict line, reason code included, on ⟦honest_frames⟧ honest frames and ⟦mutants⟧ adversarial mutants; ⟦mut_valid⟧ of the mutants are still valid certificates",
     r"{\it Agreement of the verifiers.} In version v2.0 the three verifiers print the same verdict line, reason code included, on ⟦honest_frames⟧ honest frames and ⟦mutants⟧ adversarial mutants. Of the mutants, ⟦mut_valid⟧ are still valid certificates",
     'F14', 'F33')
edit(M + '08_implementation.tex',
     r"print ⟦xplat_lines⟧ verdict lines with the same SHA-256 digest.",
     r"print ⟦xplat_lines⟧ verdict lines with the same SHA-256 digest. The patches of v2.1 and v2.2 were checked again on the certificates of the four-way comparison below and, for v2.2, on ⟦v22_bundles⟧ epoch bundles.",
     'F14', 'V22')
edit(M + '08_implementation.tex',
     r"The verified functions compile to a stand-alone executable, which reproduces the Python reference with no mismatch on ⟦parity_golden⟧ checks of golden vectors (folds, lifted masks, header modes, cuts, obligations, rule L, closure bags, the tier law) and on",
     r"The verified functions compile to a stand-alone executable. It reproduces the Python reference with no mismatch on ⟦parity_golden⟧ checks of golden vectors (folds, lifted masks, header modes, cuts, obligations, rule L, closure bags, the tier law) and on",
     'F33')
edit(M + '08_implementation.tex',
     r"the Lean executable and the three verifiers of WIRE v2.1 print the same verdict line;",
     r"the Lean executable and the three verifiers print the same verdict line, under WIRE v2.1 and again under v2.2;",
     'V22')
edit(M + '08_implementation.tex',
     r"{\it What is not mechanized.} The hardness of the source problems of Theorem~\ref{thm:complexity} and the polynomial running time of the reductions, the information-theoretic step of Theorem~\ref{thm:pad}, the re-choice of values in Lemma~\ref{lem:small}, the bit-level iterative algorithms of RFC~9162 (compared with the recursive definitions on ⟦rfc_iter_checks⟧ cases), and the cryptography, which enters as the hypotheses of collision freedom, injective encodings and unforgeability.",
     r"{\it What is not mechanized.} The hardness of the source problems of Theorem~\ref{thm:complexity} and the polynomial running time of the reductions are cited. The information-theoretic step of Theorem~\ref{thm:pad}, the re-choice of values in Lemma~\ref{lem:small} and the equivalence of the two descriptions of $\EC$ in Definition~\ref{def:exact}, whose second form the Lean development takes as the definition, are paper arguments. The bit-level iterative algorithms of RFC~9162 are compared with the recursive definitions on ⟦rfc_iter_checks⟧ cases, and the cryptography enters as the hypotheses of collision freedom, injective encodings and unforgeability.",
     'F26', 'F33')
# ------------------------------------------------------------------ evaluation
edit(M + '09_evaluation.tex',
     r"The experiments ask whether certificates carry the decisions and obligations of real engines (E1), what they cost in pages and how far the provers are from the optimum (E2, E3, E10), what bitemporal stores cost and buy on real histories (E7, E8), what sets the latency on a real wide-area link (E4, E5), how readers scale during live publication (E6), and what padding and private retrieval cost (A1, E9).",
     r"The experiments ask whether certificates carry the decisions and obligations of real engines (E1), and what they cost in pages and how far the provers are from the optimum (E2, E3, E10). They measure what bitemporal stores cost and buy on real histories (E7, E8), what sets the latency on a real wide-area link (E4, E5), how readers scale during live publication (E6), and what padding and private retrieval cost (A1, E9).",
     'F33')
edit(M + '09_evaluation.tex',
     r"as single policies, as ⟦iam_ident_groups⟧ identities of ⟦iam_ident_mean⟧ policies on average and as bundles; the ⟦cedar_sets_w⟧ official Cedar example sets",
     r"as single policies, as ⟦iam_ident_groups⟧ identities of ⟦iam_ident_mean⟧ policies on average and as bundles. We also use the ⟦cedar_sets_w⟧ official Cedar example sets",
     'F33')
edit(M + '09_evaluation.tex',
     r"(K-Market, Fedora, Conference and its first-applicable variant, Pluto, HL7, iTrust and its copies five and ten times as large, Continue-A in XACML 2.0, GPMS with two legacy algorithms) and Conference with its root switched to DUP and to PUD.",
     r"(K-Market, Fedora, Conference and its first-applicable variant, Pluto, HL7, iTrust and its copies five and ten times as large, Continue-A in XACML 2.0, GPMS with two legacy algorithms). The other two are Conference with its root switched to DUP and to PUD.",
     'F33')
edit(M + '09_evaluation.tex',
     r"The laptop reaches the virtual machine over Wi-Fi and the Internet with a median round trip",
     r"The laptop reaches the virtual machine over Wi-Fi, a VPN tunnel and the Internet, with a median round trip",
     'F34')
edit(M + '09_evaluation.tex',
     r"for ⟦iam_single_pct⟧ of single-policy requests and ⟦iam_ident_pct⟧ of identity requests; with a permissions boundary it certifies",
     r"for ⟦iam_single_pct⟧ of single-policy requests and ⟦iam_ident_pct⟧ of identity requests. With a permissions boundary it certifies",
     'F33')
edit(M + '09_evaluation.tex',
     r"and shrink on others (GPMS: ⟦pad_gpms_2⟧ to ⟦pad_gpms_16⟧), so a publisher that pads should choose $k$ by bytes, not by pages.",
     r"and shrink on others (GPMS: ⟦pad_gpms_2⟧ to ⟦pad_gpms_16⟧). A publisher that pads should therefore choose $k$ by bytes, not by pages.",
     'F33')
edit(M + '09_evaluation.tex',
     r"the optimum equals the index pages plus the vertex cover number on every graph; a generic exact search exhausts",
     r"the optimum equals the index pages plus the vertex cover number on every graph. A generic exact search exhausts",
     'F33')
edit(M + '09_evaluation.tex',
     r"Latency is the number of round trips times the round-trip time (Figure~\ref{fig:wan}(b)), and round trips follow the depth of the index walked, not the pages read.",
     r"Mean latency grows linearly with the mean number of round trips: a least-squares fit over the ⟦wan_ka_cells⟧ keep-alive configurations gives ⟦wan_fit_slope⟧~ms per round trip, close to the round-trip time, with $R^2=⟦wan_fit_r2⟧$ (Figure~\ref{fig:wan}(b)). Round trips follow the depth of the index walked, not the pages read.",
     'F20')
edit(M + '09_evaluation.tex',
     r"The measured information never exceeds $\log_2 m$, but the bound is a bound: it is",
     r"The measured information never exceeds $\log_2 m$, but the bound is only an upper bound: it is",
     'F32')
# ------------------------------------------------------------------ discussion, conclusion, back matter
edit(M + '10_discussion.tex',
     r"Theorem~\ref{thm:binding} needs the position rule, which the verifiers measured here do not yet check.",
     r"Theorem~\ref{thm:binding} holds only while $f$ bounds the corrupt witnesses, which no verifier can check.",
     'V22')
edit(M + '10_discussion.tex',
     r"the test is exact on bag-free cuts, nearly all of the cuts we observed.",
     r"the test is exact on bag-free cuts, ⟦exact_bf_pct⟧ of the cuts we observed.",
     'F32')
edit(M + '10_discussion.tex',
     r"On a real network the latency of a lazy certificate is its round trips times the round-trip time, so",
     r"On a real network the latency of a lazy certificate grows with its round trips, at about one round-trip time each, so",
     'F20')
edit(M + '11_back.tex',
     r"a summary of the Cert-Hier Wire Format v2.1,",
     r"a summary of the Cert-Hier Wire Format v2.2 with the tests of its position and quorum rules,",
     'F12', 'V22')
# ------------------------------------------------------------------ ESM
edit(S + '00_front.tex',
     r"Section S4 summarizes the Cert-Hier Wire Format v2.1.",
     r"Section S4 summarizes the Cert-Hier Wire Format v2.2 and the tests of its position and quorum rules.",
     'F12', 'V22')
edit(S + '01_s1_proofs.tex',
     r"every new value has bit size bounded by the size of the cut plus $\log_2 m$.",
     r"every new value has bit size polynomial in the cut: an integer or a date grows by at most $\log_2 m+1$ bits, a string by at most $8m$ bits ($m$ zero bytes).",
     'F27')
edit(S + '01_s1_proofs.tex',
     r"An empty permit-overrides set is $\NA$, the unit, and deny-overrides skips it: the unsatisfiable formula with one empty clause gets $\EC=\{\NA\}$, and ⟦sv_cex_tree⟧ unsatisfiable formulas",
     r"An empty permit-overrides set is $\NA$, the unit, and deny-overrides skips it: the unsatisfiable formula with one empty clause gets $\EC=\{\NA\}$. Likewise, ⟦sv_cex_tree⟧ unsatisfiable formulas",
     'F33')
edit(S + '01_s1_proofs.tex',
     r"a read key then violates one of them, the slot is sealed to the unit by rule (H1), no rule page is opened, and in the flat layout the optimum is $1+\tau(G)$.",
     r"a read key then violates one of them and the slot is sealed to the unit by rule (H1). No rule page is opened, and in the flat layout the optimum is $1+\tau(G)$.",
     'F33')
edit(S + '01_s1_proofs.tex',
     r"so some term has all its literals true: its $x$-literals are true under $x^*$ and their atoms read keys of the cut, which are known to be true, and its $y$-literals are true in the world.",
     r"so some term has all its literals true. Its $x$-literals are true under $x^*$ and their atoms read keys of the cut, which are known to be true; its $y$-literals are true in the world.",
     'F33')
edit(S + '01_s1_proofs.tex',
     r"taking the element-wise products of the sets and adding the costs; the result passes",
     r"taking the element-wise products of the sets and adding the costs. The result passes",
     'F33')
edit(S + '02_s2_lean.tex',
     r"In the four-way comparison (Table~\ref{tab:fourway}) the Lean executable and the Python, Java and Rust verifiers of WIRE~v2.1 print one verdict line per certificate for the same ⟦fourway_certs⟧ certificates; the lines agree everywhere.",
     r"In the four-way comparison (Table~\ref{tab:fourway}) the Lean executable and the Python, Java and Rust verifiers print one verdict line per certificate for the same ⟦fourway_certs⟧ certificates. The lines agree everywhere, under WIRE~v2.1 and again under v2.2 with a Lean executable rebuilt from a copy of the sources.",
     'V22', 'F33')
edit(S + '02_s2_lean.tex',
     r"The executable compiled from the verified functions reads the golden vectors of the Python reference and reproduces them (Table~\ref{tab:leanparity}): ⟦parity_golden⟧ checks",
     r"The executable compiled from the verified functions reads the golden vectors of the Python reference and reproduces them (Table~\ref{tab:leanparity}). There are ⟦parity_golden⟧ checks",
     'F33')
edit(S + '02_s2_lean.tex',
     r"which holds for an equality match, every comparison with an integer constant, \texttt{is\_in}, a Boolean one-and-only test, membership in a non-empty set (\Lean{rich1\_member\_iff}) and every two-key atom (\Lean{rich2\_any\_of\_any}); \texttt{string-less-than}",
     r"which holds for an equality match, every comparison with an integer constant, \texttt{is\_in}, a Boolean one-and-only test, membership in a non-empty set (\Lean{rich1\_member\_iff}) and every two-key atom (\Lean{rich2\_any\_of\_any}). The test \texttt{string-less-than}",
     'F33')
edit(S + '02_s2_lean.tex',
     r"The position rule (leaf index $e-e_0$) accepts exactly one of the two, and with the quorum condition $|\mathit{trusted}|+f<2t$ the theorem holds (\Lean{no\_split\_view}, \Lean{pep\_agreement}).",
     r"The position rule (leaf index $e-e_0$) accepts exactly one of the two, and with the quorum condition $|\mathit{trusted}|+f<2t$ the theorem holds (\Lean{no\_split\_view}, \Lean{pep\_agreement}). WIRE v2.2 implements both conditions in the three verifiers (Section~\ref{s4}).",
     'V22')
edit(S + '02_s2_lean.tex',
     r"Smaller precisions came the same way: the four legacy families agree with Appendix~C on the reported decision, not value for value; the closure-bag lemma needs no antisymmetry;",
     r"Smaller precisions came the same way. The four legacy families agree with Appendix~C on the reported decision, not value for value; the closure-bag lemma needs no antisymmetry;",
     'F33')
edit(S + '03_s3_engines.tex',
     r"turns that sibling Indeterminate, and Balana's deny-overrides then returns a Deny that carries no obligation, although a later child denies with an obligation, for example an audit duty: the decision is unchanged and the duty disappears.",
     r"turns that sibling Indeterminate. Balana's deny-overrides then returns a Deny that carries no obligation, although a later child denies with an obligation, for example an audit duty: the decision is unchanged and the duty disappears.",
     'F33')
edit(S + '03_s3_engines.tex',
     r"none in the compiled structure; in WIRE~v2.1 Cedar leaves are raw inputs evaluated by the enforcement point with the official evaluator.",
     r"none in the compiled structure. Since WIRE~v2.1, Cedar leaves are raw inputs evaluated by the enforcement point with the official evaluator.",
     'F33')
edit(S + '04_s4_wire.tex',
     r"\section{The Cert-Hier Wire Format v2.1}\label{s4}",
     r"\section{The Cert-Hier Wire Format v2.2}\label{s4}",
     'F12', 'V22')
edit(S + '04_s4_wire.tex',
     r"Every hash input starts with a domain byte: \texttt{0x00} for a log leaf (a manifest), \texttt{0x01} for an interior node of an RFC~9162 tree (the log and the key table), \texttt{0x02} for a policy page, whose identifier is the hash of the domain byte and the page, and \texttt{0x03} for a leaf of the key table.",
     r"Every hash input starts with a domain byte: \texttt{0x00} for a log leaf (a manifest) and \texttt{0x01} for an interior node of an RFC~9162 tree (the log and the key table). The byte \texttt{0x02} starts a policy page, whose identifier is the hash of the domain byte and the page, and \texttt{0x03} a leaf of the key table.",
     'F33')
edit(S + '04_s4_wire.tex',
     r"A slot carries the hash of the child page, its kind, its static mask as a 16-bit set of the fourteen states (the six values, the states $N$ and $E$ of only-one-applicable, and $1{:}v$ for each value), its two obligation bits,",
     r"A slot carries the hash of the child page, its kind, and its static mask as a 16-bit set of the fourteen states (the six values, the states $N$ and $E$ of only-one-applicable, and $1{:}v$ for each value). It also carries its two obligation bits,",
     'F33')
edit(S + '04_s4_wire.tex',
     r"and derives every bag itself: plain attributes, prefix bags for IAM wildcards",
     r"and derives every bag itself. The bags are the plain attributes, prefix bags for IAM wildcards",
     'F33')
edit(S + '04_s4_wire.tex',
     r"the pinned witness semantics, flags and the root slot, followed by the key table or the root of its RFC~9162 tree and the request attributes, and optionally the root page itself.",
     r"the pinned witness semantics, flags and the root slot. The key table or the root of its RFC~9162 tree follows, then the request attributes, and optionally the root page itself.",
     'F33')
edit(S + '04_s4_wire.tex',
     r"The verifier checks the signature under one rule (canonical point encodings, $S$ below the group order, and the equation $[S]B=R+[k]A$ without cofactor), then the checkpoint, at least $t$ valid cosignatures of distinct trusted witnesses, the inclusion of the manifest at leaf $e-e_0$ (the position rule of Profile T), and consistency with the pinned checkpoint. A deployment that must tolerate $f$ corrupt witnesses among $|\mathit{trusted}|$ chooses $t>(|\mathit{trusted}|+f)/2$.",
     r"The trust anchors hold the publisher key and, for Profile T, the log origin and key, the threshold $t$ and the trusted witnesses; WIRE v2.2 appends the first epoch $e_0$ of the log and the number $f$ of corrupt witnesses to tolerate (both 0 when absent, and a v2.1 verifier refuses anchors that carry them). \emph{Rule 2.2-a} refuses anchors in which one witness key has two names or $|\mathit{trusted}|+f\ge 2t$ (code 31); with three witnesses and $t=2$ only $f=0$ passes. The verifier then checks the signature under one rule: canonical point encodings, $S$ below the group order, and the equation $[S]B=R+[k]A$ without cofactor. It checks the checkpoint and at least $t$ valid cosignatures of distinct trusted witnesses. \emph{Rule 2.2-b} requires the manifest of epoch $e$ to be the leaf $e-e_0$ (code 30), before the inclusion proof and the consistency with the pinned checkpoint; a publisher therefore logs one manifest per epoch, in epoch order, in a log of its own." + '\n\n'
     r"{\it Tests of the two rules.} The A4 campaign of the transparency profile was run again on positional logs over ⟦v22_stores⟧ stores (⟦v22_bundles⟧ bundles), with a new family: the publisher signs a second manifest for the epoch and logs it one to three leaves after the first, with and without a pin. The three verifiers of v2.2 refuse all ⟦v22_family⟧ such bundles with code 30, all of which v2.1 accepts, and accept exactly one manifest in each of ⟦v22_pairs⟧ pairs of manifests of one epoch. The only other verdicts that change are ⟦v22_code_changes⟧ refusals that move from code 26 to code 30. Rule 2.2-a refuses exactly the ⟦v22_quorum_refused⟧ of ⟦v22_quorum_cfgs⟧ anchor configurations ($|\mathit{trusted}|\le 5$, $t\le 6$, $f\le 3$) with $|\mathit{trusted}|+f\ge 2t$, ⟦v22_quorum_v21⟧ of which v2.1 accepts, and a witness key under two names, which v2.1 counts twice. A forked log whose two branches one corrupt witness cosigns still passes $t=2$ declared with $f=0$; declaring $f=1$ makes the anchors refused, and $t=3$ needs every witness. The ⟦v22_transparency⟧ inclusion and consistency cases of the transparency suite and the ⟦fourway_certs⟧ certificates of Table~\ref{tab:fourway} give the same verdicts under v2.1 and v2.2.",
     'F4', 'F5', 'F12', 'F33', 'V22')
edit(S + '04_s4_wire.tex',
     r"The verifier refuses a semantics other than the pinned one, checks that every page decodes, links to the signed root through disclosed pages and has the kind its parent slot states, derives the bags, requires $\VC=\{d\}$, and runs the obligation walk;",
     r"The verifier refuses a semantics other than the pinned one and checks that every page decodes, links to the signed root through disclosed pages and has the kind its parent slot states. It derives the bags, requires $\VC=\{d\}$, and runs the obligation walk;",
     'F33')
# ------------------------------------------------------------------ bibliography (both copies of the manuscript list)
for bib in (M + 'references.bib',):
    edit(bib,
         "  booktitle = {Automated Deduction -- CADE 28},\n  series    = {Lecture Notes in Computer Science},\n  publisher = {Springer},\n  year      = {2021},\n  pages     = {625--635}}",
         "  booktitle = {Automated Deduction -- CADE 28},\n  publisher = {Springer},\n  year      = {2021},\n  pages     = {625--635}}",
         'F30')
    edit(bib,
         "  booktitle = {Security Standardisation Research (SSR 2020)},\n  series    = {Lecture Notes in Computer Science},\n  publisher = {Springer},\n  year      = {2020},\n  pages     = {67--90}}",
         "  booktitle = {Security Standardisation Research (SSR 2020)},\n  publisher = {Springer},\n  year      = {2020},\n  pages     = {67--90}}",
         'F30')


# ------------------------------------------------------------------ page budget (34 pages): shorter where the ESM has the full text
def edit_span(f, start, end, new, *tags):
    """Replace the text from `start` to `end` (inclusive), both occurring once in the text as it stands when the
    edit is reached in the sequence."""
    E.append((f, ('SPAN', start, end), new, tags))


edit_span(M + '05_complexity.tex', r"(a) $\EC$ is never empty, so", r"the occurrences of $k_i$ in the cut are those of $x_i$.",
          r"(a) $\EC$ is never empty, so $\EC\neq\{d\}$ exactly when some world has another value, and by Lemma~\ref{lem:small} such a world is a polynomial witness. For hardness, read $x_i$ as the atom $t\in\mathit{bag}(k_i)$ and take $\mathrm{FA}[\textit{Permit if }\varphi;\ \textit{Deny}]$ with all three pages open and no key read: $\EC=\{\Dn\}$ if and only if the CNF formula $\varphi$ is unsatisfiable. In the tree form a literal is a first-applicable policy of two rules, a clause the permit-overrides set of its literals and $\varphi$ the deny-overrides set of its clauses. An empty clause would be an empty permit-overrides set, of value $\NA$, which deny-overrides skips, so a formula with one is first replaced by $x_1\wedge\neg x_1$. Satisfiability stays NP-complete with at most three occurrences per variable,\cite{tovey84} and the occurrences of $k_i$ are those of $x_i$.",
          'PAGE')
edit_span(M + '05_complexity.tex', r"(b) Membership is immediate. For hardness, give each vertex", r"which is APX-hard.\cite{alimonti00}",
          r"(b) Membership is immediate. For hardness, give each vertex of a graph a key and take $\mathrm{DO}[\rho_1,\dots,\rho_m,\pi]$, where $\rho_j$ denies when $c$ lies in the bags of both ends of the edge $e_j$ and $\pi$ permits, on a request whose bags avoid $c$. Then $\VC=\{\Pm\}$ exactly when every $\rho_j$ is open and the read keys cover the graph, so the optimum is a layout constant $N(m,k)\le 2m+1$ plus the vertex cover number $\tau$, and $\tau\ge m/3$ on cubic graphs. A certificate within a factor $1+\varepsilon$ of the optimum then reads at most $(1+7\varepsilon)\tau+\varepsilon$ keys, and vertex cover on cubic graphs is APX-hard.\cite{alimonti00}",
          'PAGE')
edit_span(M + '05_complexity.tex', r"(b$^*$) Membership follows from Lemma~\ref{lem:small}", r"the cut is exactly decided if and only if $\psi$ holds for every $y$.",
          r"(b$^*$) Membership follows from Lemma~\ref{lem:small}: guess a cut, then check with a coNP oracle that every world has value $d$. Hardness reduces from $\exists x\,\forall y\,\psi$ with $\psi$ in 3-DNF:\cite{stockmeyer76,wrathall76} keys $p_i,n_i$ encode $x_i$ and $\neg x_i$, keys $q_j$ encode $y_j$, and a guard on $c\in\mathit{bag}(p_i)\wedge c\in\mathit{bag}(n_i)$ forces a cut of $n+2$ pages to read one key of every pair. That choice is an assignment of $x$, and the cut is exactly decided if and only if $\psi$ holds for every $y$ (ESM, Section~S1).",
          'PAGE')
edit_span(M + '04_certificates.tex', r"Two hypotheses of our first statement were missing", r"Such a cut is sound but may stop late, since the checker keeps the static set of the atom.",
          r'Richness, and the condition that both keys of a pair be unread, surfaced while mechanizing our first statement (Section~\ref{sec:lean}). For \texttt{string-less-than}$(\textit{one-and-only}(k),\texttt{""})$ the reference checker computes $\VC=\{\Dn,\IP,\Pm\}$ on a key-read-once cut whose exact value is $\{\Dn,\IP\}$. On the vectors built for pairs, ⟦pair_kro_nbf⟧ of ⟦pair_cuts⟧ cuts have a single occurrence per unread key through a half-read pair, and ⟦pair_kro_ne⟧ of them have $\EC\neq\VC$; such a cut is sound but may stop late.',
          'PAGE', 'F33')
edit_span(M + '10_discussion.tex', r"{\it Engines.} The deviations of Section~\ref{sec:parity}", r"Their minimal reproductions are in the ESM.",
          r"{\it Engines.} The deviations of Section~\ref{sec:parity}, one of which lets a requester suppress an obligation, have to be modeled by any certificate scheme or differential test; the ESM gives minimal reproductions.",
          'PAGE')

edit(M + '06_obligations.tex',
     r'Each rule of v2.1 alone restores the theorem; where rule 2.1-a passes, the walks of v2.0 and v2.1 return the same list, so no compiled store changes.',
     r'Each rule of v2.1 alone restores the theorem, and no compiled store changes.',
     'PAGE')
edit(M + '09_evaluation.tex',
     r'AuthzForce returns the obligations of the first rule that carries one at rule-combining vertices (first carrier) and widens',
     r'AuthzForce returns the obligations of the first carrier at rule-combining vertices and widens',
     'PAGE')
edit(M + '09_evaluation.tex',
     r'and deviates under deny-overrides only, not under permit-overrides as previously assumed. The first of these is a suppression channel:',
     r'and deviates under deny-overrides only. The loss of later obligations is a suppression channel:',
     'PAGE', 'F32')
edit(M + '08_implementation.tex',
     r'Theorem~\ref{thm:pad} & \Lean{theorem2\_support}, \Lean{decimal\_header\_leaks} & count of lengths; entropy step cited\\',
     r'Theorem~\ref{thm:pad}, Corollaries~\ref{cor:paced}, \ref{cor:overhead} & \Lean{theorem2\_support}, \Lean{cor3\_paced}, \Lean{cor4\_overhead} & count of lengths; entropy step cited\\',
     'F7')
edit(M + '07_deployment.tex',
     r'under one checkpoint cosigned by ⟦sv_witnesses_w⟧ of ⟦sv_witnesses_w⟧ witnesses lets two enforcement points accept different manifests. All ⟦sv_configs_w⟧ configurations of WIRE v2.0 and v2.1 that we ran (Python, Java and Rust, the binaries first shipped, and two pinned runs) accept both. With ⟦sv_witnesses_w⟧ trusted witnesses and threshold ⟦sv_threshold_w⟧, the quorum condition tolerates no corrupt witness; a deployment that must tolerate $f$ of them needs $t>(|\mathit{trusted}|+f)/2$. WIRE v2.2 puts both conditions into the three verifiers. The anchors carry $e_0$ and $f$; rule 2.2-a refuses anchors that break the quorum condition or give one key two names, and rule 2.2-b refuses',
     r'under one checkpoint cosigned by ⟦sv_witnesses_w⟧ of ⟦sv_witnesses_w⟧ witnesses (threshold ⟦sv_threshold_w⟧) lets two enforcement points accept different manifests: all ⟦sv_configs_w⟧ verifier configurations of WIRE v2.0 and v2.1 that we ran (Python, Java and Rust, the binaries first shipped, and two pinned runs) accept both. WIRE v2.2 puts both conditions into the three verifiers. The anchors carry $e_0$ and $f$; rule 2.2-a refuses anchors that break the quorum condition or give one key two names, so ⟦sv_witnesses_w⟧ witnesses with threshold ⟦sv_threshold_w⟧ tolerate $f=0$ only, and rule 2.2-b refuses',
     'PAGE', 'V22')
edit(M + '07_deployment.tex',
     r'is refused in ⟦v22_family⟧ of ⟦v22_family⟧ bundles, all accepted by v2.1, and in each of ⟦v22_pairs⟧ pairs of manifests of one epoch exactly one is accepted;',
     r'is refused in ⟦v22_family⟧ of ⟦v22_family⟧ bundles that v2.1 accepts, and of each of ⟦v22_pairs⟧ pairs of manifests of one epoch exactly one is accepted;',
     'PAGE')

edit_span(M + '10_discussion.tex', r'A decision point can stop reading an untrusted store as soon as the unread part', r'matter more than reading fewer pages.',
          r'A decision point can stop reading an untrusted store once the unread part cannot change the decision, and prove it to anyone holding the request and a signed manifest. Sealed headers with lifted masks make the stopping test sound for every combining family of XACML 3.0, AWS IAM and Cedar, and exact on bag-free cuts, ⟦exact_bf_pct⟧ of the cuts we observed. Exact stopping and minimum certificates are hard, so the verifier keeps the abstract test and the provers stay greedy; the offline one reaches the optimum in ⟦certopt_hits⟧ of ⟦certopt_cfgs⟧ configurations. Obligations, transparency logs, padding and bitemporal epochs fit the same scheme, and the Lean mechanization corrected the statements that needed it. On a real network latency grows with round trips, at about one round-trip time each, so caching index levels and deciding locally matter more than reading fewer pages.',
          'PAGE', 'F20', 'F32')
edit(M + '11_back.tex',
     r'The electronic supplementary material contains the full proof of Theorem~\ref{thm:complexity}, the catalogue of the mechanized theorems with their scope, the engine deviations with minimal reproductions, a summary of the Cert-Hier Wire Format v2.2 with the tests of its position and quorum rules, and the complete result tables of every experiment.',
     r'The ESM contains the full proof of Theorem~\ref{thm:complexity}, the catalogue of mechanized theorems, the engine deviations with minimal reproductions, the Cert-Hier Wire Format v2.2 with the tests of its position and quorum rules, and the complete result tables.',
     'PAGE')
edit(M + '09_evaluation.tex',
     r'about ⟦tls_cold_rtt⟧ round trips; the client reached the Internet through a VPN tunnel whose share of this cost we could not isolate.',
     r'about ⟦tls_cold_rtt⟧ round trips, part of which may be the VPN tunnel (Section~\ref{sec:discussion}).',
     'PAGE')

edit(M + '08_implementation.tex',
     r"refuted ⟦lean_cex_w⟧ of them, each by a theorem that builds the counterexample. They are the domain assumption of Theorem~\ref{thm:exact} (\Lean{theorem4\_needs\_satisfiable\_tests}), the remark that one occurrence per unread key implies bag-freeness (\Lean{theorem4\_pair\_needs\_both\_keys\_unread}), Theorem~\ref{thm:obl} under WIRE v2.0 (\Lean{theorem7\_v20\_needs\_ordered\_FA}), the tree form of Theorem~\ref{thm:complexity}(a) with an empty clause (\Lean{theorem3a\_tree\_needs\_nonempty\_clauses}), and Theorem~\ref{thm:binding} without the position rule (\Lean{split\_view\_without\_binding}).",
     r"refuted ⟦lean_cex_w⟧ of them, each by a theorem that builds the counterexample (ESM, Section~S2.3): the domain assumption of Theorem~\ref{thm:exact}, the remark that one occurrence per unread key implies bag-freeness, Theorem~\ref{thm:obl} under WIRE v2.0, the tree form of Theorem~\ref{thm:complexity}(a) with an empty clause, and Theorem~\ref{thm:binding} without the position rule.",
     'PAGE')
# (the OASIS URL keeps its own line: a URL broken inside "3.0" makes the Word/PDF number check differ)

edit(M + '09_evaluation.tex',
     r"Two lessons came from the measurement itself. Requests must be padded too: unpadded, the request size of GPMS carries ⟦a1_gpms_req_bits⟧ bits about the decision. And our first measurement had two decimal diagnostic headers, which multiplied the distinct padded sizes, the case that Theorem~\ref{thm:pad} excludes by fixed-width headers.",
     r"Requests must be padded too: unpadded, the request size of GPMS carries ⟦a1_gpms_req_bits⟧ bits about the decision, and the decimal diagnostic headers of our first measurement multiplied the distinct padded sizes, the case that Theorem~\ref{thm:pad} excludes.",
     'PAGE')
edit(M + '10_discussion.tex',
     r"{\it What a certificate is for.} A trusted engine with the policy in memory decides faster, and over a wide-area link a compressed policy costs about one epoch bundle. Certificates pay off when",
     r"{\it What a certificate is for.} A trusted engine with the policy in memory decides faster; certificates pay off when",
     'PAGE')
edit(M + '10_discussion.tex',
     r"Obligations, transparency logs, padding and bitemporal epochs fit the same scheme, and the Lean mechanization corrected the statements that needed it.",
     r"Obligations, transparency logs, padding and bitemporal epochs fit the same scheme.",
     'PAGE')

edit(M + '00_front.tex',
     r"for XACML 3.0 (six decision values, ten combining algorithms, obligations) and for AWS IAM and Cedar policies, over bitemporal stores",
     r"for XACML 3.0 (six decision values, ten combining algorithms, obligations) and for AWS IAM and Cedar, over bitemporal stores",
     'F9')
edit(M + '00_front.tex',
     r"Sealed headers bound what each unread subtree can still contribute, and a verifier accepts once one value remains.",
     r"Sealed headers bound what each unread subtree can contribute; a verifier accepts once one value remains.",
     'F9')
edit(M + '00_front.tex',
     r"Over a real link from Vietnam to Hong Kong, latency tracks round trips,",
     r"Over a real Vietnam to Hong Kong link, latency tracks round trips,",
     'F9')

edit(M + '07_deployment.tex',
     r'(threshold ⟦sv_threshold_w⟧) lets two enforcement points accept different manifests: all ⟦sv_configs_w⟧ verifier configurations',
     r'(threshold ⟦sv_threshold_w⟧) lets two enforcement points accept different manifests. All ⟦sv_configs_w⟧ verifier configurations',
     'F33')
edit(M + '08_implementation.tex',
     r'each by a theorem that builds the counterexample (ESM, Section~S2.3): the domain assumption of Theorem~\ref{thm:exact},',
     r'each by a theorem that builds the counterexample (ESM, Section~S2.3). They are the domain assumption of Theorem~\ref{thm:exact},',
     'F33')
edit(M + '08_implementation.tex',
     r'(folds, lifted masks, header modes, cuts, obligations, rule L, closure bags, the tier law) and on ⟦parity_u5c⟧ checks of the reductions,',
     r'(folds, lifted masks, header modes, cuts, obligations, rule L, closure bags, the tier law). A further ⟦parity_u5c⟧ checks cover the reductions,',
     'F33')
edit(S + '02_s2_lean.tex',
     r'The four legacy families agree with Appendix~C on the reported decision, not value for value; the closure-bag lemma needs no antisymmetry; the tier law',
     r'The four legacy families agree with Appendix~C on the reported decision, not value for value, and the closure-bag lemma needs no antisymmetry. The tier law',
     'F33')

# ------------------------------------------------------------------ phase 7D: the synthetic IAM requests among the
# threats to validity (F35, a U6 defect); room for a "Declaration of AI Use" (F36, a regression of U7 itself: the
# corrections above had used up the last page); see src/u7_ai_declaration_fit.py
edit(M + '10_discussion.tex',
     r"or when an auditor re-checks a decision later. The trusted computing base is a verifier of fewer than ⟦tcb_max_lines⟧ lines in each of three languages, with its core mechanized.",
     r"or when an auditor re-checks a decision. The trusted computing base is a verifier of under ⟦tcb_max_lines⟧ lines in each language, its core mechanized.",
     'F36')
edit(M + '10_discussion.tex',
     r"{\it Validity of the measurements.} The wide-area client ran over Wi-Fi through a VPN tunnel, and a fresh TLS connection cost about one round trip more than a direct path should; keep-alive results are not affected, cold ones may be pessimistic. The virtual machine has one physical core, which makes its tail latencies a property of CPU queueing at that size. UCI query instants are synthetic.",
     r"{\it Validity of the measurements.} Over the VPN tunnel of the wide-area client a fresh TLS connection cost about one extra round trip, so cold results may be pessimistic; keep-alive ones are unaffected. With one physical core, the virtual machine's tail latencies reflect CPU queueing. UCI query instants and the IAM requests of W4 are synthetic.",
     'F36', 'F35')
edit(M + '10_discussion.tex',
     r"The AWS IAM results rest on an interpreter of the documented semantics, not on calls to AWS; the Cedar results rest on the official engine.",
     r"The IAM results rest on an interpreter of the documented semantics, not on calls to AWS, and the Cedar results on the official engine.",
     'F36')
edit(M + '10_discussion.tex',
     r"{\it Engines.} The deviations of Section~\ref{sec:parity}, one of which lets a requester suppress an obligation, have to be modeled by any certificate scheme or differential test; the ESM gives minimal reproductions.",
     r"{\it Engines.} Any certificate scheme or differential test must model the deviations of Section~\ref{sec:parity} (one lets a requester suppress an obligation; see the ESM).",
     'F36')
# the back-matter section "Supplementary Material" repeats the last paragraph of the introduction ("The electronic
# supplementary material (ESM) holds ..."); it gives its place to the Declaration of AI Use
edit(M + '11_back.tex',
     "\\section*{Supplementary Material}\n\nThe ESM contains the full proof of Theorem~\\ref{thm:complexity}, the catalogue of mechanized theorems, the engine deviations with minimal reproductions, the Cert-Hier Wire Format v2.2 with the tests of its position and quorum rules, and the complete result tables.\n\n",
     "",
     'F36')


def sequence(skip=()):
    """The texts that the edits give, applied in order to the U6 originals; edits carrying a tag of `skip` are left
    out (src/u7_ai_declaration_fit.py uses this to rebuild the manuscript as it was before phase 7D)."""
    U6 = HERE.parent.parent / '06_u6_manuscript'
    texts, log, bad = {}, [], []
    for f, old, new, tags in E:
        if set(tags) & set(skip):
            continue
        if f not in texts:
            texts[f] = (U6 / f).read_text(encoding='utf-8')
        t = texts[f]
        if isinstance(old, tuple):
            _, a, b = old
            i, j = t.find(a), t.find(b)
            ok = t.count(a) == 1 and t.count(b) == 1 and i <= j
            old = t[i:j + len(b)] if ok else None
        else:
            ok = t.count(old) == 1
        if ok:
            texts[f] = t.replace(old, new)
            state = 'applied'
        else:
            state = 'ANCHOR NOT FOUND ONCE'
            bad.append((f, str(old)[:80]))
        log.append({'file': f, 'tags': list(tags), 'state': state, 'old': (old or '')[:160], 'new': new[:160]})
    return texts, log, bad


def run(apply=True):
    """Apply every edit in order to the U6 originals (06_u6_manuscript, read-only) and write the result into
    manuscript_src (apply) or compare it with what is there (check).  Each edit must match exactly once at its
    turn, so the sources of U7 are a function of the sources of U6 and of this list."""
    texts, log, bad = sequence()
    differ = []
    for f, t in texts.items():
        p = MS / f
        if apply:
            p.write_text(t, encoding='utf-8', newline='\n')
        elif p.read_text(encoding='utf-8') != t:
            differ.append(f)
    LOG.parent.mkdir(parents=True, exist_ok=True)
    LOG.write_text(json.dumps(log, indent=1, ensure_ascii=False), encoding='utf-8')
    print(f'{len(E)} edits over {len(texts)} files, {sum(1 for x in log if x["state"] == "applied")} applied in sequence'
          + ('' if apply else f'; files that differ from U6 + edits: {differ or "none"}'))
    for b in bad:
        print('  NOT FOUND', b)
    return 0 if not bad and not differ else 1


if __name__ == '__main__':
    sys.exit(run(apply=sys.argv[1:] != ['check']))
