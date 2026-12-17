Dr. Duc-Hieu Nguyen
Academy of Cryptography Techniques
Hanoi 12510, Vietnam
ndhieu@actvn.edu.vn

December 14, 2026

Prof. Dr. Sci. Ngoc Thanh Nguyen
Editor-in-Chief, Vietnam Journal of Computer Science
Wroclaw University of Science and Technology, Poland

Dear Professor Nguyen,

On behalf of my co-authors, Ba-Sang Nguyen, Quoc-Trung Bui, Van-Thanh Do, Anh-Vu Nguyen, and Nhu-Dat Do, I submit the manuscript “Certifying Access Decisions from Partial Evidence in Hierarchical and Bitemporal Policy Stores” for consideration as a research article in the *Vietnam Journal of Computer Science*, section Information systems and knowledge engineering. The manuscript has ⟦main_pages⟧ pages in the journal’s LaTeX style, with ⟦main_figures⟧ figures, ⟦main_tables⟧ tables and ⟦main_refs⟧ references.

A decision point that reads a large policy store page by page may stop once nothing unread can change its answer. The manuscript certifies such stops to a third party for XACML 3.0, AWS IAM and Cedar policies in bitemporal stores published as signed epochs. Its main results are:

1. a repaired header rule: the rule of earlier versions of this design certified false Permits for ⟦boundary_pct⟧ of requests with AWS IAM permissions boundaries, and the repaired rule made no error on ⟦iam_evals⟧ IAM and ⟦cedar_evals⟧ Cedar evaluations;
2. the complexity of stopping: exact stopping is coNP-complete and minimum certificates are NP-complete, yet the linear-time test of the verifier is exact on bag-free cuts, ⟦exact_bf_pct⟧ of the cuts in our traces;
3. a Lean 4 mechanization of all ⟦lean_main⟧ main results (⟦lean_theorems⟧ theorems, none left unproved; the hardness of the source problems is cited), which refuted ⟦lean_cex_w⟧ statements of an earlier version, among them a split-view attack on the transparency profile that the wire format v2.2 now closes in all three verifiers;
4. three independent verifiers that agree on ⟦mutants⟧ adversarial mutants, and an evaluation on real policy histories and over a real link from Vietnam to Hong Kong, where latency grows with round trips, not pages.

The manuscript also states its limits: over a wide-area link a certificate pays for verifiability and for keeping the policy in the store, not for speed.

The Electronic Supplementary Material (⟦esm_pages⟧ pages) gives the full proofs of the complexity results, the catalogue of the mechanized theorems with the axiom audit, the deviations of two XACML engines with minimal reproductions, a summary of the wire format and the complete result tables; we ask that it be published online with the article.

We confirm that the manuscript is original work, has not been published previously, and is not under consideration for publication elsewhere. All authors have read and approved the submission, and we declare no conflict of interest.

Thank you for considering our manuscript.

Sincerely,

Dr. Duc-Hieu Nguyen
Corresponding Author, on behalf of all authors
Academy of Cryptography Techniques, Hanoi 12510, Vietnam
ndhieu@actvn.edu.vn
