# Verification and fidelity record

A December 8, 2026 Git comparison confirmed that the current Lean sources, compiler pin, Lake configuration, dependency lock and claim ledger match revision `b3422246577c97160d061db81d88cdf67474450d`. Both the entropy proof and the counting proof passed the Linux build, transitive axiom audit and kernel replay at that revision. [Verified revision](https://github.com/william851119/formalized-papers/commit/b3422246577c97160d061db81d88cdf67474450d) · [Linux verification](https://github.com/william851119/formalized-papers/actions/runs/48001366414)

## Reproduced entropy proof

On December 6, 2026 a fresh Windows clone of code revision `9ee0f601b8d40de31b175e33e2456455481effec` passed `python scripts/verify.py --fetch-cache`. The checkout started without paper build artifacts. It reused the external dependency cache, and the verifier checked all 12 dependency repositories against the Lake manifest. Lake rebuilt all 23 paper modules, the axiom audit checked all their local declarations and reported 129 ledger declarations, and Lean's bundled checker replayed all 23 modules. The checkout remained clean. [Tested code](https://github.com/william851119/formalized-papers/commit/9ee0f601b8d40de31b175e33e2456455481effec)

The working checkout also passed `python scripts/verify.py --inspect --fetch-cache --update-status` and the isolated `python scripts/test_verifier.py arxiv-2407-14084` tests. These accepted an ordinary proof, rejected an admitted proof and a transitive unsupported axiom, and rejected a theorem of the wrong type as a purported refutation. The source proof's compiled dependencies include the constructed experiment and entropy bound. It is independent of the alternative counting proof. The final ledger records 24 claims checked as printed and one documented correction. [Claim ledger](coverage.json) · [Correction and its proof](ERRATA.md)

## Source and proof correspondence

The formalization targets the five-page preprint arXiv:2407.14084v1. The claim inventory covers the five pages, including the mathematical content of Figures 1–5, both numbered results, the intermediate entropy identities and the concluding research direction. The formalized original and corrected statements for the coordinate-order issue have separate ledger rows. [Versioned paper](https://arxiv.org/pdf/2407.14084v1) · [Claim ledger and PDF checksum](coverage.json) · [Errata](ERRATA.md)

Codex agents compared each accepted source claim with the paper and inspected elaborated Lean types, including implicit arguments. Reviewers examined the defining predicates and maps when the names or types alone could hide a discrepancy. Individual reviews are recorded in the ledger. An independent human or author review remains outstanding.

| Section | What the statement review checked |
| --- | --- |
| §1 | The graph is simple and undirected. Its edge type identifies endpoints up to order and its triangle type consists of three-element vertex sets with all three colors. Both final proofs quantify over the actual counts. The finite-support argument permits an arbitrary ambient vertex type with finite color classes. |
| §2.1 | The triangle marginal is uniform. On a positive triangle fiber, the conditional probability of each eligible blue neighbor is the reciprocal of the blue degree. The added vertex and the original opposite red edge are conditionally independent given the root. Resampling occurs over the same unordered edge. Each copy has the required law, and the two are conditionally independent given that edge. |
| §2.1, entropy identities | The chain rules use the unordered blue edge and the unique root of the first triangle. Both copied triangle variables occur with their specified conditioning. The source-facing statements use base two. The two sides of (2.1) were checked against the versioned display. |
| §§2.2–2.3 | For each branch the output of `encode` was compared with Figures 3–5. The root is arbitrary, the two blue-neighbor slots are ordered, and the red edge is unordered. The inverse recovers the input. For (2.2) the copied triangle remains unordered on the left and the red edge on the right. Permuting the first two variables in the subsequent entropy split preserves their joint conditional entropy. |
| §2.2, conclusion | Each of the two encoded blue neighbors lies in the correct root fiber. Conditional subadditivity bounds the encoded tuple. The ordered green-edge support has cardinality $2G$. The red and blue edges have unoriented supports of cardinalities $R$ and $B$. Uniformity gives $H(\Delta)=\log_2 T$. The logarithmic proof uses $T>0$ and the zero case is separate. |
| Alternative derivation | The paper's injection gives a local inequality in rooted triangle counts and color degrees. Finite incidence sums and a weighted integer Cauchy–Schwarz inequality give a second Lean proof of the original count bound. |

## Kernel and dependency audit

The toolchain is Lean 4.28.0, upstream commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`. The Lake manifest pins Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and PFR `761a18c8d30f1c0ab88e6b04983d6021c8b24257`. PFR supplies the entropy, conditional entropy and conditional independent copy results. It uses natural logarithms. The source-facing identities convert these to bits by division by $\ln 2$. [Lake inputs](lakefile.toml) · [Locked revisions](lake-manifest.json)

The repository verifier builds all paper modules, inspects declarations in their compiled environments, checks theorem and module ownership, checks recorded refutations against the negation of their specified propositions and replays the modules using the Lean kernel. Its transitive axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`. Kernel replay uses Lean's checker implementation. [Verifier](../../scripts/verify.py) · [Verification instructions](README.md#source-and-verification)

Separate inspections of the elaborated declarations with `#check @…` and `#print axioms` compared the source experiment, the copy law, both chain rules, the single-draw identity, (2.1), (2.2), the conditional domination estimate, the final logarithmic inequality, and the formal negation of the printed membership statement. These inspected entropy results depend on all three allowed axioms. The graph, its basic color and support predicates, and the deterministic corrected-membership lemma use none. The key injection and its injectivity proof use all three.

## Earlier reproduced checkpoint

Revision `7664e6f5e4414dc20e2e417c2c3f4533db5bde76` contains the earlier ten-module counting proof. A fresh Windows checkout built that package on December 6, 2026. A clean Linux Actions runner ran `python3 scripts/test_verifier.py` and `python3 scripts/verify.py --fetch-cache`. The audit checked the nine Git revisions in that checkpoint's lockfile, compiled declaration dependencies, and kernel replay of all ten modules. [Linux proof and fixture run](https://github.com/william851119/formalized-papers/actions/runs/47696008356) · [Coverage run](https://github.com/william851119/formalized-papers/actions/runs/47696008205)
