# Status at 2026-12-06

The catalogue cross-checks 27 works against the author’s research page, the arXiv author index and independent bibliographic records. It groups preprints with journal versions and records 26 full-text checksums. Exhaustiveness is open. Every catalogue row outside the active package remains in the work queue.

## Rainbow triangles

This five-page paper was chosen first because its key lemma is self-contained and the entire source, including its diagrams, is accessible at a fixed version. The Lean package proves Lemma 2.1, the injection from six labeled vertices into a green neighbor, two ordered blue neighbors and an unordered red edge. It also proves that each unordered rainbow triangle has a unique color-based ordering. [Package](papers/arxiv-2407-14084/) · [Full claim ledger](papers/arxiv-2407-14084/coverage.json)

The ledger tracks one minor source typo separately from the mathematical theorems. [Location and exact correction](papers/arxiv-2407-14084/ERRATA.md)

The package proves Theorem 1.1 by the paper's entropy argument. From a uniformly chosen rainbow triangle, it draws a blue neighbor of the vertex opposite red. It constructs the second triangle conditionally independently given the same unordered blue edge. The injection preserves the conditional entropy in (2.2). The green pair has at most twice as many values as there are green edges, giving the factor two in the final bound. The proof handles zero triangles before taking logarithms. Restriction to incident vertices permits arbitrarily many isolated vertices. A second proof uses finite counting. [Entropy proof](papers/arxiv-2407-14084/Rainbow/Entropy/SourceProof.lean) · [Counting proof](papers/arxiv-2407-14084/Rainbow/MainBound.lean)

The source contains 25 obligations. Lean verifies 24 as written. For the remaining page-2 membership assertion, Lean proves its negation and verifies the corrected coordinate order used on page 3. Section 3 poses an open research direction. The paper has no appendix. [Claim ledger](papers/arxiv-2407-14084/coverage.json) · [Proof and fidelity audit](papers/arxiv-2407-14084/AUDIT.md)

A fresh checkout of `9ee0f60` rebuilt and kernel-replayed all 23 paper modules. The audit checked 129 ledger declarations and all transitive axiom dependencies. [Tested revision](https://github.com/william851119/formalized-papers/commit/9ee0f601b8d40de31b175e33e2456455481effec)

## Work queue

1. Develop an independent formalization of the affine-subspace statistics paper. In arXiv:2607.25920v1 §2.1 the restriction-rank count allows an arbitrary surjection. Preserve this generality and record the singleton conjecture as open. A separate external project specializes the restriction-rank calculation to a coordinate projection. [External formalization](https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920)
2. Develop independent proofs for the Nikodym and finite-field Kakeya papers at fixed mathematical source versions. Retain the registered external implementations for attribution and later comparison. [External Nikodym formalization](https://github.com/ShengtongZhang-alt/Nikodym/tree/0cd3550000630f4653fac67db43c2d264a0ca426) · [External Kakeya formalization](https://github.com/yooeonwoo/kakeya-finite-lean/tree/98c3dce17c900edea26a1c29c7747f7aad519b00)
3. Complete the other queued papers, comparing journal and arXiv versions before choosing a target, particularly for the corrected joints and VC-dimension papers. [Catalogue](catalogue.json)
4. **Last in the portfolio** is the Du–Chao–Yeh graph-polynomial paper, *Several improved asymptotic normality criteria and their applications to graph polynomials*. When the other 26 papers are finished, obtain the full text through the authors or licensed access and check the notice on that version. The publisher preview and Crossref record establish no public ShareAlike grant. [Journal article](https://doi.org/10.1016/j.disc.2022.113303) · [Catalogue and rights review](catalogue.json)
