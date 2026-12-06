# Status at 2026-12-06

The catalogue cross-checks 27 works against the author’s research page, the arXiv author index and independent bibliographic records. It groups preprints with journal versions and records 26 full-text checksums. Exhaustiveness is open. Every catalogue row outside the active package remains in the work queue.

## Rainbow triangles

This five-page paper was chosen first because its key lemma is self-contained and the entire source, including its diagrams, is accessible at a fixed version. The Lean package proves Lemma 2.1, the injection from six labeled vertices into a green neighbor, two ordered blue neighbors and an unordered red edge. It also proves that each unordered rainbow triangle has a unique color-based ordering. [Package](papers/arxiv-2407-14084/) · [Full claim ledger](papers/arxiv-2407-14084/coverage.json)

The ledger tracks one minor source typo separately from the mathematical theorems. [Location and exact correction](papers/arxiv-2407-14084/ERRATA.md)

The counting proof of Theorem 1.1 uses the paper's injection, the finite cardinalities of its domain and codomain, and Cauchy–Schwarz on the blue edges. Each triangle and edge is counted as an unordered set. The reduction to incident vertices permits arbitrarily many isolated vertices. The entropy construction, chain rules and entropy bounds in the published argument still require their own proofs. [Theorem 1.1](papers/arxiv-2407-14084/Rainbow/MainBound.lean)

The initial five-module checkpoint at `cd2a1e4cb9263ea1962df2a3308dc55f5faaa107` passed the root verifier from a fresh Windows checkout. Linux CI passed both the verifier fixtures and the compiled proof audit. [Proof audit](https://github.com/william851119/formalized-papers/actions/runs/47694547825) · [Coverage check](https://github.com/william851119/formalized-papers/actions/runs/47694547838)

## Work queue

1. Formalize the conditional sampling law and entropy identities from §§2.1–2.2, including the case of no rainbow triangles before taking logarithms. Keep the checked counting proof of the numerical inequality distinct in the ledger.
2. Audit the existing formalization for the affine-subspace statistics paper. The upstream lower-bound file specializes a source intermediate result to a coordinate projection. In arXiv:2607.25920v1 §2.1 the restriction-rank count allows an arbitrary surjection. Prove the change-of-basis transport or find it upstream. Inventory the singleton conjecture separately as open. The upstream claims have only a source-level comparison here. [Pinned upstream project](https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920)
3. Audit the registered Nikodym and finite-field Kakeya developments at their original pins, establish exact source coverage and inspect transitive axioms before importing results. [Nikodym code](https://github.com/ShengtongZhang-alt/Nikodym/tree/0cd3550000630f4653fac67db43c2d264a0ca426) · [Kakeya code](https://github.com/yooeonwoo/kakeya-finite-lean/tree/98c3dce17c900edea26a1c29c7747f7aad519b00)
4. Obtain the full text of the Du–Chao–Yeh graph-polynomial normality paper for a mathematical ledger. Only the publisher preview and public metadata were located. For the remaining entries, collate journal and arXiv versions, particularly the corrected joints and VC-dimension papers, before fixing a formalization target. [Catalogue](catalogue.json)
