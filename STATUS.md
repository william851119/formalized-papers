# Status at 2026-12-06

The catalogue cross-checks 27 works against the author’s research page, the arXiv author index and independent bibliographic records. It groups preprints with journal versions and records 26 full-text checksums. Exhaustiveness is open. Every catalogue row outside the active package remains in the work queue.

## Rainbow triangles

This five-page paper was chosen first because its key lemma is self-contained and the entire source, including its diagrams, is accessible at a fixed version. The Lean package proves Lemma 2.1, the injection from six labeled vertices into a green neighbor, two ordered blue neighbors and an unordered red edge. It also proves that each unordered rainbow triangle has a unique color-based ordering. [Package](papers/arxiv-2407-14084/) · [Full claim ledger](papers/arxiv-2407-14084/coverage.json)

The sentence on p. 2 immediately after the definition of the target reverses the first two coordinates. A three-vertex example refutes that order. The corrected order actually used on p. 3 is proved separately. This discrepancy leaves the printed assertion blocked.

The formalized local factors and integer edge-weight calculation advance a second, counting-based route to Theorem 1.1. The finite cardinality identities connecting these calculations to T, R, G and B are outstanding. The main inequality and the source’s entropy construction, chain rules and bounds remain open in the ledger.

## Work queue

1. Complete the rainbow-triangle finite counting bridge. In parallel, formalize the conditional sampling law and entropy identities from §§2.1–2.2, including the case of no rainbow triangles before taking logarithms.
2. Audit the existing formalization for the affine-subspace statistics paper. The upstream lower-bound file specializes a source intermediate result to a coordinate projection. In arXiv:2607.25920v1 §2.1 the restriction-rank count allows an arbitrary surjection. Prove the change-of-basis transport or find it upstream. Inventory the singleton conjecture separately as open. The upstream claims have only a source-level comparison here. [Pinned upstream project](https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920)
3. Audit the registered Nikodym and finite-field Kakeya developments at their original pins, establish exact source coverage and inspect transitive axioms before importing results. [Nikodym code](https://github.com/ShengtongZhang-alt/Nikodym/tree/0cd3550000630f4653fac67db43c2d264a0ca426) · [Kakeya code](https://github.com/yooeonwoo/kakeya-finite-lean/tree/98c3dce17c900edea26a1c29c7747f7aad519b00)
4. Obtain the full text of the Du–Chao–Yeh graph-polynomial normality paper for a mathematical ledger. Only the publisher preview and public metadata were located. For the remaining entries, collate journal and arXiv versions, particularly the corrected joints and VC-dimension papers, before fixing a formalization target. [Catalogue](catalogue.json)
