# Audit of On convex holes in d-dimensional point sets

Boris Bukh, Ting-Wei Chao and Ron Holzman study how large an empty convex polytope must occur in sufficiently large point sets in general position. The proof map follows arXiv v2 and gives page links for both that edition and the eight-page journal article. The coverage ledger records SHA-256 digests for the preprint PDF, the source archive, its TeX member and the journal PDF. [Preprint](https://arxiv.org/abs/2007.08972v2) · [Published article](https://doi.org/10.1017/S0963548321000195) · [Proof map](README.md) · [Source records](coverage.json)

## Point configurations and digital nets

The geometric construction starts from a finite set of binary strings. It selects a point strictly inside a specified convex hull using successive prefix splits and widely separated coordinate heights. A sufficiently small perturbation puts the image in general position while preserving the strict interior witnesses and the number of points. Propositions 4 and 5 transfer this construction to exact and almost nets. The almost-net supply used in Theorem 6 comes from the portfolio's formalization of *Digital almost nets*. [Chart](ConvexHoles/HortonChart.lean) · [Theorem 11](ConvexHoles/TheoremEleven.lean) · [General-position perturbation and main bounds](ConvexHoles/MainBounds.lean) · [Digital almost nets](../arxiv-2102-12872/README.md)

Both clauses of Theorem 3 have been reconstructed for actual binary digital sequences. The proof constructs a tower of function fields, bounds the genera, evaluates functions at places with the required residue fields and assembles the binary digit maps. The resulting bounds imply Theorem 1 for every $d\ge3$, the refined exponent and the bound in infinitely many dimensions. The Riemann–Roch step uses Guanghao Li's coordinate-free Lean development at revision `dbca5beed1da77e2ecd1eec207d0451fa57e8aa6`, released under Apache 2.0. [Xing and Niederreiter, 1995](https://doi.org/10.4064/aa-73-1-87-102) · [Tower theorem](ConvexHoles/XingNiederreiter.lean) · [Geometric consequences](ConvexHoles/XingNiederreiterConsequences.lean) · [Riemann–Roch source](https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6)

## Counts of empty polytopes

The §3 recurrence projects from a chosen vertex, counts holes in the larger projected half and bounds how many times each lifted hole was counted. The higher-dimensional estimates use planar bounds for triangles, quadrilaterals, pentagons and hexagons, as well as Valtr's lower bound in an intermediate dimension. The hexagon proof uses consecutive occupied sectors in an actual minimal planar configuration. It establishes the existence of a six-hole and hence the lower bound $\Omega(n^{d-1})$ for holes with $d+4$ vertices for every $d\ge2$. [Count recurrence](ConvexHoles/CountGrowth.lean) · [Valtr's lower bound](https://doi.org/10.1016/0012-365X(92)90665-3) · [Valtr's geometric consequences](ConvexHoles/ValtrConsequences.lean) · [Planar hexagon and its consequence](ConvexHoles/HexagonGuaranteed.lean)

The pentagon proof follows Aichholzer and coauthors. A point set is split into two separated color classes. The critical-island reduction compares the sizes of the classes after selecting the rightmost interior point of one class. At six left points the proof keeps all six and the first five right points in separating order. For a short fan it retains six left points, including the two endpoints of the populated sector, and shows how a hole in the restriction gives a hole in the original set. The finite cases use orientation signs and reverse unit propagation. Lean verifies the geometric meaning of the sign conditions and the logical consequences of the certificate rows. [Aichholzer et al., §§2–5](https://arxiv.org/pdf/1703.05253v3#page=4) · [Six-left count](ConvexHoles/CriticalSixLeft.lean) · [Short fan](ConvexHoles/CriticalSmallFan.lean) · [Critical-island endgame](ConvexHoles/CriticalEndgame.lean) · [Certificate checker](ConvexHoles/SignatureRup.lean)

The planar proof yields a divided empty pentagon whenever both separated color classes have at least five points and neither class is in convex position. A balanced partition and recurrence then give the logarithmic factor. Applying the dimension recurrence gives the stated lower bound for holes with $d+3$ vertices. [divided_pentagon](ConvexHoles/PentagonGuaranteed.lean#L14) · [planar_pentagon_lower](ConvexHoles/PentagonGuaranteed.lean#L19) · [d_plus_three_hole_count](ConvexHoles/PentagonGuaranteed.lean#L23)

Supporting declarations for the planar count are grouped by their use in the proof.

- Sector geometry and empty-polygon extension. [divided_sector_empty](ConvexHoles/PolygonSector.lean#L114) · [monochrome_sector_empty](ConvexHoles/PolygonSector.lean#L173) · [extend_hole](ConvexHoles/HoleExtension.lean#L31) · [leftmost_wedge_quadrilateral](ConvexHoles/WedgeGeometry.lean#L59) · [wedge_triangle_of_no_pentagon](ConvexHoles/WedgeComparison.lean#L56)
- Wedge indices and finite bounds. [sum_wedge_occupants](ConvexHoles/WedgeOrder.lean#L75) · [upper_wedge_boundary](ConvexHoles/WedgeEnds.lean#L29) · [lower_wedge_boundary](ConvexHoles/WedgeBoundary.lean#L10) · [wedge_run_sum](ConvexHoles/WedgeRuns.lean#L16) · [geometric_wedge_from_finite](ConvexHoles/SignatureWedgeBounds.lean#L62)
- Critical configurations. [critical_no_double_run](ConvexHoles/SourceDoubleRun.lean#L96) · [critical_left_count](ConvexHoles/CriticalLeftCount.lean#L12) · [critical_right_count](ConvexHoles/PropositionTwentyTwo.lean#L12) · [large_critical_divided](ConvexHoles/PentagonStructure.lean#L13)
- Planar and dimensional recurrences. [pentagon_source_lower](ConvexHoles/PentagonGrowth.lean#L75) · [d_plus_three_from_pentagons](ConvexHoles/HoleCountEstimates.lean#L19)

## Finite certificates

The finite orientation problems were encoded independently and solved locally with CaDiCaL. The generator retained clauses needed for the contradiction, recorded the ordered unit-propagation hints and matched the original clauses to geometric theorems. During a source build Lean reads the nine binary tables and reconstructs proofs of the implications. The finite-case declarations are collected in one module. Claim 12.3 has a separate proof written as Lean implications. [Finite cases](ConvexHoles/CertifiedSmallCases.lean) · [Geometric realization](ConvexHoles/SignatureWedgeBounds.lean) · [Proof reconstruction](ConvexHoles/SignatureRup.lean) · [Claim 12.3](ConvexHoles/FirstStepTurn.lean)

The following checksums were recomputed from the package files. Together the files contain 25,133,128 bytes.

| Used result | Relative file | Bytes | SHA-256 |
|---|---|---:|---|
| Ten-point empty pentagon for the five-versus-five base case | `certificates/abh10-10-0.signcert` | 1,236,538 | `87d0bc637bc277b5893f3f185fa868503955b43cf10ecb0ecdc7320b3779b29d` |
| Lemma 14 with five left and six right points | `certificates/abh14-5-6.signcert` | 1,922,027 | `064a9acc0c0fb6150d4eaa2f7a0e3a2d993f9849f05762227df4d9ce4dd1fe2f` |
| Lemma 15 with five left and four right points | `certificates/abh15-5-4.signcert` | 699,578 | `749b4bc41879528a413ecfcbabb1d19d4c040583a489f7dd1f0435be7c3d0d30` |
| Lemma 15 with five points on each side | `certificates/abh15-5-5.signcert` | 2,914,220 | `2eb6fd45a1e6eebb69dc014779754dcfd766a837a1a40c0fe5163a13a4bb618e` |
| Lemma 16 with six left and five right points | `certificates/abh16-6-5.signcert` | 14,625,205 | `5168c6d89b82fe79367e4159d414563418984ae9e93985678f7ecf2a3d7f0cf0` |
| Lemma 17 with six left and four right points | `certificates/abh17-6-4.signcert` | 2,396,779 | `f829ba1f72b01d4a758c2692f3f4c71fd96afb65d21cb68027a6780d62f2ef77` |
| Adjacent pair of occupied wedges | `certificates/adjacent-wedges-4-5.signcert` | 96,612 | `f49c094776dc3ce06007e7a1e5cbc920db21537dd9ffad981e2a734919447759` |
| Reflex terminal pair in a critical configuration | `certificates/critical-reflex-wedges.signcert` | 50,135 | `cf8a3db302ad68b466c423adbfc9d9f668113e11634553ab2e6b2c3e8c53d039` |
| Five-versus-six one-cone test for Lemma 18(i) | `certificates/vertex-cone-5-6.signcert` | 1,192,034 | `74a2a71380d2a95549aa806f2dc61575bb5a4e4d7f4c519f6b7b29c20831bed7` |

## Scope of the correction

Theorem 1 holds as stated. The Section 3 guarantee of a $2^d$-hole holds for the constructed points in general position. Collinear subsets show why a hypothesis is needed. [Section 3, arXiv v2](https://arxiv.org/pdf/2007.08972v2#page=8) · [General-position theorem](ConvexHoles/ChartHole/StageInduction.lean#L86) · [Collinear counterexample](ConvexHoles/OmittedRemark.lean#L76) · [Errata](ERRATA.md)

The paper omits the argument for the constructed points. The independent proof applies Lemma 7(b) to the binary coordinate grid, then inducts on dimension. At a split with two sufficiently large children it lifts a hole from each horizontal projection. If every split has a small child, it uses the order of the discarded children to find a convex chain whose hull is empty relative to the input. The resulting size threshold depends only on the dimension under general position. The separate exponential-hole question for arbitrary general-position sets remains a conjecture in the ledger. [Height estimate](ConvexHoles/ChartHole/Scale.lean#L12) · [Lifting from two children](ConvexHoles/ChartHole/GridForkVerified.lean#L13) · [Convex chain](ConvexHoles/ChartHole/CombChain.lean#L11) · [Proof](CHART-HOLE.md) · [Conjecture](ConvexHoles/Questions.lean#L13)

## Verification

The 12 numbered entries were compared with the source and their compiled declarations were inspected under Lean 4.31.0. This included both sequence-existence bounds, the constructed point configurations and the source-level quantifiers in the main theorem. Independent Codex agents also reviewed the transitive axiom reports for the planar hexagon guarantee and the two small critical configurations used in the pentagon proof. The reports contained only `propext`, `Classical.choice` and `Quot.sound`. The proof map gives the status of each substantive unnumbered entry separately. [Theorem correspondence](README.md) · [Source reviews](coverage.json)


The canonical Lean 4.31.0 axiom audit checked the two color comparisons, the critical configuration reduction, the divided-pentagon theorem, the planar lower bound, and its higher-dimensional consequence. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Reproduced verification

Lean 4.31.0 verified the package at revision `bb82cf151`. The dependency lock matched all 11 Git checkouts. The verifier checked 166 named declarations, audited the transitive axioms of every local declaration, checked both refutations against their recorded propositions and replayed all 461 production modules in Lean’s kernel. The audit admitted `propext`, `Classical.choice` and `Quot.sound`. The package also passed in the portfolio run covering all 8 published papers. [Tested revision](https://github.com/william851119/formalized-papers/commit/bb82cf15163b992743c1a4d5b307ac960b295e4a) · [Source ledger](coverage.json)

```sh
python scripts/test_verifier.py arxiv-2007-08972
python scripts/verify.py arxiv-2007-08972 --fetch-cache
python scripts/verify.py --update-status
```

## Section 3 general-position verification

The December 7, 2026 local verification built the package entry point and the new theorem with Lean 4.31.0 and checked all 11 dependency pins. The axiom audit checked every declaration in the 27 new modules. LeanChecker replayed all 27. The concluding theorem depends on `propext`, `Classical.choice` and `Quot.sound`. An explicit type check confirmed that the threshold precedes both the word length and the choice of subset, and that emptiness is measured against the entire input. [Theorem](ConvexHoles/ChartHole/StageInduction.lean#L86) · [Stronger closed-hull result](ConvexHoles/ChartHole/StageInduction.lean#L36)

Run `python scripts/verify.py arxiv-2007-08972` from the repository root to build the package, audit its declarations and replay its proofs. [Tested revision](https://github.com/william851119/formalized-papers/commit/24f2aeb11af74eb17069f87ebf023568482a54d8)

## The printed dimension-five bound

The independent proof uses the paper’s binary $(1,4)$-sequence. Fix the last tail digit and index the other three digits by the vertices of a cube. In a half-bin, the counts on each edge sum to two. In a quarter-bin, the counts on each face sum to two. These equations force each quarter to contain at most one point of any prescribed tail label. This improves the good-set parameter to 61. Theorem 11 and the general-position perturbation then give arbitrarily large five-dimensional sets with hole size at most $16\cdot61=976$, proving the printed $h(5)\le988$. [Cube count](ConvexHoles/QuarterCube.lean#L18) · [Exact net](ConvexHoles/QuarterCounts.lean#L90) · [Geometric conclusion](ConvexHoles/DimensionFiveImproved.lean#L12)

On December 8, 2026, Lean 4.31.0 rebuilt the archived package from the cited source commit, checked all 11 dependency pins, and replayed all 494 local modules in the kernel. A separate type check applied the endpoint directly to the proposition `ConvexHoles.guaranteedSize 5 ≤ 988`. Its transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Tested source revision](https://github.com/william851119/formalized-papers/commit/6c19f247b92cf570a5bffd9d66d9d891226760c8)
