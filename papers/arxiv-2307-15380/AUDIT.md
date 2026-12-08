# Verification

The statement numbers refer to Ting-Wei Chao and Hung-Hsun Hans Yu’s *Tight Bound and Structural Theorem for Joints*, arXiv v3, 22 December 2023. The 42-page PDF has SHA-256 `24d4017ef5baa5ae8aa58de80caba4465978583ed1f03aa6a8f6b2fc89a1cbac`. The authors list the article as accepted by the *American Journal of Mathematics*. The concordance uses the versioned preprint. [arXiv](https://arxiv.org/abs/2307.15380v3) · [Author’s publication list](https://sites.google.com/view/hunghsun-hans-yu/research) · [Statement ledger](coverage.json)

## Proofs

**Lines and equality.** The sharp line bound uses Hasse derivatives, a dimension count for polynomial vanishing, a volume estimate for the priority polytopes and equalization of the line-incidence scores. The structural theorem recovers hyperplanes from the derivatives of a separating polynomial. Equality propagates their directions across shared lines. At a single joint the classification follows directly. Both arguments work over arbitrary fields, interpreting restriction to a line as a polynomial identity. [Sharp bound](https://github.com/william851119/formalized-papers/blob/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379/KKEntropy/Joints/LineCount.lean) · [Equalization](TightJoints/Equalization.lean) · [Structural theorem](TightJoints/Structural/Main.lean)

**Stopping times.** The formalization distinguishes the number of completed visits from the signed lower bound proposed for the weighted tests. It proves the original upper estimate at a convergent stopping fraction and the exact volume for the modified tests. It also checks a counterexample for the printed equality with the original definition. The point and line multiplicity bounds follow from the larger set of signed tests. [Original tests](TightJoints/StoppingVolume.lean) · [Counterexample](TightJoints/GridFailure.lean) · [Signed vanishing](TightJoints/SignedConsequences.lean) · [Signed volume](TightJoints/SignedVolume.lean)

**Curves.** An irreducible curve has a prime defining ideal and a linear Hilbert polynomial with positive leading coefficient. The marked points are regular and the selected tangent vectors at each joint are linearly independent. The formalization constructs jets at these points, proves the Bézout bound by intersection multiplicities, and balances a restriction of maximal density. Sparse curves in a restriction can be replaced by tangent lines. [Point jets](TightJoints/Curves/DirectionalJet.lean) · [Bézout estimate](TightJoints/Curves/Intersection.lean) · [Geometric balancing](TightJoints/Curves/GeometricBalance.lean) · [Sharp curve bound](TightJoints/Curves/Main.lean)

**Varieties.** Multiplicities count labeled copies. Local jets use the coordinate ring, and their ranks are compared against the Hilbert function. The entropy multiplicity maximizes a continuous function over probability laws on actual transverse choices at a joint. The same factorial constant is sharp for packing multiplicity. Positive integral weights are realized by independent copies and continuity extends the proof to nonnegative real weights. [Local jets](TightJoints/Varieties/Infinitesimal.lean) · [Local multiplicities](TightJoints/EntropyMultiplicity.lean) · [Sharp constants](TightJoints/GeometryBound.lean) · [Weighted bound](TightJoints/WeightedLimit.lean)

**Partial shadows and projected flats.** The minimum partial shadow is a minimum over finite families. The numerical bound includes the endpoint $k=r$. Equality is characterized for $k<r$. The projected-flat constructions use actual affine flats, with independent tangent directions checked at the marked points. For the three pairwise disjoint edge families intended in Section 7.4, the rainbow-triangle inequality gives the upper bound and a coloring of $K_4$ gives equality. [Partial shadows](TightJoints/SetTheory/PartialBound.lean) · [Geometric constructions](TightJoints/SetTheory/Flats.lean) · [Sharp triangle constant](TightJoints/SetTheory/ConstructionsColors.lean#L55) · [Corrections](ERRATA.md)

## Sources

- The package uses independent formalizations of Hasse derivatives and the prior joints and shadow arguments. Each dependency is pinned to a Git revision. [Companion entropy paper](https://arxiv.org/abs/2307.15379v3) · [Pinned Lean dependency](https://github.com/william851119/formalized-papers/tree/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379) · [Lock file](lake-manifest.json)
- The source uses the polynomial vanishing argument of Yu and Zhao and the local derivative and allocation arguments of Tidor, Yu and Zhao. The required results are proved from polynomial and linear algebra in Lean. [Joints Tightened](https://arxiv.org/abs/1911.08605) · [Joints of Varieties](https://doi.org/10.1007/s00039-022-00597-5)
- The set constructions and their shadow counts are compared with the source of the partial-shadow problem. [Bollobás and Eccles](https://doi.org/10.1017/S0963548314000790)
- Source text by Ting-Wei Chao and Hung-Hsun Hans Yu. The Lean code gives independent proofs and records corrections to arXiv v3. The source and the original Lean code use CC BY-NC-SA 4.0. [Source license notice](https://arxiv.org/abs/2307.15380v3) · [Code license](../LICENSE)

## Reproduction

The package pins Lean 4.31.0. From the repository root, the command below builds the package, checks the declarations and the negative certificates, prints the elaborated statements and replays each local module in the kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The statement comparisons were performed by Codex. [Reference checks](../../scripts/verify.py) · [Toolchain](lean-toolchain)

```sh
python scripts/verify.py arxiv-2307-15380 --fetch-cache --inspect
```

Lean replayed all 211 package modules from a clean checkout of the source revision. The declaration checks, refutation checks and transitive axiom audit also passed. [Verified source revision](https://github.com/william851119/formalized-papers/commit/6bbd9426c5882b04ec13c13d7c90433790ef33d3)
