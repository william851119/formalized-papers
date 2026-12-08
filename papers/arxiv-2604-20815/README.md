# A dichotomy for hypergraph Zarankiewicz problems on axis-parallel boxes

Ting-Wei Chao, Zichao Dong, Hong Liu, Xichao Shu and Shuaichao Wang. Statement and page numbers follow arXiv v1. [arXiv](https://arxiv.org/abs/2604.20815v1) · [Paper PDF](https://arxiv.org/pdf/2604.20815v1)

<!-- coverage:start -->

**Coverage** — Done · In the 2-coherent case, the construction works for all $n \ge n_0(t)$. [Errata](ERRATA.md)

<!-- coverage:end -->

**Our formalization**<br>
Theorem 1.1 distinguishes direction vectors by whether two coordinates are shared by all but possibly one part. In the 2-coherent case, a planar point–rectangle construction gives the extra logarithmic factor. In the other case, the proof reduces a family of boxes to intersections of horizontal and vertical segments. The tables link each numbered result to its Lean declaration. [Lean library](BoxDichotomy.lean) · [Proof verification and sources](AUDIT.md) · [Statement ledger](coverage.json)

**External formalizations**<br>
The collection records no external Lean formalization of this paper.

## The dichotomy

| Paper | Statement | Lean |
| --- | --- | --- |
| [Section 1, boxes and direction vectors](https://arxiv.org/pdf/2604.20815v1#page=3) | Labels index closed real boxes in each part. An edge chooses one label per part with a common point. The extremal number maximizes the number of edges in a family avoiding the complete $t$-by-$\cdots$-by-$t$ hypergraph. | [Box](BoxDichotomy/Basic.lean#L13) · [directions](BoxDichotomy/Basic.lean#L20) · [HasDirections](BoxDichotomy/Basic.lean#L30) · [Edge](BoxDichotomy/Basic.lean#L32) · [Free](BoxDichotomy/Basic.lean#L34) · [z](BoxDichotomy/Basic.lean#L49) · [TwoCoherent](BoxDichotomy/Basic.lean#L39) · [attained_bdd](BoxDichotomy/Basic.lean#L56) |
| [Section 1, elementary lower bound](https://arxiv.org/pdf/2604.20815v1#page=3) | Placing $t-1$ labels from one part and every label from the other parts at a common point gives at least $(t-1)n^{r-1}$ edges. | [origin_edge](BoxDichotomy/OriginConstruction.lean#L22) · [origin_lower](BoxDichotomy/OriginConstruction.lean#L37) · [balanced_lower](BoxDichotomy/OriginConstruction.lean#L74) |
| [Theorem 1.1](https://arxiv.org/pdf/2604.20815v1#page=4) | For non-2-coherent directions the balanced extremal number has order $t n^{r-1}$ with constants depending only on $r$. In the 2-coherent case the construction gains a factor $\log n/\log\log n$ for all $n\ge n_0(t)$. | [theorem1_1](BoxDichotomy/Dichotomy.lean#L12) · [coherent_construction_threshold](BoxDichotomy/Lower.lean#L25) |

## The 2-coherent construction

| Paper | Statement | Lean |
| --- | --- | --- |
| [Theorem 2.1](https://arxiv.org/pdf/2604.20815v1#page=5) | For each fixed $t\ge 2$, two-coherence gives a lower bound of $(t/32)n^{r-1}\log n/\log\log n$ for all sufficiently large $n$. | [theorem2_1](BoxDichotomy/Lower.lean#L45) · [coherent_construction_threshold](BoxDichotomy/Lower.lean#L25) · [family_directions](BoxDichotomy/CoherentLift.lean#L74) · [family_edge](BoxDichotomy/CoherentLift.lean#L102) · [family_free](BoxDichotomy/CoherentCount.lean#L11) · [family_count](BoxDichotomy/CoherentCount.lean#L56) |
| [Theorem 2.2](https://arxiv.org/pdf/2604.20815v1#page=5) | For fixed $t\ge 2$ and all sufficiently large $n$, there are $n$ points and $n$ full closed planar rectangles with no $K_{t,t}$ and at least $(t/32)n\log n/\log\log n$ incidences. [Basit et al., §3](https://arxiv.org/abs/2009.02922) | [theorem2_2](BoxDichotomy/Lower.lean#L12) · [hit_grid](BoxDichotomy/PlanarGrid.lean#L42) · [no_square](BoxDichotomy/DigitLines.lean#L82) · [replicate_avoids](BoxDichotomy/PlanarCopies.lean#L93) · [finite_planar](BoxDichotomy/PlanarCount.lean#L84) · [finite_grid_bound](BoxDichotomy/PlanarScale.lean#L66) · [diagonal_lower_range](BoxDichotomy/LowerRange.lean#L10) |

## The non-2-coherent bound

| Paper | Statement | Lean |
| --- | --- | --- |
| [Section 3, sharpness for unequal sizes](https://arxiv.org/pdf/2604.20815v1#page=7) | If each part has at least $t-1$ boxes, the maximum is at least $g_t(\vec n)/(2r)$. | [unbalanced_lower](BoxDichotomy/Sharpness.lean#L31) · [z_eq_product_of_small](BoxDichotomy/Sharpness.lean#L12) · [unbalanced_lower_capped](BoxDichotomy/Sharpness.lean#L46) |
| [Theorem 3.1](https://arxiv.org/pdf/2604.20815v1#page=7) | For every $r\ge2$ there is a constant $M_r>0$ such that every non-2-coherent direction vector satisfies $z(\vec n;t)\le M_r g_t(\vec n)$. | [theorem3_1](BoxDichotomy/GeneralBound.lean#L11) · [upper_induction](BoxDichotomy/DimensionInduction.lean#L13) · [g](BoxDichotomy/Basic.lean#L42) · [g_const](BoxDichotomy/Basic.lean#L72) |
| [Theorem 3.2](https://arxiv.org/pdf/2604.20815v1#page=7) | For $m$ horizontal and $n$ vertical segments, the extremal edge count is of order $t(m+n)$ once $m,n\ge t-1$. The upper bound holds for all part sizes. | [theorem3_2](BoxDichotomy/PlanarBound.lean#L11) · [planar_edge](BoxDichotomy/PlanarSegments.lean#L21) · [planar_free](BoxDichotomy/PlanarSegments.lean#L34) · [planar_count](BoxDichotomy/PlanarSegments.lean#L44) · [planar_lower](BoxDichotomy/PlanarSegments.lean#L60) |

## Geometric reductions

| Paper | Statement | Lean |
| --- | --- | --- |
| [Observation 4.2](https://arxiv.org/pdf/2604.20815v1#page=9) | A nonempty finite collection of pairwise intersecting closed boxes has a common point. | [observation4_2](BoxDichotomy/BoxHelly.lean#L10) · [edge_iff_bounds](BoxDichotomy/LineThickening.lean#L9) |
| [Proposition 4.1](https://arxiv.org/pdf/2604.20815v1#page=9) | The restricted extremal count is at most $27g_t(\vec n)$. | [restrictedZ](BoxDichotomy/RestrictedBound.lean#L29) · [proposition4_1](BoxDichotomy/RestrictedBound.lean#L14) · [restricted_extremum](BoxDichotomy/RestrictedBound.lean#L32) · [restricted_edge](BoxDichotomy/RestrictedGeometry.lean#L45) · [restricted_free](BoxDichotomy/RestrictedGeometry.lean#L69) · [restricted_count](BoxDichotomy/RestrictedGeometry.lean#L90) · [boundary_card](BoxDichotomy/DiagonalGrid.lean#L46) · [slice_count](BoxDichotomy/DiagonalGrid.lean#L73) · [crossing_iff](BoxDichotomy/DiagonalSegments.lean#L70) · [slice_free](BoxDichotomy/DiagonalCount.lean#L15) · [decompose](BoxDichotomy/DiagonalCount.lean#L32) · [slice_bound](BoxDichotomy/DiagonalPlanar.lean#L10) |
| [Lemma 4.3](https://arxiv.org/pdf/2604.20815v1#page=10) | The number of horizontal–vertical segment intersections in a $K_{t,t}$-free graph is at most $27t(m+n)$. [Chan, Keller and Smorodinsky, Proposition 2.4](https://arxiv.org/html/2412.06490v2#S2) | [lemma4_3](BoxDichotomy/SegmentBound.lean#L10) · [segment_queries](BoxDichotomy/SegmentQueries.lean#L16) · [endpoint_stream](BoxDichotomy/SegmentStream.lean#L22) · [sweep_count](BoxDichotomy/SweepCount.lean#L15) · [makeCover](BoxDichotomy/SweepMaintenance.lean#L98) · [advance](BoxDichotomy/SweepStep.lean#L43) · [choose_retire](BoxDichotomy/SweepRebuild.lean#L38) · [newborn_split](BoxDichotomy/SweepRanges.lean#L74) |
| [Lemma 4.5 (Chan, Keller and Smorodinsky)](https://arxiv.org/pdf/2604.20815v1#page=13) | The bipartite intersection graph of two labelled box families admits a cover by $O_d(b(\log b)^{d-1})$ induced tiles. Each tile is complete or has at most $\lfloor m/b\rfloor$ and $\lfloor n/b\rfloor$ vertices on its two sides. | [lemma4_5](BoxDichotomy/BicliqueCover.lean#L101) · [box_cover](BoxDichotomy/BicliqueCover.lean#L34) · [countBound_le](BoxDichotomy/BicliqueCover.lean#L74) · [Certificate](BoxDichotomy/CoverCertificate.lean#L17) · [interval_ranks](BoxDichotomy/CoverRanges.lean#L43) · [node_or_boundary](BoxDichotomy/CoverNodes.lean#L42) · [point_total](BoxDichotomy/CoverNodes.lean#L63) · [interval_total](BoxDichotomy/CoverNodes.lean#L77) · [last_orientation](BoxDichotomy/CoverOrientation.lean#L41) · [next_orientation](BoxDichotomy/CoverOrientation.lean#L64) · [all_axes](BoxDichotomy/CoverAxes.lean#L37) · [general_position](BoxDichotomy/CoverPerturbation.lean#L20) · [scale_one](BoxDichotomy/CoverPerturbation.lean#L91) |
| [Proposition 4.4](https://arxiv.org/pdf/2604.20815v1#page=13) | For every dimension $d\ge2$, there is a constant $M_d>0$ such that the number of incidences in every separated, forbidden-complete-hypergraph-free family is at most $M_d g_t(\vec n)$. | [proposition4_4](BoxDichotomy/SeparatedBound.lean#L86) · [separated_induction](BoxDichotomy/SeparatedBound.lean#L17) · [constraint_plan](BoxDichotomy/ConstraintPlan.lean#L42) · [star_restricted](BoxDichotomy/ConstraintPieces.lean#L50) · [heavy_tile](BoxDichotomy/ConstraintPieces.lean#L120) · [tile_path](BoxDichotomy/ConstraintPath.lean#L12) · [size_descent](BoxDichotomy/ConstraintDescent.lean#L23) · [g_contraction](BoxDichotomy/ConstraintSizes.lean#L11) · [small_product](BoxDichotomy/ConstraintSizes.lean#L26) · [exists_scale](BoxDichotomy/CoverScale.lean#L12) |
| [Proposition 4.6](https://arxiv.org/pdf/2604.20815v1#page=17) | The canonical and separated extremal numbers are equal. The bound from Proposition 4.4 therefore holds for every canonical family. | [proposition4_6](BoxDichotomy/CanonicalBound.lean#L8) · [proposition4_6_eq](BoxDichotomy/CanonicalExtremum.lean#L17) · [separate_separated](BoxDichotomy/Separation.lean#L75) · [canonical_edge](BoxDichotomy/Separation.lean#L91) · [separate_edge](BoxDichotomy/Separation.lean#L105) |
| [Lemma 4.7](https://arxiv.org/pdf/2604.20815v1#page=18) | For a one-dimensional direction vector, the extremal count is strictly less than $4^{r-1}g_t(\vec n)$. | [thicken_intervals](BoxDichotomy/LineThickening.lean#L48) · [full_directions_bound](BoxDichotomy/LineThickening.lean#L67) · [lemma4_7](BoxDichotomy/LineThickening.lean#L76) · [theorem4_7_strict](BoxDichotomy/LineBound.lean#L40) · [theorem4_7](BoxDichotomy/LineBound.lean#L54) |
| [Claim 4.8](https://arxiv.org/pdf/2604.20815v1#page=19) | Deleting a coordinate preserves non-2-coherence. | [claim4_8](BoxDichotomy/Slices.lean#L17) · [cutDir](BoxDichotomy/Slices.lean#L14) |
| [Section 4.4, slices with two fixed parts](https://arxiv.org/pdf/2604.20815v1#page=19) | Summing the bounds on all relevant coordinate slices gives the same constant times the original size function. | [slice_edge](BoxDichotomy/Slices.lean#L38) · [slice_free](BoxDichotomy/Slices.lean#L49) · [sum_fixed_card](BoxDichotomy/Slices.lean#L69) · [slice_covers](BoxDichotomy/SliceCount.lean#L13) · [slice_transfer](BoxDichotomy/SliceCount.lean#L34) · [slice_size](BoxDichotomy/SliceSize.lean#L13) |
| [Section 4.4, embedding into the canonical family](https://arxiv.org/pdf/2604.20815v1#page=20) | If every coordinate is omitted by at most one part, the non-2-coherent extremal number is bounded by its canonical counterpart. | [canonical_coordinates](BoxDichotomy/Canonical.lean#L20) · [completeBox_dir](BoxDichotomy/Canonical.lean#L71) · [completeBox_edge](BoxDichotomy/Canonical.lean#L83) · [canonical_transfer](BoxDichotomy/CanonicalExtremum.lean#L30) |

## Open questions

| Paper | Statement | Lean |
| --- | --- | --- |
| [Question 5.1](https://arxiv.org/pdf/2604.20815v1#page=21) | Open. Determine the asymptotic order for a 2-coherent direction vector. | [question5_1](BoxDichotomy/Questions.lean#L11) |
| [Question 5.2](https://arxiv.org/pdf/2604.20815v1#page=21) | Open. Determine the order in dimension three for the complementary direction sets of sizes one and two. | [question5_2](BoxDichotomy/Questions.lean#L17) |
| [Question 5.3](https://arxiv.org/pdf/2604.20815v1#page=21) | Open. Determine the order in dimension four for the two disjoint pairs of coordinate directions. | [question5_3](BoxDichotomy/Questions.lean#L25) |

## Appendix A. Intervals

| Paper | Statement | Lean |
| --- | --- | --- |
| [Proposition A.1](https://arxiv.org/pdf/2604.20815v1#page=23) | A $K_{s,t}$-free incidence graph of $m$ labelled points and $n$ labelled segments has fewer than $mt+3ns$ edges. | [propositionA_1](BoxDichotomy/PointSegments.lean#L73) · [point_degree](BoxDichotomy/PointSegments.lean#L58) · [incidences_sorted](BoxDichotomy/PointSegments.lean#L23) · [middle_degree](BoxDichotomy/AppendixBlocks.lean#L46) · [boundary_degree](BoxDichotomy/AppendixBlocks.lean#L72) |
| [Proposition A.2](https://arxiv.org/pdf/2604.20815v1#page=24) | Two interval families whose intersection graph avoids $K_{s,t}$ have fewer than $4(mt+ns)$ incidences. | [overlaps](BoxDichotomy/IntervalPairs.lean#L10) · [endpoints_free](BoxDichotomy/IntervalPairs.lean#L15) · [propositionA_2](BoxDichotomy/IntervalPairs.lean#L56) |
| [Proposition A.3](https://arxiv.org/pdf/2604.20815v1#page=24) | For r interval families with a $K^{(r)}_{t,\ldots,t}$-free intersection hypergraph, the number of edges is less than $4^{r-1}g_t(\vec n)$. | [propositionA_3](BoxDichotomy/LineBound.lean#L28) · [adjacent_iff](BoxDichotomy/IntervalFamily.lean#L49) · [number_adjacent](BoxDichotomy/IntervalFamily.lean#L67) · [partial_free](BoxDichotomy/IntervalInduction.lean#L15) · [positive_bound](BoxDichotomy/IntervalMain.lean#L36) · [g_split](BoxDichotomy/SizeSplit.lean#L32) |
