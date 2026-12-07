# Uniform set systems with small VC-dimension

Ting-Wei Chao, Zixiang Xu, Chi Hoi Yip and Shengtong Zhang. The statement numbers below follow arXiv v2, revised 7 March 2025. [Preprint](https://arxiv.org/abs/2501.13850v2) · [Published article](https://doi.org/10.1093/imrn/rnaf269) · [Verification](AUDIT.md) · [Errata](ERRATA.md)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

Theorem 1.4 bounds a family of $(d+1)$-sets of VC-dimension at most $d$ by $\binom{n-1}{d}+O_d(n^{d-1-1/(4d-2)})$. Theorem 1.6 gives the sharp star bound when every member has a missing trace of the same allowable size. The cases $s=0,d$ hold for $n\ge 2(d+1)$, and $s=1$ requires sufficiently large $n$ for fixed $d$. In the tables, $C(n,k)$ denotes the binomial coefficient.

## Main results and introductory observations

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [Theorem 1.4](https://arxiv.org/html/2501.13850v2#S1.Thmtheorem4) | For fixed d≥2 and large n the upper bound is C(n−1,d)+O_d(n^(d−1−1/(4d−2))). | [theorem1_4](SmallVC/UpperTheorem.lean#L12) · [upper_of_partition_estimates](SmallVC/UpperConclusion.lean#L41) · [upper_parameter](SmallVC/UpperOptimization.lean#L33) · [upper_error](SmallVC/UpperOptimization.lean#L111) |
| [Theorem 1.6](https://arxiv.org/html/2501.13850v2#S1.Thmtheorem6) | The star upper bound holds for s=0,d at every n≥2(d+1) and for s=1 once n is sufficiently large in terms of d. | [theorem1_6](SmallVC/MainWitness.lean#L9) · [theorem1_6_two](SmallVC/MainWitness.lean#L28) · [singleton_extremizers](SmallVC/MainWitness.lean#L38) |
| [Question 1.2](https://arxiv.org/html/2501.13850v2#S1.Thmtheorem2) | Determine the maximum cardinality of a (d+1)-uniform family on n vertices of VC-dimension at most d. | [maxUniformVC](SmallVC/StarObservations.lean#L91) · [suggestedMaximum](SmallVC/StarObservations.lean#L100) |
| [§1.1, missing traces](https://arxiv.org/html/2501.13850v2#S1.SS1) | A uniform family of (d+1)-sets has VC-dimension at most d exactly when each member has a missing trace. | [Missing](SmallVC/Basic.lean#L14) · [Uniform](SmallVC/Basic.lean#L10) · [vcDim_le_iff](SmallVC/Basic.lean#L27) · [exists_witnesses](SmallVC/Basic.lean#L62) · [UniformWitness](SmallVC/UniformWitness.lean#L10) |
| [§1.1 and §1.3, full stars](https://arxiv.org/html/2501.13850v2#S1.SS1) | The full star has C(n−1,d) members, has VC-dimension d for n≥2d+1, and admits every missing-trace size from 0 to d. | [fullStar_card](SmallVC/PolynomialStar.lean#L12) · [star_vcDim](SmallVC/StarObservations.lean#L25) · [star_witness](SmallVC/StarObservations.lean#L13) |
| [§1.1, printed EKR threshold](https://arxiv.org/html/2501.13850v2#S1.SS1) | The full star maximizes the size of an intersecting family of (d+1)-sets for every n≥2d+1. | [printedStarMaximum](SmallVC/StarObservations.lean#L73) · [not_printedStarMaximum](SmallVC/StarObservations.lean#L77) |
| [§1.1, corrected EKR threshold](https://arxiv.org/html/2501.13850v2#S1.SS1) | The full star maximizes the size of an intersecting family of (d+1)-sets for n≥2(d+1). | [star_maximum](SmallVC/StarObservations.lean#L83) · [star_ekr_boundary](SmallVC/StarObservations.lean#L61) |
| [Conjecture 1.5](https://arxiv.org/html/2501.13850v2#S1.Thmtheorem5) | At n≥2(d+1), any uniform witness size s≤d would imply the star upper bound. | [uniformWitnessConjecture](SmallVC/StarObservations.lean#L95) |

## Section 3. The combinatorial bound

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [Claim 3.1](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem1) | A subset map injective on the exceptional subfamily stays injective after adjoining rows mapped to private d-faces. | [claim3_1](SmallVC/Basic.lean#L82) · [Missing.unique_superset](SmallVC/Basic.lean#L71) |
| [Claim 3.2](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem2) | Every fiber of the maximum missing-trace map has bounded cardinality depending only on d. | [claim3_2](SmallVC/Sunflower.lean#L177) · [claim3_2_sizes](SmallVC/Sunflower.lean#L199) |
| [Claim 3.3](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem3) | The witness side of the link at v has VC-dimension at most d−1 and at most C(n−1,d−1) members. | [linkX](SmallVC/Links.lean#L11) · [linkY](SmallVC/Links.lean#L14) · [claim3_3_vc](SmallVC/Links.lean#L72) · [claim3_3_card](SmallVC/LinkVC.lean#L40) |
| [Claim 3.4](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem4) | The complementary link is bounded by the d/(d−1) power of the witness-link deficit, plus an error of order n^(d(d−2)/(d−1)). | [claim3_4](SmallVC/LinkEstimate.lean#L21) · [shadow_plus_linkX](SmallVC/LinkCounts.lean#L59) · [shadow_power](SmallVC/ShadowPower.lean#L13) · [integer_shadow_lower](SmallVC/ShadowCompression.lean#L135) · [colex_shadow_le](SmallVC/ShadowCompression.lean#L98) |
| [§3.3, equations (1) and (2)](https://arxiv.org/html/2501.13850v2#S3.E1) | Summing the link deficits costs O_d(n^(d−1)), and the complementary links together account for at least one incidence per family member. | [sum_linkX](SmallVC/LinkCounts.lean#L83) · [sum_link_deficit](SmallVC/LinkCounts.lean#L109) · [card_le_sum_linkY](SmallVC/LinkCounts.lean#L90) · [lemma3_5](SmallVC/NearTransversal.lean#L108) |
| [Lemma 3.5](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem5) | For 1≤s≤n a set J of size O_d(s) captures all but O_d(n^d/s^(1/(d−1))+n^(d−1/(d−1))) of the required link mass. | [lemma3_5](SmallVC/NearTransversal.lean#L108) |
| [§3.4, six classes](https://arxiv.org/html/2501.13850v2#S3.SS4) | The six families defined from J and the selected witnesses partition F. | [card_partition](SmallVC/Partition.lean#L33) · [partOne](SmallVC/Partition.lean#L10) · [partTwo](SmallVC/Partition.lean#L13) · [partThree](SmallVC/Partition.lean#L16) · [partFour](SmallVC/Partition.lean#L19) · [partFive](SmallVC/Partition.lean#L22) · [partSix](SmallVC/Partition.lean#L25) · [outsideEdges](SmallVC/Partition.lean#L30) |
| [§3.4, equation (3)](https://arxiv.org/html/2501.13850v2#S3.E3) | The outside d-graph formed by erasing the unique vertex in J has at most Kn missing edges at the paper’s stated scale. | [dense_transversal](SmallVC/DenseTransversal.lean#L12) · [sum_linkY_on](SmallVC/DenseLinks.lean#L13) |
| [Fact 3.6](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem6) | At most 4dK outside (d−1)-faces have degree at most 100d+card(J). | [fact3_6](SmallVC/LowDegree.lean#L49) |
| [Claim 3.7](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem7) | The first class has O_d(K) members. | [claim3_7](SmallVC/FirstPart.lean#L34) |
| [Claim 3.8](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem8) | The second and third classes map to outside d-sets with excess O_d(K+√(Kn^(d−1))+n^(d−2)). | [claim3_8](SmallVC/UpperPartThree.lean#L90) · [CorePair.cross_missing](SmallVC/UpperCores.lean#L98) |
| [Claim 3.9](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem9) | Classes four and five together have at most (card(J)−1) C(n−card(J),d−1)+O_d(K) members. | [claim3_9](SmallVC/FourthFifth.lean#L8) · [coreGroup_bound](SmallVC/InsideCounts.lean#L9) |
| [Claim 3.10](https://arxiv.org/html/2501.13850v2#S3.Thmtheorem10) | Class six has O_d(card(J)² n^(d−2)) members. | [claim3_10](SmallVC/UpperRemainder.lean#L93) |

## Section 4. The polynomial bound

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [Theorem 4.1](https://arxiv.org/html/2501.13850v2#S4.Thmtheorem1) | For d≥4 and sufficiently large n the polynomial bound is C(n,d)−Ω_d(n^(d−4)). | [theorem4_1](SmallVC/Polynomial.lean#L34) · [polynomial_deficit](SmallVC/Polynomial.lean#L11) |
| [Claim 4.2 and equation (4)](https://arxiv.org/html/2501.13850v2#S4.Thmtheorem2) | The number of selected d-witnesses is at most C(n−1,d). Equality holds exactly when their rows form a full star. | [topRows_bound](SmallVC/PolynomialFaces.lean#L89) · [topRows_incidence](SmallVC/PolynomialFaces.lean#L77) · [topRows_eq_iff_star](SmallVC/PolynomialStar.lean#L67) · [topRows_saturated](SmallVC/PolynomialSaturation.lean#L12) |
| [Claim 4.3](https://arxiv.org/html/2501.13850v2#S4.Thmtheorem3) | Each of s auxiliary rows satisfying the three admissibility conditions saves one from the Frankl–Pach bound. | [claim_four_three](SmallVC/PolynomialRank.lean#L43) |
| [§4.4, greedy selection and estimates (5)–(10)](https://arxiv.org/html/2501.13850v2#S4.SS4) | The greedy selection retains enough admissible auxiliary sets to yield the polynomial saving. | [greedy_run](SmallVC/PolynomialGreedy.lean#L18) · [remnant_bounds](SmallVC/PolynomialRemnant.lean#L14) · [shadow_slope](SmallVC/PolynomialShadow.lean#L44) |
| [Theorem 1.3, used in §3 and §5](https://arxiv.org/html/2501.13850v2#S1.Thmtheorem3) | With VC-dimension at most d, a family of (d+1)-sets on n vertices has at most C(n,d) members. | [franklPach](SmallVC/PolynomialRank.lean#L134) · [franklPach_on](SmallVC/LinkVC.lean#L10) |

## Section 5. Uniform witnesses

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [§5, endpoint cases](https://arxiv.org/html/2501.13850v2#S5) | The star bound holds for empty and full-size missing witnesses. | [theorem1_6_endpoints](SmallVC/WitnessEndpoints.lean#L9) · [intersecting_bound](SmallVC/KatonaCircle.lean#L115) |
| [Theorem 5.1](https://arxiv.org/html/2501.13850v2#S5.Thmtheorem1) | A missing d-face per member gives at most C(n−1,d) members, with equality exactly at a full star. | [theorem5_1](SmallVC/FullWitness.lean#L12) · [theorem5_1_partial](SmallVC/FullWitness.lean#L45) |
| [Theorem 5.2](https://arxiv.org/html/2501.13850v2#S5.Thmtheorem2) | For d≥2 and large n, singleton witnesses force a common vertex or a deficit of at least c_d n^(d−1) below C(n−1,d). | [theorem5_2](SmallVC/UpperSingletonTheorem.lean#L11) · [stability_arithmetic](SmallVC/UpperStability.lean#L23) |
| [Lemma 5.3](https://arxiv.org/html/2501.13850v2#S5.Thmtheorem3) | For d≥2 and n≥2d, an intersecting d-family of size at least 6n^(d−2) has a common center and d+1 pairwise disjoint petals there. | [lemma5_3](SmallVC/SingletonPetals.lean#L49) · [common_of_large_intersecting](SmallVC/SingletonCenter.lean#L47) |
| [Claim 5.4](https://arxiv.org/html/2501.13850v2#S5.Thmtheorem4) | A good singleton-witness vertex forces its successor into every member containing it. | [claim5_4](SmallVC/SingletonForcing.lean#L64) |
| [Claim 5.5](https://arxiv.org/html/2501.13850v2#S5.Thmtheorem5) | A cycle of good successors forces a deficit of order n^(d−1). | [claim5_5](SmallVC/UpperCycle.lean#L10) · [theorem1_4_on](SmallVC/UpperGround.lean#L10) · [three_vertices_stability](SmallVC/UpperLongCycle.lean#L12) |
| [Claim 5.6, all three parts](https://arxiv.org/html/2501.13850v2#S5.Thmtheorem6) | Counting rows meeting good vertices gives a binomial bound and further savings with two terminal values or an exceptional row. | [claim5_6_one](SmallVC/SingletonCountEncoding.lean#L118) · [claim5_6_two](SmallVC/SingletonCountMixed.lean#L79) · [claim5_6_three](SmallVC/SingletonCount.lean#L11) · [claim5_6_vandermonde](SmallVC/SingletonCount.lean#L62) · [terminal_map](SmallVC/UpperTerminals.lean#L12) |

## Section 6. Examples and proposed stability

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [§6, Mubayi–Zhao family](https://arxiv.org/html/2501.13850v2#S6) | The four source types yield a family of size C(n−1,d)+C(n−4,d−2) with VC-dimension exactly d. | [exists_family](SmallVC/MubayiZhaoConstruction.lean#L42) · [largest](SmallVC/MubayiZhaoWitness.lean#L95) · [family_card](SmallVC/MubayiZhaoCounts.lean#L32) · [vcDim_eq](SmallVC/MubayiZhaoCounts.lean#L88) |
| [§6, six class sizes and sharpness](https://arxiv.org/html/2501.13850v2#S6) | On the Mubayi–Zhao family the outside graph is complete and the second/third and fourth/fifth class counts attain the displayed values. | [partition](SmallVC/MubayiZhaoPartition.lean#L60) · [partition_counts](SmallVC/MubayiZhaoCounts.lean#L43) · [outside_complete](SmallVC/MubayiZhaoCounts.lean#L57) |
| [§6, near-maximal nonstar family](https://arxiv.org/html/2501.13850v2#S6) | Replacing the d+1 affected members of a star by a single exceptional member produces a family of size C(n−1,d)−d. | [replacementFamily](SmallVC/Nonstar.lean#L12) · [exists_nonstar](SmallVC/Nonstar.lean#L101) |
| [§6, proposed stability estimate](https://arxiv.org/html/2501.13850v2#S6) | For fixed d,s in the proposed valid range, a nontrivially intersecting or nonintersecting family with s-witnesses would lose order n^(d−s) from the star size. | [proposedWitnessStability](SmallVC/StarObservations.lean#L105) |

## Cited results used in the proofs

| Reference | Where it enters | Independent proof or library input |
| --- | --- | --- |
| [Frankl–Pach, Theorem 1.3](https://doi.org/10.1007/BF02579155) | Claims 3.3 and 5.5 bound an induced family on a smaller ground set. | The polynomial proof of Claim 4.3 with no extra rows proves the required inequality. |
| [Bounded-VC sunflowers, Theorem 2.1](https://arxiv.org/abs/2408.04165) | Claim 3.2 needs a finite bound at fixed rank and petal count. | The greedy fixed-rank sunflower argument in [Sunflower.lean](SmallVC/Sunflower.lean) gives an explicit bound depending only on $d$. |
| [Kruskal–Katona and Lovász, Theorem 2.2](https://arxiv.org/html/2501.13850v2#S2.Thmtheorem2) | Claims 3.4 and 4.2 and the final estimate of Theorem 4.1 use shadow inequalities. | An independent [compression argument](SmallVC/ShadowCompression.lean) proves the integer-layer input. [Power estimate](SmallVC/ShadowPower.lean) · [Discrete colex estimate](SmallVC/PolynomialShadow.lean) |
| [Füredi–Griggs, Theorem 2.3](https://arxiv.org/html/2501.13850v2#bib.bib14) | Equality in Claim 4.2 determines a complete layer. | [Incidence saturation](SmallVC/PolynomialSaturation.lean) and [single-vertex exchanges](SmallVC/PolynomialStar.lean) give the required rigidity. |
| [Chao–Yu, Theorem 2.4](https://arxiv.org/html/2307.15380v3#S1.SS5) | The second proof of Theorem 5.1 uses $d$ distinct selected faces per row. | Counting selected faces and cofaces gives $d\,\lvert F\rvert\le(n-d)\lvert G\rvert$ for the selected-face family $G$. [Second proof](SmallVC/FullWitness.lean) |
| [Hilton–Milner, Theorem 2.5](https://arxiv.org/html/2501.13850v2#bib.bib17) | Lemma 5.3 needs a common center above the stated threshold. | [Covering argument](SmallVC/IntersectingCover.lean) · [Common-center bound](SmallVC/SingletonCenter.lean) |
| [Erdős–Ko–Rado](https://doi.org/10.1093/qmath/12.1.313) | The empty witness gives the intersecting-family endpoint of Theorem 1.6. | [Independent cycle count](SmallVC/KatonaCircle.lean) · [Katona’s circle proof](https://real.mtak.hu/21117/) · [Mathlib’s separate proof](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/KruskalKatona.html#Finset.erdos_ko_rado) |
| [Mubayi–Zhao](https://doi.org/10.1007/s10801-006-0025-4) | Section 6 tests the sharpness of Claims 3.8 and 3.9. | [Construction](SmallVC/MubayiZhaoConstruction.lean) · [Class counts](SmallVC/MubayiZhaoCounts.lean) |

The introductory Sauer–Shelah–Perles lemma gives the comparison with unrestricted families. The source's later proofs use the uniform-family arguments above. [Lemma 1.1](https://arxiv.org/html/2501.13850v2#S1.Thmtheorem1)

## Subsequent work

Tran and Xu constructed larger families than the value suggested for Question 1.2 for every $d\ge3$. Xu disproved the full Conjecture 1.5 for $d\ge4$ and $\lceil(d+2)/2\rceil\le s\le d-1$. The paper's proved cases $s=0,1,d$ lie outside that counterexample range. [Tran–Xu](https://arxiv.org/abs/2606.23469) · [Xu](https://arxiv.org/abs/2606.24776)
