# When entropy meets Turán: new proofs and hypergraph Turán results

Ting-Wei Chao and Hung-Hsun Hans Yu. The statement numbers and page links below follow the 33-page arXiv v3 of 10 January 2026. The journal article appeared in the *Journal of the London Mathematical Society* 113 (2026), e70473. [arXiv](https://arxiv.org/abs/2412.08075v3) · [Journal article](https://doi.org/10.1112/jlms.70473)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

**Our formalization**<br>
Lean proves the density and entropic forms of Turán’s theorem, the tree and spectral inequalities, the density formula for families of forbidden hypergraphs, and the tent results. The proof of Theorem 7.1 is formalized both by comparing two extensions and by sampling partial forests with different cutoff positions. [Lean library](EntropyTuran.lean) · [Proof verification and sources](AUDIT.md) · [Statement ledger](coverage.json) · [Errata](ERRATA.md)

**External formalizations**<br>
The bibliography review found no independent Lean package covering this paper. Mathlib supplies the definition and convergence of graph Turán density used in Section 2. [Mathlib’s graph Turán density](https://github.com/leanprover-community/mathlib4/blob/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f/Mathlib/Combinatorics/SimpleGraph/Extremal/TuranDensity.lean)

## Main results

| Paper | Statement | Lean |
| --- | --- | --- |
| [Theorem 1.1](https://arxiv.org/pdf/2412.08075v3#page=2) | The Turán density of the complete graph on r + 1 vertices is 1 − 1/r. | [center_count_le](EntropyTuran/CenterEvents.lean#L51) · [total_centers_succ](EntropyTuran/CenterEvents.lean#L82) · [sum_star_densities_le](EntropyTuran/GraphDensity.lean#L24) · [graph_density_upper](EntropyTuran/GraphDensity.lean#L59) · [extremal_multiple](EntropyTuran/DensityTuran.lean#L30) · [theorem1_1](EntropyTuran/DensityTuran.lean#L81) |
| [Theorem 1.2](https://arxiv.org/pdf/2412.08075v3#page=4) | A symmetric random edge in a clique-free graph satisfies the entropic Turán bound. | [theorem1_2](EntropyTuran/EntropicTuran.lean#L72) · [theorem1_2_bits](EntropyTuran/EntropicTuran.lean#L100) |
| [Theorem 1.3](https://arxiv.org/pdf/2412.08075v3#page=4) | The ℓth power of the adjacency spectral radius is at most (1−1/r) times the number of homomorphisms from any tree on ℓ vertices. | [attach_entropy](EntropyTuran/TreeKernel.lean#L53) · [sample_tree](EntropyTuran/TreeSampling.lean#L16) · [tree_hom_entropy](EntropyTuran/TreeSampling.lean#L46) · [theorem1_3](EntropyTuran/TreeTuran.lean#L23) |
| [Theorem 1.4](https://arxiv.org/pdf/2412.08075v3#page=4) | The orders one and two give the vertex-count and twice-edge-count spectral bounds. Every positive order gives the walk-count bound. | [path_tree](EntropyTuran/TreePath.lean#L37) · [walkHom](EntropyTuran/TreePath.lean#L45) · [walks_one](EntropyTuran/TreePath.lean#L71) · [walks_two](EntropyTuran/TreePath.lean#L72) · [theorem1_4](EntropyTuran/TreeTuran.lean#L67) |
| [Section 1.3, Turán density and homomorphisms](https://arxiv.org/pdf/2412.08075v3#page=5) | The extremal number is the maximum edge count over hosts avoiding subhypergraph copies of every forbidden graph. Its normalization by the binomial edge count converges to the Turán density. | [Hom](EntropyTuran/Extremal/Basic.lean#L14) · [Embeds](EntropyTuran/Extremal/Basic.lean#L18) · [Free](EntropyTuran/Extremal/Basic.lean#L74) · [HomFree](EntropyTuran/Extremal/Basic.lean#L75) · [extremalNumber](EntropyTuran/Extremal/Basic.lean#L90) · [turanDensity](EntropyTuran/Extremal/Basic.lean#L95) |
| [Theorem 1.5](https://arxiv.org/pdf/2412.08075v3#page=5) | The Turán density of a family equals the supremum of the blowup densities of its finite hom-free hosts. | [theorem1_5](EntropyTuran/Extremal/Main.lean#L11) · [extremalDensity_tendsto](EntropyTuran/Extremal/AsymptoticBound.lean#L80) · [blowupSup_le_extremal](EntropyTuran/Extremal/Blowup.lean#L53) · [template_power_bound](EntropyTuran/Extremal/Supersaturation.lean#L47) · [bad_template_rare](EntropyTuran/Extremal/Supersaturation.lean#L72) |
| [First gap, following Theorem 1.5](https://arxiv.org/pdf/2412.08075v3#page=5) | A single edge has blowup density $k!/k^k$. Every nonempty k-graph has at least this blowup density, and every Turán density is either zero or at least $k!/k^k$. | [single_edge_radius](EntropyTuran/Extremal/Jump.lean#L10) · [edge_radius_lower](EntropyTuran/Extremal/EdgeLower.lean#L25) · [turanDensity_gap](EntropyTuran/Extremal/Main.lean#L15) |
| [Theorem 1.6](https://arxiv.org/pdf/2412.08075v3#page=6) | The Turán density of the family of all two-part k-tents equals k!/k^k. | [twoTentFamily](EntropyTuran/Tents/TentDensity.lean#L61) · [twoTent_homFree](EntropyTuran/Tents/TentDensity.lean#L64) · [single_edge_avoids](EntropyTuran/Tents/TentDensity.lean#L39) · [theorem1_6](EntropyTuran/Tents/TentDensity.lean#L94) |
| [Theorem 1.7](https://arxiv.org/pdf/2412.08075v3#page=6) | A single tent has Turán density k!/k^k if its largest part is at most ⌈k/2⌉ and the remaining parts are singletons. | [map_extensions](EntropyTuran/Tents/SingleTent.lean#L10) · [single_tent_maps](EntropyTuran/Tents/SingleTent.lean#L32) · [theorem1_7](EntropyTuran/Tents/SingleTent.lean#L78) |
| [Theorem 1.8](https://arxiv.org/pdf/2412.08075v3#page=6) | For a fixed α < 1 and every sufficiently large k, a tent with a block larger than αk has Turán density strictly larger than k!/kᵏ. | [intersectionBall_card_le](EntropyTuran/Tents/IntersectionBall.lean#L40) · [intersection_packing](EntropyTuran/Tents/IntersectionPacking.lean#L14) · [many_separated_edges](EntropyTuran/Tents/IntersectionPacking.lean#L60) · [exists_intersection_threshold](EntropyTuran/Tents/IntersectionPacking.lean#L86) · [separated_tent_free](EntropyTuran/Tents/SeparatedHosts.lean#L14) · [theorem1_8](EntropyTuran/Tents/SeparatedHosts.lean#L74) |

## Counting stars

| Paper | Statement | Lean |
| --- | --- | --- |
| [Lemma 2.1](https://arxiv.org/pdf/2412.08075v3#page=7) | The homomorphism density of the star with i leaves is at least the ith power of the single-edge density. | [starHomEquiv](EntropyTuran/Stars.lean#L25) · [starHom_count](EntropyTuran/Stars.lean#L41) · [starDensity_eq_mean](EntropyTuran/Stars.lean#L46) · [lemma2_1](EntropyTuran/Stars.lean#L56) |

## Entropy and mixtures

| Paper | Statement | Lean |
| --- | --- | --- |
| [Definition 3.1](https://arxiv.org/pdf/2412.08075v3#page=8) | Shannon entropy is the base-two sum over the masses of a finite law. | [definition3_1](https://github.com/william851119/formalized-papers/blob/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379/KKEntropy/EntropyFormulas.lean#L9) |
| [Definition 3.2](https://arxiv.org/pdf/2412.08075v3#page=8) | Conditional entropy equals joint entropy minus the conditioning entropy, or the average of the conditional entropies. | [definition3_2_average](https://github.com/william851119/formalized-papers/blob/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379/KKEntropy/Preliminaries.lean#L11) · [definition3_2_joint](https://github.com/william851119/formalized-papers/blob/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379/KKEntropy/EntropyFormulas.lean#L23) |
| [Proposition 3.3](https://arxiv.org/pdf/2412.08075v3#page=8) | The entropy of a tuple is the sum of the entropies of successive coordinates given the preceding coordinates. | [proposition3_3](https://github.com/william851119/formalized-papers/blob/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379/KKEntropy/EntropyFormulas.lean#L44) |
| [Proposition 3.4](https://arxiv.org/pdf/2412.08075v3#page=8) | Entropy is at most the logarithm of the support size, with equality precisely for the uniform law on the support. | [proposition3_4](https://github.com/william851119/formalized-papers/blob/1a3dc1ed2635ced691d2a78a68e02e460e6cddec/papers/arxiv-2307-15379/KKEntropy/EntropyFormulas.lean#L15) |
| [Proposition 3.5](https://arxiv.org/pdf/2412.08075v3#page=8) | Joint entropy is subadditive, both unconditionally and given a third variable. | [proposition3_5](EntropyTuran/EntropyTools.lean#L18) |
| [Proposition 3.6](https://arxiv.org/pdf/2412.08075v3#page=9) | Adding a conditioning variable can only decrease conditional entropy. | [proposition3_6](EntropyTuran/EntropyTools.lean#L29) |
| [Definition 3.7](https://arxiv.org/pdf/2412.08075v3#page=9) | A mixture draws an index with the given weights, then samples from that index’s law. | [joint](EntropyTuran/Mixture.lean#L10) · [mixture](EntropyTuran/Mixture.lean#L15) · [mixture_mass](EntropyTuran/Mixture.lean#L17) |
| [Definition 3.8](https://arxiv.org/pdf/2412.08075v3#page=9) | The supports are (a + 1)-wise disjoint when every observation belongs to at most a supports. | [overlapAtMost](EntropyTuran/Mixture.lean#L39) |
| [Lemma 3.9](https://arxiv.org/pdf/2412.08075v3#page=9) | Some mixture Z has a·2ᴴ⁽ᶻ⁾ at least the sum of the entropy powers of the component laws. | [joint_entropy](EntropyTuran/Mixture.lean#L42) · [lemma3_9](EntropyTuran/Mixture.lean#L71) · [lemma3_9_bits](EntropyTuran/Mixture.lean#L93) |
| [Example 3.10](https://arxiv.org/pdf/2412.08075v3#page=9) | For uniform laws on finite sets, the mixture bound recovers the incidence double-counting bound. | [example3_10](EntropyTuran/EntropyTools.lean#L48) |

## The entropic Turán theorem

| Paper | Statement | Lean |
| --- | --- | --- |
| [Claim 4.1](https://arxiv.org/pdf/2412.08075v3#page=10) | For every choice of center, a star-supported tuple has the common vertex marginal in each coordinate and the specified joint entropy. | [claim4_1](EntropyTuran/StarSampling.lean#L56) |

## Spectral radius and blowup density

| Paper | Statement | Lean |
| --- | --- | --- |
| [Definition 5.1](https://arxiv.org/pdf/2412.08075v3#page=11) | An edge is listed in a uniformly random order conditional on its underlying unordered edge. | [Symmetric](EntropyTuran/SpectralLaw.lean#L14) · [orderLaw](EntropyTuran/SpectralOrdering.lean#L13) · [orderLaw_edgeLaw](EntropyTuran/SpectralOrdering.lean#L41) |
| [Definition 5.2](https://arxiv.org/pdf/2412.08075v3#page=11) | Entropic density maximizes the exponentiated joint entropy minus k times a single marginal entropy. Its p-variant uses k/p in place of k. | [logScore](EntropyTuran/SpectralLaw.lean#L58) · [entropyRadius](EntropyTuran/SpectralRadius.lean#L14) · [score_bits](EntropyTuran/SpectralRadius.lean#L17) · [radius](EntropyTuran/SpectralRadius.lean#L11) |
| [Example 5.3](https://arxiv.org/pdf/2412.08075v3#page=12) | At p=1 one recovers blowup density. At p=k the entropic expression is conditional entropy. For ordinary graphs p=2 gives the adjacency spectral radius. | [radius_one](EntropyTuran/SpectralSpecial.lean#L45) · [score_arity](EntropyTuran/SpectralSpecial.lean#L80) · [graph_radius](EntropyTuran/SpectralAdjacency.lean#L13) · [graph_greatest_eigenvalue](EntropyTuran/SpectralEigenvalue.lean#L12) · [exists_graph_endpoints](EntropyTuran/SpectralAdjacency.lean#L77) |
| [Proposition 5.4](https://arxiv.org/pdf/2412.08075v3#page=12) | The entropic and polynomial p-spectral radii coincide. | [exists_max_coordinates](EntropyTuran/SpectralRadius.lean#L22) · [compact_maximizer](EntropyTuran/SpectralCharacterization.lean#L30) · [productLaw_lower](EntropyTuran/SpectralEntropy.lean#L46) · [source_multiplier](EntropyTuran/SpectralMultiplier.lean#L31) · [upper_via_multiplier](EntropyTuran/SpectralUpper.lean#L11) · [proposition5_4_source](EntropyTuran/SpectralCharacterization.lean#L47) · [optimum_product_law](EntropyTuran/SpectralMultiplier.lean#L76) |
| [Claim 5.5](https://arxiv.org/pdf/2412.08075v3#page=12) | For the law proportional to the product of the vertex weights on an ordered edge, the p-score is the log normalization plus the stated sum of logarithmic marginal ratios. | [productLaw](EntropyTuran/SpectralLaw.lean#L41) · [productLaw_link](EntropyTuran/SpectralSpecial.lean#L21) · [claim5_5](EntropyTuran/SpectralEntropy.lean#L10) |
| [Corollary 5.6](https://arxiv.org/pdf/2412.08075v3#page=14) | The Turán density is the supremum of the entropy scores over homomorphism-free hosts. | [family_supremum](EntropyTuran/SpectralFamily.lean#L54) · [corollary5_6](EntropyTuran/SpectralDensity.lean#L13) |
| [Corollary 5.7](https://arxiv.org/pdf/2412.08075v3#page=14) | The entropic Turán theorem is equivalent to the density formula for the (r+1)-clique. | [cliqueFree_iff_no_hom](EntropyTuran/SpectralFamily.lean#L82) · [corollary5_7_density](EntropyTuran/SpectralTuran.lean#L44) · [density_eq](EntropyTuran/SpectralDensity.lean#L126) · [corollary5_7](EntropyTuran/SpectralDensity.lean#L152) |
| [Theorem 5.8](https://arxiv.org/pdf/2412.08075v3#page=15) | The p-spectral radius is at most (1−1/r)n^(2−2/p) and at most (1−1/r)^(1/p)(2m)^(1−1/p). | [theorem5_8](EntropyTuran/SpectralUpperGraph.lean#L48) |

## Partial hypergraphs and forests

| Paper | Statement | Lean |
| --- | --- | --- |
| [Example 6.1](https://arxiv.org/pdf/2412.08075v3#page=15) | A partial tent consists of a base and one apex face over each part. Extending those faces gives the k-uniform tent. | [BlockPartition](EntropyTuran/Tents/Partition.lean#L11) · [tentFaces](EntropyTuran/Tents/Partition.lean#L18) · [tentFaces_sizes](EntropyTuran/Tents/Partition.lean#L33) · [extensionEdge](EntropyTuran/Tents/Extension.lean#L16) · [extension](EntropyTuran/Tents/Extension.lean#L19) · [extension_uniform](EntropyTuran/Tents/Extension.lean#L22) · [twoTentFaces](EntropyTuran/Tents/TwoTent.lean#L16) |
| [Proposition 6.2](https://arxiv.org/pdf/2412.08075v3#page=16) | A partial hypergraph admits a homomorphism to G exactly when its k-uniform extension does. | [PartialHom](EntropyTuran/Tents/Sampling.lean#L11) · [generated](EntropyTuran/Tents/Extension.lean#L11) · [proposition6_2](EntropyTuran/Tents/Extension.lean#L46) · [maximalFaces](EntropyTuran/Tents/UnionCriterion.lean#L13) · [generated_maximal](EntropyTuran/Tents/UnionCriterion.lean#L17) |
| [Definition 6.3](https://arxiv.org/pdf/2412.08075v3#page=16) | An ordered partial forest has a greatest face ending at each vertex. The forest sequence counts these faces by size. | [Forest](EntropyTuran/Tents/Forest.lean#L12) · [sequence](EntropyTuran/Tents/Sampling.lean#L15) |
| [Definition 6.4](https://arxiv.org/pdf/2412.08075v3#page=16) | The ratio sequence records the entropy power of each coordinate conditional on the following coordinates, divided by its marginal entropy power. | [ratio](EntropyTuran/Tents/Profile.lean#L57) · [ratio_source](EntropyTuran/Tents/Profile.lean#L60) · [ratio_positive](EntropyTuran/Tents/Profile.lean#L68) · [ratio_mono](EntropyTuran/Tents/Profile.lean#L73) · [ratio_last](EntropyTuran/Tents/Profile.lean#L70) |
| [Lemma 6.5](https://arxiv.org/pdf/2412.08075v3#page=16) | A partial forest admits a law on homomorphisms with the stated edge marginals and entropy determined by its forest sequence. | [glue](EntropyTuran/Tents/Gluing.lean#L52) · [sample_forest](EntropyTuran/Tents/Forest.lean#L40) · [partialHom_of_marginals](EntropyTuran/Tents/Sampling.lean#L25) · [sample_all](EntropyTuran/Tents/Sampling.lean#L44) · [lemma6_5](EntropyTuran/Tents/Sampling.lean#L65) |

## Tents

| Paper | Statement | Lean |
| --- | --- | --- |
| [Theorem 7.1](https://arxiv.org/pdf/2412.08075v3#page=17) | For every symmetric random edge in a host excluding homomorphisms from all two-part tents, the product of the ratios is at most k!/k^k. Its base-two logarithm is the joint entropy minus k marginal entropies. | [ratio_product](EntropyTuran/Tents/TentBound.lean#L22) · [theorem7_1](EntropyTuran/Tents/TentBound.lean#L41) · [theorem7_1_bits](EntropyTuran/Tents/TentBound.lean#L48) · [twoTent_radius](EntropyTuran/Tents/TentBound.lean#L58) · [theorem7_1_second](EntropyTuran/Tents/CutComparison.lean#L82) |
| [Lemma 7.2](https://arxiv.org/pdf/2412.08075v3#page=17) | The ratios are superadditive, xᵢ+xⱼ≤xᵢ₊ⱼ. | [no_complementary_apex](EntropyTuran/Tents/TwoTent.lean#L72) · [sample_apex](EntropyTuran/Tents/ApexLaw.lean#L38) · [apex_entropy_upper](EntropyTuran/Tents/ApexLaw.lean#L65) · [lemma7_2](EntropyTuran/Tents/Superadditive.lean#L51) |
| [Lemma 7.3](https://arxiv.org/pdf/2412.08075v3#page=18) | For a nonnegative superadditive sequence y₁,…,yₖ, its product is at most k! times the kth power of the sum divided by 1+⋯+k. | [sum_before_last](EntropyTuran/Tents/ProductBound.lean#L15) · [weighted_step](EntropyTuran/Tents/ProductBound.lean#L27) · [lemma7_3](EntropyTuran/Tents/ProductBound.lean#L44) · [product_of_superadditive](EntropyTuran/Tents/ProductBound.lean#L83) |
| [Lemma 7.4](https://arxiv.org/pdf/2412.08075v3#page=19) | For every i<k, the product of xⱼ/(xᵢ₊₁−xⱼ) over 1≤j≤i is at most one. | [cutBag](EntropyTuran/Tents/CutForest.lean#L17) · [cutForest](EntropyTuran/Tents/CutForest.lean#L97) · [cut_separation](EntropyTuran/Tents/CutSeparation.lean#L104) · [cut_entropy](EntropyTuran/Tents/CutMixture.lean#L24) · [cut_mixture](EntropyTuran/Tents/CutMixture.lean#L38) · [cut_upper](EntropyTuran/Tents/CutUpper.lean#L59) · [cut_product](EntropyTuran/Tents/CutProduct.lean#L11) · [cut_rectangle](EntropyTuran/Tents/CutRectangle.lean#L23) · [cut_limit](EntropyTuran/Tents/CutLimit.lean#L46) · [lemma7_4](EntropyTuran/Tents/CutLimit.lean#L63) |
| [Lemma 7.5](https://arxiv.org/pdf/2412.08075v3#page=20) | If every prefix quotient product for y is at most the corresponding one for z, then the product of y₁,…,yₖ₋₁ is at most the product of z₁,…,zₖ₋₁ times (yₖ/zₖ)^(k−1). | [lemma7_5](EntropyTuran/Tents/RatioComparison.lean#L113) · [benchmark_quotients](EntropyTuran/Tents/CutComparison.lean#L20) · [comparison_from_cutoffs](EntropyTuran/Tents/CutComparison.lean#L45) |

## Complete hypergraphs as extremizers

| Paper | Statement | Lean |
| --- | --- | --- |
| [Theorem 8.1](https://arxiv.org/pdf/2412.08075v3#page=23) | If the extension of every prescribed union of cutoff forests admits a homomorphism from a forbidden member, the Turán density of the family is at most the blowup density of the complete k-graph on r vertices. | [unionExtension](EntropyTuran/Tents/UnionCriterion.lean#L29) · [UnionCondition](EntropyTuran/Tents/UnionCriterion.lean#L41) · [union_cap](EntropyTuran/Tents/UnionCriterion.lean#L47) · [completeEdges](EntropyTuran/Tents/FamilyBound.lean#L8) · [complete_density_lower](EntropyTuran/Tents/FamilyBound.lean#L12) · [union_density_upper](EntropyTuran/Tents/FamilyBound.lean#L19) · [theorem8_1](EntropyTuran/Tents/FamilyBound.lean#L36) |
| [Corollary 8.2](https://arxiv.org/pdf/2412.08075v3#page=23) | For the extension of the partial hypergraph generated by one k-edge and every pair on r+1 vertices, the Turán density is the blowup density of the complete k-graph on r vertices, equal to (r)ₖ/r^k. | [cliqueGenerators](EntropyTuran/Tents/CliquePattern.lean#L20) · [cliqueExtension](EntropyTuran/Tents/CliquePattern.lean#L21) · [complete_avoids](EntropyTuran/Tents/CliquePattern.lean#L30) · [clique_into_extension](EntropyTuran/Tents/CliquePattern.lean#L81) · [clique_into_union](EntropyTuran/Tents/CliqueUnion.lean#L59) · [clique_union_condition](EntropyTuran/Tents/CliqueUnion.lean#L89) · [corollary8_2](EntropyTuran/Tents/CliqueUnion.lean#L102) |
| [Theorem 8.3](https://arxiv.org/pdf/2412.08075v3#page=24) | Under the harmonic-sum condition (8.1), forbidding the expanded-core pattern on r+1 original vertices gives the blowup density of the complete k-graph on r vertices, namely (r)_k/r^k. | [facets](EntropyTuran/Tents/ExpandedPattern.lean#L12) · [pattern](EntropyTuran/Tents/ExpandedPattern.lean#L16) · [complete_free](EntropyTuran/Tents/ExpandedComplete.lean#L30) · [theorem8_3](EntropyTuran/Tents/ExpandedTheorem.lean#L13) |
| [Lemma 8.4](https://arxiv.org/pdf/2412.08075v3#page=25) | For a symmetric random edge on a host avoiding the expanded-core pattern, x_i/(r−k+i) ≤ x_(j+1)−x_j. | [forest](EntropyTuran/Tents/ExpandedForest.lean#L105) · [overlap](EntropyTuran/Tents/ExpandedPattern.lean#L76) · [entropy_forest](EntropyTuran/Tents/ExpandedEntropy.lean#L26) · [finite_mixture](EntropyTuran/Tents/ExpandedEntropy.lean#L92) · [lemma8_4](EntropyTuran/Tents/ExpandedRatio.lean#L56) |
| [Lemma 8.5](https://arxiv.org/pdf/2412.08075v3#page=26) | The product of the t entries is bounded by the t-th power of the sum of y_i/(z+i), multiplied by the product of the denominators divided by t^t. | [lemma8_5](EntropyTuran/Tents/RelaxationMean.lean#L25) |
| [Claim 8.6](https://arxiv.org/pdf/2412.08075v3#page=26) | The sum of x_i/(r−k+i) from i=1 to k−1 is at most (k−1)x_k/r. | [claim8_6](EntropyTuran/Tents/RelaxationMean.lean#L50) · [relaxation_product](EntropyTuran/Tents/RelaxationProduct.lean#L9) |

## Other extremizers

| Paper | Statement | Lean |
| --- | --- | --- |
| [Section 9.2, the four-vertex bound and its equality case](https://arxiv.org/pdf/2412.08075v3#page=28) | For a symmetrically ordered random edge of a triple system in which no four vertices span three edges, the first entropy ratio is at most 1/3. The uniform oriented edge of the six-vertex system G₁ attains equality. | [K4MinusFree](EntropyTuran/Tents/FourVertex.lean#L12) · [four_vertex_ratio](EntropyTuran/Tents/FourVertex.lean#L68) · [sixVertex](EntropyTuran/Tents/SixVertex.lean#L9) · [sixVertex_uniform](EntropyTuran/Tents/SixVertex.lean#L13) · [sixVertex_card](EntropyTuran/Tents/SixVertex.lean#L14) · [sixVertex_pair](EntropyTuran/Tents/SixVertex.lean#L15) · [sixVertex_free](EntropyTuran/Tents/SixVertex.lean#L17) · [sixVertex_ratio](EntropyTuran/Tents/SixVertex.lean#L90) |

## Appendix

| Paper | Statement | Lean |
| --- | --- | --- |
| [Lemma A.1](https://arxiv.org/pdf/2412.08075v3#page=31) | The threshold condition bounds r(k − s) from below on the scale of s², bounds r − s on the scale of r, and approximates the threshold sum by a logarithm with error O(s/r). | [thresholdSum](EntropyTuran/Tents/ThresholdSum.lean#L9) · [threshold_lower](EntropyTuran/Tents/ThresholdSum.lean#L18) · [threshold_upper](EntropyTuran/Tents/ThresholdSum.lean#L31) · [lemmaA_1](EntropyTuran/Tents/ThresholdSum.lean#L107) |
| [Proposition A.2](https://arxiv.org/pdf/2412.08075v3#page=32) | If r/k tends to C≥1, the largest feasible positive s in (A.1) satisfies s/k → C(1−exp(−1/C)). | [largestFeasible](EntropyTuran/Tents/ThresholdLinear.lean#L10) · [largestFeasible_spec](EntropyTuran/Tents/ThresholdLinear.lean#L13) · [largestFeasible_log](EntropyTuran/Tents/ThresholdLinear.lean#L30) · [propositionA_2](EntropyTuran/Tents/ThresholdLinear.lean#L62) |
| [Proposition A.3](https://arxiv.org/pdf/2412.08075v3#page=32) | For fixed positive d and s = k − d, the least admissible r is asymptotic to k²/(2d). | [smallestRadius_spec](EntropyTuran/Tents/ThresholdQuadratic.lean#L52) · [propositionA_3](EntropyTuran/Tents/ThresholdQuadratic.lean#L58) |
