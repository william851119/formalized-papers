# Empty axis-parallel boxes

Boris Bukh and Ting-Wei Chao. The statement numbers and page links follow arXiv v3, revised 25 February 2021. The article appeared in *International Mathematics Research Notices* 2022(18), pp. 13811–13828. [Preprint](https://arxiv.org/abs/2009.05820v3) · [Published article](https://doi.org/10.1093/imrn/rnab123) · [Verification](AUDIT.md) · [Errata](ERRATA.md)

<!-- coverage:start -->

**Coverage** — Done · Proposition 8 holds for $d \ge 2$. [Errata](ERRATA.md)

<!-- coverage:end -->

For a finite set in the unit cube, dispersion is the volume of its largest empty open axis-parallel box. Write $m_d(n)$ for the optimal dispersion over $n$-point configurations, and $c_d$ for the limit of $nm_d(n)$ at fixed dimension. In the upper-bound construction, $\gamma$ is the product of the coordinate bases. Logarithms are natural.

**Our formalization** follows the lower-bound averaging and shaving arguments, the two-stage upper construction and its deterministic implementation, and the torus shift argument. [Lean package](EmptyBoxes.lean) · [Detailed coverage](coverage.json)

**External formalizations**. The source search identified no separate Lean formalization of this paper. [Verification notes](AUDIT.md)

## Dispersion and the main theorems

| Paper statement | Mathematical content | Lean declarations |
| --- | --- | --- |
| [§1, dispersion and extremal configurations](https://arxiv.org/pdf/2009.05820v3#page=1) | The volume is the product of the side lengths of an open box. Dispersion takes the largest empty volume and optimizes over exactly n points in the closed unit cube. | [Box.InUnit](EmptyBoxes/Basic.lean#L20) · [Box.Contains](EmptyBoxes/Basic.lean#L22) · [Box.EmptyOf](EmptyBoxes/Basic.lean#L26) · [Box.vol](EmptyBoxes/Basic.lean#L24) · [dispersion](EmptyBoxes/Basic.lean#L41) · [minDispersion](EmptyBoxes/Basic.lean#L45) · [dispersion_attained](EmptyBoxes/Maximum.lean#L29) · [le_minDispersion_iff](EmptyBoxes/Maximum.lean#L77) |
| [§1, existence of the asymptotic constant](https://arxiv.org/pdf/2009.05820v3#page=1) | For fixed dimension, $n m_d(n)$ converges to $c_d$. | [asymptoticDispersion](EmptyBoxes/Limit.lean#L22) · [limit_from_slabs](EmptyBoxes/Limit.lean#L27) · [projected_dispersion](EmptyBoxes/LimitBounds.lean#L12) · [scaled_dispersion_bounded](EmptyBoxes/LimitBounds.lean#L33) · [dispersion_limit](EmptyBoxes/LimitBounds.lean#L60) |
| [Theorem 1 and (1)](https://arxiv.org/pdf/2009.05820v3#page=2) | $m_d(n)\ge \frac{2d}{en}(1-4d n^{-1/d})$. | [theorem1](EmptyBoxes/LowerTheorems.lean#L12) |
| [Theorem 2](https://arxiv.org/pdf/2009.05820v3#page=2) | At most $n$ points suffice for dispersion at most $8000d^2\log(d)/n$. | [theorem2](EmptyBoxes/UpperTheorem.lean#L18) |
| [Theorem 3 and both numerical consequences](https://arxiv.org/pdf/2009.05820v3#page=2) | $c_d\ge R_0\exp(-(R_0-T)/(2d))$. In particular $c_d\ge(2d/e)(1+e^{-2d})$ and $c_2\ge1.50476$. | [theorem3](EmptyBoxes/Asymptotic.lean#L9) · [theorem3_general](EmptyBoxes/Asymptotic.lean#L15) · [theorem3_plane](EmptyBoxes/Asymptotic.lean#L21) · [improved_parameters](EmptyBoxes/LowerConstants.lean#L28) · [planar_parameters](EmptyBoxes/LowerConstants.lean#L13) |
| [§1, introductory lower bound](https://arxiv.org/pdf/2009.05820v3#page=1) | $m_d(n)\ge1/(n+1)$. | [elementary_dispersion](EmptyBoxes/Consequences.lean#L9) |
| [§3, stronger bound before Theorem 2](https://arxiv.org/pdf/2009.05820v3#page=9) | $m_d(b)\le6000d(d+1)\log(d)/(b+1)$ and $c_d\le6000d(d+1)\log(d)$. | [finite_upper_before_theorem2](EmptyBoxes/Consequences.lean#L23) · [asymptotic_upper_before_theorem2](EmptyBoxes/Consequences.lean#L29) |
| [§1, attainment of the optimum](https://arxiv.org/pdf/2009.05820v3#page=1) | An exactly n-point configuration attains the optimal dispersion. | [minDispersion_attained](EmptyBoxes/Minimum.lean#L57) |

## The lower-bound proof

| Paper statement | Mathematical content | Lean declarations |
| --- | --- | --- |
| [§2, radial change of variables](https://arxiv.org/pdf/2009.05820v3#page=2) | The volume parameter of a point in a centered cube has constant density $1/n$ on the parameter interval. | [radialParameter_map](EmptyBoxes/RadialWeight.lean#L47) · [radial_weight_integral](EmptyBoxes/RadialWeight.lean#L81) |
| [§2, averaging inequality (2)](https://arxiv.org/pdf/2009.05820v3#page=2) | Some center has total weight at most the integral of the weight divided by the volume of the set of centers. | [averaging](EmptyBoxes/Averaging.lean#L12) |
| [Lemma 4 and (3)–(4)](https://arxiv.org/pdf/2009.05820v3#page=3) | Shaving gives an empty box of volume at least the original volume times the product of the square roots of the relative sup norms. | [dominant_spec](EmptyBoxes/Shaving.lean#L20) · [shave_coordinate](EmptyBoxes/Shaving.lean#L51) · [lemma4](EmptyBoxes/Shaving.lean#L61) |
| [§2, simple and capped logarithmic weights (5)](https://arxiv.org/pdf/2009.05820v3#page=4) | The two weight integrals are $R_0$ and $R_0-T$. When the sum lies below the cap, every contributing point uses the logarithmic branch. | [logWeight](EmptyBoxes/WeightFunction.lean#L10) · [logWeight_integral](EmptyBoxes/Weights.lean#L10) · [weight_product](EmptyBoxes/WeightProduct.lean#L30) · [cap_inactive](EmptyBoxes/WeightProduct.lean#L61) · [weighted_empty_box](EmptyBoxes/WeightedBox.lean#L13) · [simple_weight_constant](EmptyBoxes/LowerScale.lean#L45) · [capped_limit](EmptyBoxes/LowerTheorems.lean#L50) |

## Good boxes and the two-stage construction

| Paper statement | Mathematical content | Lean declarations |
| --- | --- | --- |
| [§3, prime bases](https://arxiv.org/pdf/2009.05820v3#page=5) | The bases are distinct primes with $2d+1<p_i\le d^3$ and $\log\gamma\le3d\log d$. | [basePrime_prime](EmptyBoxes/PrimeBases.lean#L66) · [basePrime_injective](EmptyBoxes/PrimeBases.lean#L69) · [basePrime_large](EmptyBoxes/PrimeBases.lean#L87) · [basePrime_le_cube](EmptyBoxes/PrimeBases.lean#L97) · [prime_product_log](EmptyBoxes/UpperEndgame.lean#L11) · [prime_product_bounds](EmptyBoxes/ShrunkBox.lean#L10) |
| [§3, canonical boxes and digit reversal](https://arxiv.org/pdf/2009.05820v3#page=5) | The indices of radical-inverse points in a canonical box form one arithmetic progression. | [reverseDigits](EmptyBoxes/Radical.lean#L6) · [radical_prefix](EmptyBoxes/Radical.lean#L78) · [radical_cell](EmptyBoxes/Radical.lean#L89) · [halton](EmptyBoxes/Canonical.lean#L31) · [canonical_preimage](EmptyBoxes/Canonical.lean#L66) |
| [Definition 5 and (6)](https://arxiv.org/pdf/2009.05820v3#page=5) | A good pair consists of a canonical box and a half-open three-digit refinement of volume in $[1/(4n),1/n]$. | [GoodPair](EmptyBoxes/GoodBoxes.lean#L7) · [GoodPair.Mem](EmptyBoxes/GoodBoxes.lean#L22) · [GoodPair.volume_ratio](EmptyBoxes/GoodBoxes.lean#L36) · [GoodPair.step_upper](EmptyBoxes/Rounding.lean#L88) · [GoodPair.step_lower](EmptyBoxes/Rounding.lean#L92) |
| [Claim 1](https://arxiv.org/pdf/2009.05820v3#page=6) | There are at most $\gamma^{12}$ sets of allowed progression indices. | [descriptor_spec](EmptyBoxes/Descriptors.lean#L80) · [claim1](EmptyBoxes/Descriptors.lean#L112) |
| [Claim 2](https://arxiv.org/pdf/2009.05820v3#page=7) | There are at most $\gamma^{16}$ rounded types. | [roundedA](EmptyBoxes/Rounding.lean#L10) · [roundedD](EmptyBoxes/Rounding.lean#L11) · [claim2](EmptyBoxes/Representatives.lean#L15) |
| [Claim 3, corrected transfer](https://arxiv.org/pdf/2009.05820v3#page=7) | A hit of the rounded progression in the smaller window gives a hit of the original progression in the larger window. | [roundA_bounds](EmptyBoxes/Rounding.lean#L13) · [roundD_bounds](EmptyBoxes/Rounding.lean#L22) · [claim3](EmptyBoxes/Rounding.lean#L37) |
| [Claim 4](https://arxiv.org/pdf/2009.05820v3#page=7) | The clipped rounded progression has at least $\gamma^4/16+1$ points. | [period_count](EmptyBoxes/Period.lean#L105) · [representative_spec](EmptyBoxes/Representatives.lean#L27) · [claim4](EmptyBoxes/Representatives.lean#L84) |
| [Claim 5](https://arxiv.org/pdf/2009.05820v3#page=8) | A uniform starting index hits the clipped physical progression with probability at least $1/(32\gamma^3)$. | [physicalTarget_spec](EmptyBoxes/PhysicalSamples.lean#L15) · [claim5](EmptyBoxes/PhysicalSamples.lean#L32) |
| [§3, first-stage sample and hitting set](https://arxiv.org/pdf/2009.05820v3#page=8) | A set of radical-inverse points of size at most $900n\log\gamma$ hits every good box. | [independent_samples](EmptyBoxes/Sampling.lean#L52) · [physical_independent_samples](EmptyBoxes/PhysicalSamples.lean#L50) · [inputIndices_card](EmptyBoxes/FirstStage.lean#L11) · [inputIndices_hit](EmptyBoxes/FirstStage.lean#L22) · [firstStage](EmptyBoxes/FirstStage.lean#L63) · [firstStage_basePrimes](EmptyBoxes/UpperTheorem.lean#L7) |
| [Claim 6](https://arxiv.org/pdf/2009.05820v3#page=8) | An interval contains an inward-rounded interval retaining at least $1-2/p$ of its length. | [shrink_next_mesh](EmptyBoxes/Shrink.lean#L32) · [claim6](EmptyBoxes/Shrink.lean#L84) |
| [Claim 7](https://arxiv.org/pdf/2009.05820v3#page=8) | Every volume-$1/n$ box with no bad coordinate contains a good box. | [BadInterval](EmptyBoxes/Shrink.lean#L13) · [good_coordinate](EmptyBoxes/GoodCoordinates.lean#L21) · [claim7](EmptyBoxes/ShrunkBox.lean#L42) |
| [Claim 8, corrected prime selection](https://arxiv.org/pdf/2009.05820v3#page=9) | At most one of the diagonal shifts is bad in any one coordinate. | [gridShift](EmptyBoxes/BadShifts.lean#L8) · [claim8](EmptyBoxes/BadShifts.lean#L64) |
| [§3, translated copies and inset rescaling](https://arxiv.org/pdf/2009.05820v3#page=9) | The union of $d+1$ translates meets all sufficiently large boxes. Rescaling the inset cube gives dispersion at most $2/n$ at the admissible scale. | [translated_hitting](EmptyBoxes/Translated.lean#L17) · [second_stage_explicit](EmptyBoxes/Rescaled.lean#L18) · [second_stage](EmptyBoxes/Rescaled.lean#L76) · [subbox_of_volume](EmptyBoxes/VolumeSubset.lean#L11) |
| [§1 and §3, the slab comparison](https://arxiv.org/pdf/2009.05820v3#page=1) | If $n<k(b+1)$ then $m_d(b)\le k\,m_d(n)$. The construction transfers to arbitrary point budgets. | [extract_slab](EmptyBoxes/Slabs.lean#L85) · [slab_transfer](EmptyBoxes/Slabs.lean#L94) · [pad_points](EmptyBoxes/Padding.lean#L28) · [upper_slab_construction](EmptyBoxes/UpperEndgame.lean#L30) |

## Deterministic algorithm

| Paper statement | Mathematical content | Lean declarations |
| --- | --- | --- |
| [Definition 6](https://arxiv.org/pdf/2009.05820v3#page=10) | Systems of three-digit congruences determine a $\gamma^3$-periodic family of possible progression multipliers. | [Descriptor](EmptyBoxes/Descriptors.lean#L40) · [accepts](EmptyBoxes/Descriptors.lean#L43) · [descriptor_card](EmptyBoxes/Descriptors.lean#L50) · [multiplierFamily](EmptyBoxes/Descriptors.lean#L109) · [accepts_mod](EmptyBoxes/Period.lean#L6) |
| [Definition 7](https://arxiv.org/pdf/2009.05820v3#page=10) | A representative is a clipped and rescaled progression encoded by two rounded coefficients and a residue system. | [TypeCode](EmptyBoxes/Representatives.lean#L8) · [typeA](EmptyBoxes/Representatives.lean#L10) · [typeD](EmptyBoxes/Representatives.lean#L11) · [representative](EmptyBoxes/Representatives.lean#L22) · [representative_spec](EmptyBoxes/Representatives.lean#L27) · [equal_rounded_endpoints](EmptyBoxes/RoundingBoundary.lean#L44) |
| [Claim 9](https://arxiv.org/pdf/2009.05820v3#page=11) | The representative family has at most $\gamma^{28}$ members. | [claim9](EmptyBoxes/Representatives.lean#L40) |
| [Claim 10](https://arxiv.org/pdf/2009.05820v3#page=11) | A uniformly chosen length-$\gamma^8$ window hits each representative with probability at least $1/(32\gamma^3)$. | [disjoint_windows](EmptyBoxes/Windows.lean#L10) · [representative_sep](EmptyBoxes/Windows.lean#L50) · [window_probability](EmptyBoxes/Windows.lean#L62) · [claim10](EmptyBoxes/Windows.lean#L74) |
| [§4, preprocessing by conditional expectations](https://arxiv.org/pdf/2009.05820v3#page=11) | A deterministic set of at most $900\gamma^3\log\gamma$ starts hits every representative. Its computation depends only on the dimension. | [greedy_spec](EmptyBoxes/Greedy.lean#L45) · [greedy_decay](EmptyBoxes/Greedy.lean#L95) · [preprocess_spec](EmptyBoxes/Preprocessing.lean#L54) · [cachedStarts_eq](EmptyBoxes/AlgorithmCost.lean#L36) · [preprocessing_dimension](EmptyBoxes/AlgorithmCost.lean#L79) |
| [§4, consecutive radical-inverse coordinates](https://arxiv.org/pdf/2009.05820v3#page=12) | A base-p carry update computes each next radical-inverse vector. The amortized digit count supplies the linear online term. | [increment_correct](EmptyBoxes/Consecutive.lean#L35) · [blockFrom_values](EmptyBoxes/Consecutive.lean#L107) · [generated_block_cost](EmptyBoxes/Consecutive.lean#L134) · [nextVector_correct](EmptyBoxes/Online.lean#L16) · [emittedVectors_mem](EmptyBoxes/Online.lean#L46) · [emittedVectors_length](EmptyBoxes/Online.lean#L56) · [algorithm_work](EmptyBoxes/Online.lean#L64) |
| [§4, deterministic output and operation count](https://arxiv.org/pdf/2009.05820v3#page=12) | The algorithm outputs a configuration satisfying Theorem 2 in $d^{O(d)}+O(dn)$ arithmetic operations. | [preparedVectors_set](EmptyBoxes/RationalOutput.lean#L34) · [preparedVectors_length](EmptyBoxes/RationalOutput.lean#L56) · [filterSlab_geometry](EmptyBoxes/SlabAlgorithm.lean#L61) · [filterSlab_budget](EmptyBoxes/SlabBudget.lean#L11) · [outputVectors](EmptyBoxes/OutputMain.lean#L46) · [deterministic_output](EmptyBoxes/OutputMain.lean#L53) · [deterministic_work](EmptyBoxes/OutputCost.lean#L9) |

## Toroidal dispersion and the final question

| Paper statement | Mathematical content | Lean declarations |
| --- | --- | --- |
| [§4, toroidal boxes and dispersion](https://arxiv.org/pdf/2009.05820v3#page=12) | An open arc is represented by a lift of its start and its length. Toroidal dispersion uses products of these arcs and canonical points modulo one. | [Arc](EmptyBoxes/Torus.lean#L9) · [Arc.contains_fract](EmptyBoxes/Torus.lean#L19) · [TorusBox.vol](EmptyBoxes/Torus.lean#L85) · [minTorusDispersion](EmptyBoxes/Torus.lean#L110) |
| [§4, variation and equation (8)](https://arxiv.org/pdf/2009.05820v3#page=12) | The grid average of the logarithmic loss is at least its integral minus $2\log(2)/d$. The integral is $(\log 2-1)$ times the interval length. | [Arc.variation_le](EmptyBoxes/TorusVariation.lean#L100) · [Arc.variation_attained](EmptyBoxes/TorusVariation.lean#L119) · [Arc.grid_integral](EmptyBoxes/TorusVariation.lean#L135) · [Arc.loss_integral](EmptyBoxes/TorusIntegral.lean#L10) |
| [§4, largest ordinary subbox and common shift](https://arxiv.org/pdf/2009.05820v3#page=13) | One of the $d$ diagonal shifts retains an ordinary subbox of relative volume at least $(2/e)^d/4$. | [Arc.unwrap](EmptyBoxes/Torus.lean#L47) · [TorusBox.unwrap](EmptyBoxes/Torus.lean#L93) · [TorusBox.unwrap_maximal](EmptyBoxes/TorusLargest.lean#L49) · [torus_good_shift](EmptyBoxes/TorusBound.lean#L11) · [shifted_bound](EmptyBoxes/TorusConstruction.lean#L87) |
| [Proposition 8, corrected range](https://arxiv.org/pdf/2009.05820v3#page=12) | $m_{\mathbb T^d}(n)\le 32000(e/2)^d d^3\log(d)/n$. | [torus_projection](EmptyBoxes/TorusConstruction.lean#L51) · [proposition8](EmptyBoxes/TorusBound.lean#L51) |
| [§4, one-dimensional torus](https://arxiv.org/pdf/2009.05820v3#page=12) | The optimal dispersion on the circle is exactly $1/n$. | [circle_gap](EmptyBoxes/TorusGap.lean#L9) · [torus_dimension_one](EmptyBoxes/TorusGap.lean#L71) |
| [§4, final conjecture](https://arxiv.org/pdf/2009.05820v3#page=13) | The conjectured asymptotic order is $c_d=\Theta(d\log d)$ as the dimension increases. | [DispersionConjecture](EmptyBoxes/SourceStatements.lean#L39) |

## External input used in the proof

The slab comparison attributed to Dumitrescu and Jiang supplies the passage between point budgets and the fixed-dimensional limit. The Lean proof partitions the cube, counts the points in each slab and rescales a least-populated slab. The prime-size estimate is proved independently by bounding prime factors of a binomial coefficient. [Dumitrescu and Jiang, *Computational Geometry Column 60*](https://adriandumitrescu.org/column60.pdf) · [slab_transfer](EmptyBoxes/Slabs.lean#L94) · [dispersion_limit](EmptyBoxes/LimitBounds.lean#L60) · [basePrime_le_cube](EmptyBoxes/PrimeBases.lean#L97)

The paper also suggests improving the boundary error in Theorem 1 by averaging over elongated boxes. Its final conjecture concerns the growth of $c_d$. [Discussion of the boundary error](https://arxiv.org/pdf/2009.05820v3#page=10) · [Final conjecture](https://arxiv.org/pdf/2009.05820v3#page=13)

## License

The independently written Lean code is licensed under CC BY-NC-SA 4.0. Credit for the mathematical results and proof strategies belongs to Boris Bukh and Ting-Wei Chao. The arXiv v3 preprint carries CC BY-NC-SA 4.0. The Oxford edition and third-party dependencies retain their respective terms. [Package license](../LICENSE) · [arXiv license record](https://arxiv.org/abs/2009.05820v3) · [Official legal text](https://creativecommons.org/licenses/by-nc-sa/4.0/legalcode.en)
