# The Oddtown problem modulo a composite number

Boris Bukh, Ting-Wei Chao and Zeyu Zheng. Statement numbers follow arXiv v2, revised 4 August 2026. This version includes both the lower-bound construction and the upper bounds. [Preprint](https://arxiv.org/abs/2509.00586v2) · [Versioned PDF](https://arxiv.org/pdf/2509.00586v2) · [Verification](AUDIT.md) · [Errata](ERRATA.md)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

An ℓ-Oddtown is a family whose set sizes are nonzero modulo ℓ and whose pairwise intersection sizes are zero modulo ℓ. Write ω for the number of distinct prime factors of ℓ and fℓ(n) for the maximum family size on n points. All logarithms in the bounds have base two.

**Our formalization** covers the results and proof steps linked below. [Lean package](Oddtown.lean)

**External formalization** of the classical modulus-two bound by Samuel Schlesinger. The source paper discusses this special case in its introduction. [External Lean source](https://github.com/cslib-community/cslib-frontier/blob/8d42db8f3cda35e24236cb80204c1005c1136c4a/CslibFrontier/Foundations/Combinatorics/SetFamily/Oddtown.lean)

## Main results

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [Theorem 1.1](https://arxiv.org/html/2509.00586v2#S1.Thmtheorem1) | The deficit from $\omega n$ is $O_\ell(n^{(\omega-2)/(\omega-1)}(\log_2 n)^C)$, with $C$ depending only on $\ell$. | [theorem1_1](Oddtown/LowerTheorem.lean#L20) · [lower_from_prescribed](Oddtown/LowerMain.lean#L12) |
| [Theorem 1.1, leading coefficient](https://arxiv.org/html/2509.00586v2#S1.Thmtheorem1) | The ratio $f_\ell(n)/n$ tends to $\omega$. | [theorem1_1_limit](Oddtown/LowerTheorem.lean#L29) · [blockCost_div_tendsto](Oddtown/LowerAsymptotic.lean#L9) |
| [§1, question of Babai and Frankl](https://arxiv.org/html/2509.00586v2#S1) | For every positive modulus with at least two distinct prime factors, the maximum eventually exceeds n, including for modulus six. | [eventually_exceeds_ground](Oddtown/LowerTheorem.lean#L36) |
| [Theorem 1.2](https://arxiv.org/html/2509.00586v2#S1.Thmtheorem2) | For every $n\ge 4$, the upper bound is $\omega n-2\omega\log_2 n+11$. | [theorem1_2](Oddtown/UpperTheorem.lean#L90) · [theorem1_2_family](Oddtown/UpperTheorem.lean#L37) · [theorem1_2_constants](Oddtown/UpperConstants.lean#L33) |
| [Theorem 1.3](https://arxiv.org/html/2509.00586v2#S1.Thmtheorem3) | With at least two odd prime divisors, the upper bound becomes $\omega n-(2\omega+\varepsilon)\log_2 n$ for sufficiently large $n$. The constant $\varepsilon$ is one twentieth of the sum of $p^{-2}$ over odd prime divisors after the smallest. | [theorem1_3](Oddtown/MatrixMain.lean#L48) · [epsilon](Oddtown/SharpDefinitions.lean#L28) · [epsilon_pos](Oddtown/SharpDefinitions.lean#L30) · [theorem1_3_of_component_rank](Oddtown/SharpUpper.lean#L11) · [good_component_estimate](Oddtown/SharpComponent.lean#L30) · [good_prime_weight](Oddtown/SharpPrimes.lean#L10) |
| [§1, Figure 1 and its construction](https://arxiv.org/html/2509.00586v2#S1) | The binary block matrix has 2^a+b rows, a+2^b columns, distinct rows and columns, and rank a+b. | [figure_dimensions](Oddtown/Figure.lean#L29) · [figure_binary](Oddtown/Figure.lean#L33) · [figure_distinct_rows](Oddtown/Figure.lean#L37) · [figure_distinct_columns](Oddtown/Figure.lean#L57) · [figure_rank](Oddtown/Figure.lean#L79) · [figure_trivial_bound](Oddtown/FigureBounds.lean#L27) · [figure_log_dimension](Oddtown/FigureBounds.lean#L56) · [figure_log_dimension_asymptotic](Oddtown/FigureBounds.lean#L70) |
| [§1, conjectured uniform improvement](https://arxiv.org/html/2509.00586v2#S1) | An absolute positive improvement in the binary-matrix rank bound may hold simultaneously at every odd prime. | [UniformMatrixImprovement](Oddtown/FigureUniformMatrix.lean#L11) |
| [§1, implication following Figure 1](https://arxiv.org/html/2509.00586v2#S1) | The conjectured matrix improvement would imply a positive saving in Theorem 1.3 independent of the modulus. | [uniform_saving_of_uniform_rank](Oddtown/FigureUniform.lean#L57) |

## The lower-bound construction

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [§1, the extremal function](https://arxiv.org/html/2509.00586v2#S1) | A family has nonzero set sizes and zero pairwise intersection sizes modulo ℓ. The maximum on n points is fℓ(n). | [IsOddtown](Oddtown/Basic.lean#L10) · [maxSize](Oddtown/Basic.lean#L14) · [exists_maxSize](Oddtown/Basic.lean#L23) |
| [Definition 2.1](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem1) | Inner rank is the least width of a matrix factorization over the specified ring. | [FactorsThrough](Oddtown/InnerRank.lean#L11) · [innerRank](Oddtown/InnerRank.lean#L35) · [factorsThrough_iff](Oddtown/InnerRank.lean#L41) |
| [§2.1, field rank and the prime-power example](https://arxiv.org/html/2509.00586v2#S2.SS1) | Over a field inner rank equals matrix rank. The matrix pI vanishes modulo p but has inner rank at least m/2 modulo p². | [innerRank_eq_rank](Oddtown/RankRemarks.lean#L12) · [scaled_identity_mod_p](Oddtown/RankRemarks.lean#L62) · [scaled_identity_rank](Oddtown/RankRemarks.lean#L43) |
| [Proposition 2.2(i)–(iv)](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem2) | Transpose preserves inner rank. Products, Kronecker products and block-diagonal sums satisfy the stated rank bounds. | [innerRank_transpose](Oddtown/InnerRank.lean#L54) · [innerRank_mul](Oddtown/InnerRank.lean#L60) · [innerRank_kronecker](Oddtown/InnerRank.lean#L68) · [innerRank_blockDiagonal](Oddtown/InnerRank.lean#L77) |
| [Lemma 2.3](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem3) | The projective matrix has row weight $q^{s-1}$ and any two distinct rows meet in $(q-1)q^{s-2}$ columns. | [card_points](Oddtown/Projective.lean#L27) · [card_support](Oddtown/Projective.lean#L83) · [card_inter_support](Oddtown/Projective.lean#L110) |
| [§2.2, the projective plane of order three](https://arxiv.org/html/2509.00586v2#S2.SS2) | The thirteen line complements on thirteen projective points form a 6-Oddtown. Each has size nine and two distinct complements meet in six points. | [plane_three](Oddtown/ProjectivePlane.lean#L12) |
| [Proposition 2.4 and (2)](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem4) | For $q=p^e$ the inner rank over $\mathbb Z/p^\alpha\mathbb Z$ is at most $C_0s^{e\varphi(p^\alpha)}$. | [proposition2_4](Oddtown/ProjectiveRank.lean#L61) · [rank_from_basis](Oddtown/ProjectiveRank.lean#L28) · [power_indicator](Oddtown/ProjectiveFactor.lean#L43) · [factored_det_power](Oddtown/ProjectiveFactor.lean#L25) |
| [Proposition 2.5 and (3)–(6)](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem5) | At each sufficiently large real scale R there is a square Oddtown block with order in [cR,R] and the stated low ranks at all other prime powers. | [proposition2_5](Oddtown/LowerProjective.lean#L22) · [choose_dimensions](Oddtown/LowerProjectiveScale.lean#L66) · [block_odd](Oddtown/LowerProjectiveTensor.lean#L62) · [block_rank_bound](Oddtown/LowerProjectiveBounds.lean#L47) |
| [Proposition 2.6 and (7)](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem6) | A square Oddtown block of prescribed integer order m has all the required small ranks away from the distinguished prime. | [proposition2_6](Oddtown/LowerTheorem.lean#L12) · [fill_prescribed_order](Oddtown/LowerPrescribed.lean#L102) · [maxBlockDegree](Oddtown/LowerDegree.lean#L10) |
| [Lemma 2.7](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem7) | Inner rank modulo ℓ is the maximum inner rank over its prime-power components. | [lemma2_7](Oddtown/ComponentRank.lean#L43) · [factorsThrough_components](Oddtown/ComponentRank.lean#L20) |
| [Lemma 2.8 and (8)](https://arxiv.org/html/2509.00586v2#S2.Thmtheorem8) | At most $(2\ell-1)(\ell-1)^2r$ binary columns cancel a mixed block of inner rank $r$ and contribute zero to both diagonal Gram blocks. | [lemma2_8](Oddtown/Correction.lean#L54) |
| [§2.4, equations (9)–(11)](https://arxiv.org/html/2509.00586v2#S2.SS4) | Superimposing ω equal-order blocks gives ωm distinct sets on a ground set of n elements. | [superimpose](Oddtown/LowerGluing.lean#L83) · [realize](Oddtown/LowerTensor.lean#L72) · [le_maxSize](Oddtown/LowerGluing.lean#L9) |
| [§2.4, two prime factors and modulus 6](https://arxiv.org/html/2509.00586v2#S2.SS4) | For $\omega=2$ the deficit has only logarithmic growth. For $\ell=6$ the bounds are $2n-O((\log_2 n)^3)$ and $2n-4\log_2 n+11$. | [two_prime_factors_lower](Oddtown/LowerTheorem.lean#L44) · [degree_six](Oddtown/LowerDegree.lean#L24) · [modulus_six](Oddtown/LowerTheorem.lean#L50) |

## The upper bounds

| Paper statement | Mathematical content | Lean |
| --- | --- | --- |
| [§1, prime-power and trivial bounds](https://arxiv.org/html/2509.00586v2#S1) | Partitioning by nonzero prime-power residues gives fℓ(n)≤ωn. | [component_bound](Oddtown/UpperComponents.lean#L115) · [active_cover](Oddtown/UpperComponents.lean#L40) · [trivial_bound](Oddtown/UpperComponents.lean#L122) |
| [§1, prime-power equality](https://arxiv.org/html/2509.00586v2#S1) | For every prime power ℓ, the exact maximum on n ground elements is n. | [prime_power_max](Oddtown/RankRemarks.lean#L67) |
| [Lemma 3.1](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem1) | Twice the mod-p span dimension of the isotropic vectors plus the number of anisotropic vectors is at most n. | [lemma3_1](Oddtown/UpperComponents.lean#L11) · [primePower_right_inverse](Oddtown/UpperDual.lean#L23) · [independent_gram_bound](Oddtown/UpperGram.lean#L41) |
| [Lemma 3.2](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem2) | A d-dimensional subspace over a field contains at most 2^d binary vectors. | [cube_bound_of_mem](Oddtown/Cube.lean#L42) · [pivot_coordinates](Oddtown/Cube.lean#L11) |
| [§3.1, equations (12)–(14)](https://arxiv.org/html/2509.00586v2#S3.SS1) | The size of an active family plus twice the rank of the complementary incidence family is at most n, giving the logarithmic saving. | [component_rank_bound](Oddtown/UpperComponents.lean#L82) · [component_log_bound](Oddtown/UpperTheorem.lean#L11) |
| [Lemma 3.3](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem3) | For an odd prime $p$ and $36\log_2 p\le d\le 3\log_2 c$, a binary matrix with $k$ distinct rows and $c$ distinct columns has rank $d\ge(1+1/(36p^2))(\log_2 k-2)$. | [lemma3_3](Oddtown/MatrixMain.lean#L23) · [normalize_binary_rows](Oddtown/Normalize.lean#L55) · [pivot_normalization](Oddtown/Normalize.lean#L19) |
| [Lemma 3.4](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem4) | At most one odd prime divisor is bad, or the size is at most $\omega n-n^{1/5}+\omega\ell$. | [lemma3_4](Oddtown/BadPrimes.lean#L16) · [badPrimes](Oddtown/BadPrimes.lean#L11) · [common_columns](Oddtown/RepeatedColumns.lean#L18) · [erase_columns](Oddtown/RepeatedColumns.lean#L56) |
| [Lemma 3.5](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem5) | The probability that all output coordinates are binary is at most $3\cdot 2^{-d/(36p^2)}$ for uniform binary input and $36\log_2 p\le d\le3\log_2 c$. | [lemma3_5](Oddtown/MatrixMain.lean#L12) · [admissible_selection](Oddtown/Cover.lean#L52) · [inversion](Oddtown/Inversion.lean#L11) · [binaryMass_le](Oddtown/Inversion.lean#L21) |
| [Proposition 3.6](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem6) | The Fourier magnitude is bounded by $\exp(-\pi^2\sigma(\xi)/(2p^2))$, where $\sigma(\xi)$ sums the squared centered row dot products. | [proposition3_6](Oddtown/FourierLaw.lean#L52) · [transform_binaryMass](Oddtown/FourierLaw.lean#L38) · [character_factor_bound](Oddtown/CharacterBounds.lean#L25) |
| [Lemma 3.7 and (16)–(17)](https://arxiv.org/html/2509.00586v2#S3.Thmtheorem7) | Some $\sigma$-admissible submatrix has at least $(\log_2 c-\sigma-(\sigma+d)H(\sigma/(\sigma+d)))/\log_2 p-1$ columns. | [lemma3_7](Oddtown/Cover.lean#L43) · [maximal_cover](Oddtown/CoverSelection.lean#L40) · [short_vector_entropy](Oddtown/CoverEntropy.lean#L11) |

## Sources used in the proofs

The prime-power cap in the covering argument is proved independently by modular linear algebra. Lemma 3.2 uses a coordinate projection proof of the binary cube bound cited by the authors. [Babai and Frankl](https://doi.org/10.1016/0097-3165(80)90063-1) · [Odlyzko](https://experts.umn.edu/en/publications/on-the-ranks-of-some-0-1-matrices-with-constant-row-sums/) · [Paper bibliography](https://arxiv.org/html/2509.00586v2#bib)

The authors suggest that the improvement in Lemma 3.3 might admit an absolute constant independent of p. This remains an open question in the paper. [Discussion following Figure 1](https://arxiv.org/html/2509.00586v2#S1)

## License

The Lean source is independently written and licensed under CC BY-NC-SA 4.0. Credit for the mathematical results and source proof strategies belongs to Boris Bukh, Ting-Wei Chao and Zeyu Zheng. The versioned preprint carries the same license. Mathlib and its dependencies retain their own licenses. [Package license](../LICENSE) · [Preprint license record](https://arxiv.org/abs/2509.00586v2) · [Official legal code](https://creativecommons.org/licenses/by-nc-sa/4.0/legalcode.en)
