# The Nikodym Set problem over finite fields

Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu and Shengtong Zhang study how many points a Nikodym set in $\mathbb F_q^d$ can omit. A Nikodym set contains a punctured line through every ambient point. The weak version requires such a line only through each omitted point. [Paper, §1](https://arxiv.org/pdf/2612.02415v1#page=1)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

## Paper statements and Lean proofs

### Main results

| Paper statement | Mathematical result | Lean declaration |
| --- | --- | --- |
| [Theorem 1.1](https://arxiv.org/pdf/2612.02415v1#page=2) | Weak sets over all finite fields and the construction of strong sets over large prime fields. | [finite_field_nikodym](Nikodym/MainTheorem.lean#L10) |
| [Theorem 1.2](https://arxiv.org/pdf/2612.02415v1#page=2) | Upper bound on the maximum size of an induced matching. | [induced_matching_upper](Nikodym/UpperTheorems.lean#L38) |
| [Theorem 1.3](https://arxiv.org/pdf/2612.02415v1#page=3) | Lower bound on the maximum size of a product matching over large prime fields. | [product_matching_lower](Nikodym/LowerConstruction.lean#L74) |
| [Corollaries in §1](https://arxiv.org/pdf/2612.02415v1#page=2) | Sharp logarithmic exponent for the largest strong-set complement over primes, and density tending to one for weak sets over all finite fields. | [sharp_prime_exponent](Nikodym/SharpExponent.lean#L30) · [weak_density_one](Nikodym/SharpExponent.lean#L61) |
| [§1, complement argument](https://arxiv.org/pdf/2612.02415v1#page=2) | Weak sets correspond to complements of induced matchings. A product matching gives a strong Nikodym complement in dimension at least two. | [weak_iff_compl_matching](Nikodym/Incidence.lean#L29) · [complement_of_product_matching](Nikodym/Incidence.lean#L55) |

### Polynomial upper bound

| Paper statement | Mathematical result | Lean declaration |
| --- | --- | --- |
| [§2.1, matchings in a variety](https://arxiv.org/pdf/2612.02415v1#page=3) | Geometric incidence conditions, the number of rational points on a line, and attainment of the maximum. | [matchingIn_iff_geometric](Nikodym/RationalLines.lean#L47) · [rational_line_ncard](Nikodym/VarietyMatching.lean#L26) · [varietyIM_attained](Nikodym/VarietyMatching.lean#L13) |
| [Theorem 2.1](https://arxiv.org/pdf/2612.02415v1#page=3) | Upper bound on a matching contained in an irreducible variety of dimension $r$, with a factor of its degree. | [variety_matching_upper](Nikodym/UpperTheorems.lean#L28) |
| [Lemma 2.2](https://arxiv.org/pdf/2612.02415v1#page=4) | A polynomial of controlled degree vanishes on every matched line and cuts the variety properly. | [cutting_polynomial](Nikodym/CuttingPolynomial.lean#L12) |
| [§2.1, induction step](https://arxiv.org/pdf/2612.02415v1#page=4) | Curves give the base case. The dimension drops on every component of a cut, and Bézout bounds the sum of their degrees. | [curve_matching](Nikodym/MatchingBase.lean#L52) · [cut_component_dimension](Nikodym/SectionDimension.lean#L71) · [bezout_multiplicity](Nikodym/Bezout.lean#L13) · [induction_from_cut](Nikodym/VarietyInduction.lean#L22) |
| [§2.2, full-space count](https://arxiv.org/pdf/2612.02415v1#page=4) | The truncated Taylor map gives a vanishing polynomial from the binomial dimension inequality. | [unmatchedTaylor_dimensions](Nikodym/FullSpaceCount.lean#L28) · [full_space_polynomial_of_count](Nikodym/FullSpaceCount.lean#L38) · [full_space_dense_count](Nikodym/FullSpaceDense.lean#L23) |
| [Definitions 2.3 and 2.4](https://arxiv.org/pdf/2612.02415v1#page=5) | Global affine Hilbert function and local Hilbert–Samuel function. | [hilbertFunction](Nikodym/Hilbert.lean#L23) · [hilbertSamuel](Nikodym/Hilbert.lean#L33) |
| [Lemma 2.5](https://arxiv.org/pdf/2612.02415v1#page=6) | A strict inequality between the global dimension and the local jet conditions forces a polynomial to vanish on the matching lines. | [polynomial_from_hilbert_inequality_int](Nikodym/ParameterKernel.lean#L142) · [lineRestriction_vanish_of_jets](Nikodym/ParameterKernel.lean#L94) |
| [Lemma 2.6](https://arxiv.org/pdf/2612.02415v1#page=6) | The sum of local jet dimensions is bounded by the global Hilbert function at the stated degree. | [sum_hilbert_samuel_grid](Nikodym/Hilbert.lean#L105) |
| [§2.4, interpolation step in Lemma 2.6](https://arxiv.org/pdf/2612.02415v1#page=6) | The printed selector identity has a counterexample. Frobenius gives the prescribed jets, then grid reduction gives the degree bound. | [refute_printedSelectorClaim_all_fields](Nikodym/SelectorErratum.lean#L71) · [interpolate_with_frobenius](Nikodym/FrobeniusSelector.lean#L50) · [bounded_jet_interpolation](Nikodym/GridReduction.lean#L111) · [Erratum](ERRATA.md#local-interpolation-in-the-proof-of-lemma-26) |
| [Lemma 2.7 and the regular-point equality](https://arxiv.org/pdf/2612.02415v1#page=7) | A local binomial lower bound holds at every point, with equality at a regular point. | [local_hilbert_lower](Nikodym/TangentLower.lean#L74) · [regular_point_hilbert_samuel](Nikodym/RegularPoint.lean#L58) |
| [§2.4, tangent cone](https://arxiv.org/pdf/2612.02415v1#page=7) | The dilation family gives the exact tangent-cone dimension used in Lemma 2.7. | [dilation_trdeg](Nikodym/DilationProduct.lean#L140) · [tangent_cone_dimension](Nikodym/TangentExact.lean#L62) |
| [Lemma 2.8 (Sombra)](https://arxiv.org/pdf/2612.02415v1#page=8) | All-degree upper bound on the Hilbert function in terms of dimension and degree. | [sombra_hilbert_bound_dimension](Nikodym/Sombra.lean#L58) |
| [Lemma 2.9](https://arxiv.org/pdf/2612.02415v1#page=8) | Normalized Hilbert-function growth follows from a count of standard monomials. | [hilbertFunctionNat_eq_standard](Nikodym/StandardMonomials.lean#L58) · [weighted_monomial_growth](Nikodym/MonomialCounting.lean#L49) · [normalized_hilbert_antitone](Nikodym/HilbertGrowth.lean#L50) |
| [§2.4, proof of Lemma 2.2](https://arxiv.org/pdf/2612.02415v1#page=9) | The sparse case uses rational line equations. The dense case uses the Hilbert inequality and a choice of multiplicity. | [sparse_line_polynomial](Nikodym/SparsePolynomial.lean#L177) · [dense_multiplicity](Nikodym/HilbertParameters.lean#L162) · [dense_cut_from_hilbert](Nikodym/DenseCut.lean#L67) |

### Constructions and lower bounds

| Paper statement | Mathematical result | Lean declaration |
| --- | --- | --- |
| [§3.1, Paley construction](https://arxiv.org/pdf/2612.02415v1#page=10) | The parabola construction gives a matching from a square-difference-free set, including the square-field lower bound. | [paley_IM_lower](Nikodym/Paley.lean#L64) · [paley_square_field_lower](Nikodym/Paley.lean#L114) |
| [§3.1, integer construction](https://arxiv.org/pdf/2612.02415v1#page=11) | The construction lifts a square-difference-free integer set to a matching of order at least $q^{5/4}$. | [intPaley_sqrt_lower](Nikodym/IntegerPaley.lean#L126) · [integer_square_difference_free_sets](Nikodym/IntegerComparison.lean#L11) · [integer_matching_five_quarters](Nikodym/IntegerComparison.lean#L19) |
| [§3.1, limitation of the integer construction](https://arxiv.org/pdf/2612.02415v1#page=11) | The upper bound on this construction transfers the density estimate cited in the paper. | [intPaley_ncard_upper](Nikodym/IntegerLimitation.lean#L12) · [intPaley_power_saving](Nikodym/IntegerLimitation.lean#L52) |
| [§3.2, multiquadratic order](https://arxiv.org/pdf/2612.02415v1#page=12) | The radical basis, its conjugate bounds, and its image in the reals. | [radicalBasis_abs](Nikodym/RadicalMonomials.lean#L22) · [radicalBasis_bound](Nikodym/RadicalMonomials.lean#L56) · [radical_image](Nikodym/RadicalImage.lean#L14) |
| [Fact 1](https://arxiv.org/pdf/2612.02415v1#page=12) | The sums and products of the conjugates give integral traces and norms. | [sum_realEval](Nikodym/RadicalTower.lean#L64) · [prod_realEval](Nikodym/RadicalTower.lean#L81) |
| [Fact 2](https://arxiv.org/pdf/2612.02415v1#page=12) | The trace of the square of a nonzero element is positive. | [positive_radical_square](Nikodym/RadicalFacts.lean#L21) |
| [Fact 3](https://arxiv.org/pdf/2612.02415v1#page=12) | Reduction modulo a split prime divides the norm of a kernel element and is injective on the prescribed box. | [radicalReduction_dvd_norm](Nikodym/RadicalBasis.lean#L53) · [multiquadratic_box_injective](Nikodym/PlaneCorollaries.lean#L6) |
| [Lemma 3.1](https://arxiv.org/pdf/2612.02415v1#page=13) | Planar product-matching bound for a fixed multiquadratic order. Trace levels supply the points, and reduction preserves the incidences. | [plane_multiquadratic_matching](Nikodym/LowerConstruction.lean#L51) · [plane_square_shell](Nikodym/Shells.lean#L101) · [plane_box_matching](Nikodym/PlaneMatching.lean#L52) |
| [Proposition 3.2 and its planar consequence](https://arxiv.org/pdf/2612.02415v1#page=15) | A finite family of radicand tuples covers all sufficiently large primes, giving the planar asymptotic lower bound. | [exists_residue_family](Nikodym/ResidueFamily.lean#L74) · [all_primes_plane](Nikodym/PlaneCorollaries.lean#L23) |
| [Lemma 3.3](https://arxiv.org/pdf/2612.02415v1#page=15) | Mixed-radix separation makes the digit map injective. | [mixed_digit_injective](Nikodym/MixedDigits.lean#L74) |
| [Lemma 3.4](https://arxiv.org/pdf/2612.02415v1#page=16) | A fixed order over split primes gives the higher-dimensional product-matching bound. | [multiquadratic_fixed_tuple](Nikodym/LowerConstruction.lean#L64) |
| [§3.3, digit scales and lines](https://arxiv.org/pdf/2612.02415v1#page=16) | Bounds on the radices and boxes yield a product matching with the prescribed lines. | [dyadicRadix_product_lower](Nikodym/Dyadic.lean#L84) · [digitImage_in_box](Nikodym/DigitBoxes.lean#L52) · [dyadic_box_matching](Nikodym/DigitBoxMatching.lean#L11) |
| [§3.3, lifting incidences](https://arxiv.org/pdf/2612.02415v1#page=17) | The conjugate bounds lift the incidence equation to the order. The trace estimate forces the leading digits to agree. | [incidence_error_bound](Nikodym/DigitSeparation.lean#L12) · [trace_separation](Nikodym/TraceSeparation.lean#L72) · [digits_eq_of_incidence](Nikodym/DigitSeparation.lean#L48) |
| [§3.3, size and uniformity](https://arxiv.org/pdf/2612.02415v1#page=18) | Counting the product of trace shells gives the fixed-order size. The finite family absorbs the constants into the exponent loss. | [mixed_shell_count](Nikodym/FixedOrderCount.lean#L36) · [prime_asymptotic_lower](Nikodym/AsymptoticLower.lean#L46) |
| [§3.4, explicit cutting polynomials](https://arxiv.org/pdf/2612.02415v1#page=19) | The polynomials vanish on the constructed lines, have the stated asymptotic degrees and cut each preceding plane properly. | [digit_transversals_on_line](Nikodym/TransversalDegrees.lean#L17) · [fixed_order_transversal_degree_bounds](Nikodym/TransversalDegrees.lean#L89) · [digitGraphPlane_cut_proper](Nikodym/TransversalCuts.lean#L109) · [digitGraphPlane_univ](Nikodym/TransversalCuts.lean#L58) |

Theorem 1.1 gives an upper bound $C_d q^{d-2^{1-d}}$ on the number of points omitted by any weak Nikodym set over any finite field, for each fixed $d\ge2$. In the other direction, for every $\varepsilon>0$ and all sufficiently large prime $q$, some true Nikodym set omits at least $q^{d-2^{1-d}-\varepsilon}$ points. The proof bounds induced point–line matchings by cutting algebraic varieties, then constructs product matchings by reducing a multiquadratic order modulo a prime. [Paper, Theorems 1.1–1.3](https://arxiv.org/pdf/2612.02415v1#page=2)

The main Lean statement is `Nikodym.finite_field_nikodym`. Its upper bound uses Hilbert functions, local jets and induction through the irreducible components of successive polynomial cuts. Its construction uses integral multiquadratic orders, trace level sets and mixed-radix digits. The package also proves the sharp prime-field deficit exponent and weak-set density limit. [Theorem 1.1](Nikodym/MainTheorem.lean) · [Upper-bound induction](Nikodym/VarietyInduction.lean) · [Matching construction](Nikodym/LowerConstruction.lean) · [Asymptotic corollaries](Nikodym/SharpExponent.lean) · [Claim ledger](coverage.json)

The authors cite a separate registered Lean proof of their main theorem. This package is an independent implementation from the versioned paper. It pins Lean 4.28.0 and Mathlib in the Lake manifest. [Registered proof](https://palomar-registry.org/entry?id=PALOMAR-2026-09-06-000002&version=1) · [Source and verification record](AUDIT.md) · [Source notes](ERRATA.md) · [Lake manifest](lake-manifest.json)

From the repository root, run the verifier to build the package, replay its modules and audit the transitive axioms. Add `--inspect` to see the elaborated declarations.

```sh
python scripts/verify.py arxiv-2612-02415 --fetch-cache
```
