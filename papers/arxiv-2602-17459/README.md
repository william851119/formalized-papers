# Uniform Set Systems with Uniform Witnesses

Ting-Wei Chao, Zixuan Xu, and Dmitrii Zakharov. Version 2, 23 March 2026. [arXiv](https://arxiv.org/abs/2602.17459v2) · [Paper PDF](https://arxiv.org/pdf/2602.17459v2)

<!-- coverage:start -->

**Coverage** — Done · Theorem 1.5 requires $n \ge d+3$. In Claim 2.12, count only fiber members outside the comparison star. [Errata](ERRATA.md)

<!-- coverage:end -->

**Our formalization** proves the extremal bound and the equality case of Theorem 1.4, the corrected two-center construction in Theorem 1.5, and the prescribed piercing number in Theorem 1.6. [Lean package](UniformWitnesses.lean) · [Proof audit](AUDIT.md) · [Statement ledger](coverage.json)

**External formalizations**<br>
The source search found no separate Lean formalization of this paper. [Sources](AUDIT.md#sources)

## Statements and definitions

| Paper statement | What it proves | Lean declarations |
| --- | --- | --- |
| [Definition 1.1](https://arxiv.org/pdf/2602.17459v2#page=1) | Every member has an $s$-subset that is missing from its intersections with the family. A full star consists of all members of the fixed size containing its center. | [UniformWitness](UniformWitnesses/Basic.lean#L13) · [Missing](UniformWitnesses/Basic.lean#L12) · [star](UniformWitnesses/Basic.lean#L14) |
| [Theorem 1.2, cited inequality](https://arxiv.org/pdf/2602.17459v2#page=1) | An intersecting family has at most $\binom{n-1}{d}$ members. These are exactly the zero-witness families. | [theorem1_2_bound](UniformWitnesses/Introduction.lean#L18) · [witness_zero_iff](UniformWitnesses/Introduction.lean#L9) |
| [Conjecture 1.3](https://arxiv.org/pdf/2602.17459v2#page=2) | Every $s$-witness family has size at most $\binom{n-1}{d}$. | [conjecture1_3](UniformWitnesses/Introduction.lean#L25) |
| [§1, full stars](https://arxiv.org/pdf/2602.17459v2#page=2) | Each full star has size $\binom{n-1}{d}$ and has witnesses of every prescribed size $0≤s≤d$. | [star_attains](UniformWitnesses/Introduction.lean#L27) |
| [Theorem 1.4](https://arxiv.org/pdf/2602.17459v2#page=2) | For all sufficiently large $n$, every $s$-witness family has size at most $\binom{n-1}{d}$. Equality forces a full star. | [theorem1_4](UniformWitnesses/Extremal.lean#L88) |

The paper recalls the strict-range equality statement in Erdős–Ko–Rado for $n>2(d+1)$. Its numerical bound settles $s=0$. The earlier paper treats the witness sizes $s=1$ and $s=d$ in the large-ground-set regime. [Erdős–Ko–Rado](https://doi.org/10.1093/qmath/12.1.313) · [Earlier paper](https://arxiv.org/abs/2501.13850) · [Earlier Lean package](../arxiv-2501-13850/README.md)

## Structural analysis

| Paper statement | What it proves | Lean declarations |
| --- | --- | --- |
| [Lemma 2.1](https://arxiv.org/pdf/2602.17459v2#page=3) | A $k$-uniform family with at least $k!(r-1)^k$ members contains $r$ sets with all pairwise intersections equal. | [lemma2_1](UniformWitnesses/Sunflower.lean#L116) · [sunflower_bound](UniformWitnesses/Sunflower.lean#L96) |
| [Lemma 2.2](https://arxiv.org/pdf/2602.17459v2#page=3) | Each witness has a bounded intersecting family of cores. Every assigned member contains a core, and every family member containing the witness meets every core. | [lemma2_2](UniformWitnesses/Modeling.lean#L112) · [system_exists](UniformWitnesses/Modeling.lean#L140) |
| [§2.1, model families and fibers](https://arxiv.org/pdf/2602.17459v2#page=4) | The expanded fiber for $B$ consists of all family members containing $B$ together with a model core. Singleton cores determine centers and the corresponding deletion images. | [Model](UniformWitnesses/Basic.lean#L19) · [fiber](UniformWitnesses/Basic.lean#L28) · [System](UniformWitnesses/Basic.lean#L31) · [System.B1](UniformWitnesses/Basic.lean#L44) · [System.images](UniformWitnesses/Basic.lean#L49) · [System.family_union](UniformWitnesses/Basic.lean#L81) |
| [Claim 2.3](https://arxiv.org/pdf/2602.17459v2#page=4) | A fiber whose smallest model core has size $a$ contains $O_d(n^{d+1-s-a})$ members. | [System.claim2_3](UniformWitnesses/FiberCount.lean#L16) |
| [Lemma 2.4(i)–(iii)](https://arxiv.org/pdf/2602.17459v2#page=4) | A deleted face has a unique possible parent. Deletions from different centers have disjoint images, and forbidden faces never appear as deletions. | [System.lemma2_4_i](UniformWitnesses/Injection.lean#L22) · [System.lemma2_4_ii](UniformWitnesses/Injection.lean#L33) · [System.erase_image_disjoint_forbidden](UniformWitnesses/Injection.lean#L42) |
| [Corollary 2.5 and (1)](https://arxiv.org/pdf/2602.17459v2#page=5) | The singleton-fiber union and the unusable $d$-sets satisfy $\lvert F_1\rvert +\lvert U\rvert ≤\binom nd$. | [System.F1_card_le_E](UniformWitnesses/Injection.lean#L70) · [System.corollary2_5](UniformWitnesses/Injection.lean#L79) |

## Approximation by a star

| Paper statement | What it proves | Lean declarations |
| --- | --- | --- |
| [Claim 2.6](https://arxiv.org/pdf/2602.17459v2#page=5) | The union of nonsingleton-model fibers has $O_d(n^{d-1})$ members. | [System.large_core](UniformWitnesses/FiberCount.lean#L49) · [System.witness_count](UniformWitnesses/FiberCount.lean#L56) · [System.claim2_6](UniformWitnesses/FiberCount.lean#L61) |
| [Proposition 2.7](https://arxiv.org/pdf/2602.17459v2#page=5) | If $\lvert F\rvert ≥\binom{n-1}{d}-Kn^{d-1}$, its symmetric difference with some full star has at most $O_d((K+1)n^{d-1})$ members. | [proposition2_7](UniformWitnesses/Approximation.lean#L76) |
| [Claim 2.8](https://arxiv.org/pdf/2602.17459v2#page=5) | There are $\Omega_d(n^s)$ singleton-model witnesses in the small-deficit regime. | [System.claim2_8](UniformWitnesses/ApproxEstimates.lean#L25) · [System.singleton_fiber_count](UniformWitnesses/ApproxFibers.lean#L11) |
| [Claim 2.9](https://arxiv.org/pdf/2602.17459v2#page=6) | Forbidden $d$-sets bound the number of ordered witness pairs with distinct centers. A most frequent center controls how many pairs qualify. | [System.forbidden_incidence](UniformWitnesses/ApproxPairs.lean#L60) · [System.pair_lower](UniformWitnesses/ApproxModal.lean#L39) · [System.claim2_9](UniformWitnesses/ApproxModal.lean#L85) |
| [Claim 2.10](https://arxiv.org/pdf/2602.17459v2#page=6) | All but $O_d((K+1)n^{s-1})$ singleton-model witnesses use the most frequent center. | [System.forbidden_upper](UniformWitnesses/ApproxEstimates.lean#L52) · [System.claim2_10](UniformWitnesses/ApproxEstimates.lean#L68) |

## Equality and the final counts

| Paper statement | What it proves | Lean declarations |
| --- | --- | --- |
| [Claim 2.11](https://arxiv.org/pdf/2602.17459v2#page=7) | The sum of the fibers whose witness contains the comparison center is $O_d(L/n)$, where $L$ is the number of missing star members. | [missing_through_witness](UniformWitnesses/MissingStar.lean#L48) · [missing_incidence](UniformWitnesses/MissingStar.lean#L86) · [System.claim2_11](UniformWitnesses/ThinFibers.lean#L42) |
| [Claim 2.12, corrected](https://arxiv.org/pdf/2602.17459v2#page=7) | For nonsingleton models with witnesses avoiding the center, the sum of the numbers of off-star members is $O_d(L/n)$. | [System.claim2_12_outside](UniformWitnesses/ThinFibers.lean#L60) |
| [Corollary 2.13](https://arxiv.org/pdf/2602.17459v2#page=8) | Deleting the appropriate centers bounds the indicated singleton-fiber terms and the restricted forbidden faces by $\binom{n-1}d$. | [System.corollary2_13](UniformWitnesses/RestrictedCount.lean#L33) · [System.restricted_capacity](UniformWitnesses/Restricted.lean#L38) |
| [Lemma 2.14](https://arxiv.org/pdf/2602.17459v2#page=8) | The restricted forbidden faces number $\Omega_d(n^{d-s}\lvert B_1^{\prime}\rvert )$. | [System.modal_dominance](UniformWitnesses/Approximation.lean#L16) · [System.lemma2_14](UniformWitnesses/RestrictedCount.lean#L84) |
| [§2.3, (2) and (3)](https://arxiv.org/pdf/2602.17459v2#page=8) | Equation (2) bounds the family size using the star deficit and the forbidden faces. Equation (3) bounds the retained star members in the other singleton fibers. | [System.equation2](UniformWitnesses/LastCounts.lean#L43) · [System.equation3](UniformWitnesses/LastCounts.lean#L9) |
| [§2.3, end of the proof](https://arxiv.org/pdf/2602.17459v2#page=9) | For a family at least as large as a star, the deficit $L$ and the number of off-star members both vanish for large $n$. | [System.outside_cover](UniformWitnesses/Extremal.lean#L14) · [System.maximal_is_star](UniformWitnesses/Extremal.lean#L34) |

## Nonstar constructions

| Paper statement | What it proves | Lean declarations |
| --- | --- | --- |
| [§3.1, the two-center family](https://arxiv.org/pdf/2602.17459v2#page=9) | A tail with at least $s$ vertices in the distinguished interval selects the first center. All other single-center tails select the second; every eligible two-center member is included. | [Construction.twoFamily](UniformWitnesses/TwoCenters.lean#L13) · [Construction.two_witness](UniformWitnesses/TwoCenters.lean#L33) · [Construction.two_piercing](UniformWitnesses/TwoPiercing.lean#L69) · [section3_1](UniformWitnesses/NonStar.lean#L10) · [section3_1_range](UniformWitnesses/TwoRange.lean#L12) · [section3_1_small_ground](UniformWitnesses/TwoRange.lean#L60) |
| [Theorem 1.5, corrected](https://arxiv.org/pdf/2602.17459v2#page=2) | There is an $s$-witness family of size $\binom{n-1}d$ with piercing number two. | [theorem1_5](UniformWitnesses/NonStar.lean#L38) · [equality_below_threshold](UniformWitnesses/Boundary.lean#L38) |
| [§3.2, the block construction](https://arxiv.org/pdf/2602.17459v2#page=10) | Give each of the first $k-1$ centers a disjoint $s$-block. A tail containing a whole block selects that center, and all remaining tails select the last center. | [Construction.Blocks](UniformWitnesses/Blocks.lean#L9) · [Construction.Blocks.owner](UniformWitnesses/Blocks.lean#L21) · [Construction.family](UniformWitnesses/Construction.lean#L18) · [Construction.exists_blocks](UniformWitnesses/BlockLayout.lean#L13) |
| [Theorem 1.6](https://arxiv.org/pdf/2602.17459v2#page=2) | There is an $s$-witness family of size $\binom{n-1}{d}$ and piercing number exactly $k$. | [theorem1_6](UniformWitnesses/ManyCenters.lean#L10) · [Construction.Blocks.witnesses](UniformWitnesses/Blocks.lean#L134) · [Construction.Blocks.piercing](UniformWitnesses/BlockPiercing.lean#L38) |
| [§1, comparison of constructions](https://arxiv.org/pdf/2602.17459v2#page=2) | The two-center construction can produce nonisomorphic families at fixed parameters. In the block construction, relabeling the ground set carries any choice of disjoint blocks to any other. | [Construction.section3_1_nonisomorphic](UniformWitnesses/ConstructionIso.lean#L30) · [Construction.Blocks.choices_isomorphic](UniformWitnesses/BlockIso.lean#L92) |
| [§3.2, layer count and two-center specialization](https://arxiv.org/pdf/2602.17459v2#page=10) | The layer with exactly $t$ centers has size $\binom{k-1}{t-1}\binom{n-k}{d+1-t}$. For $k=2$, the two-center construction can be recovered using the single block as the distinguished segment. | [Construction.section3_2_layer](UniformWitnesses/BlockLayers.lean#L11) · [Construction.section3_2_two](UniformWitnesses/BlockLayers.lean#L85) · [Construction.section3_2_count](UniformWitnesses/BlockLayers.lean#L69) · [Construction.family_card](UniformWitnesses/Construction.lean#L54) |

The original Lean code uses CC BY-NC-SA 4.0. The paper uses CC BY 4.0. [Code license](../LICENSE) · [Paper and license notice](https://arxiv.org/html/2602.17459v2)
