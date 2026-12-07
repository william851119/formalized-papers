# Empty red-red-blue triangles

Ting-Wei Chao, Zichao Dong and Zhuo Wu (2024). [arXiv record](https://arxiv.org/abs/2409.17078) · [Version used for the proofs](https://arxiv.org/pdf/2409.17078v3) · [Source corrections](ERRATA.md)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

For $n$ red points and $m\ge n$ blue points in general position in the plane, Theorem 1 guarantees at least $n\sqrt n/72$ empty red-red-blue triangles when $n\ge5$. The constant is independent of $m$. Lean counts each triangle as an unordered set of three vertices. Its closed convex hull must contain exactly those vertices among all input points. [Theorem 1](RedBlue/Main.lean#L44) · [Explicit bound](RedBlue/Main.lean#L14) · [Triangle definition](RedBlue/Basic.lean#L15)

## Theorem 1 and its proof

Write $T(C)$ for the number of empty red-red-blue triangles with all three vertices in $C$, and $r_C,b_C$ for the numbers of red and blue points in $C$. In the sector argument, $p$ is the minimum, over red points, of the number of sectors containing a blue point. [Discrepancy](RedBlue/Basic.lean#L31) · [Blue sectors at a red point](RedBlue/SectorsAtRed.lean#L15) · [Minimum](RedBlue/Lemmas.lean#L28)

| Paper | Statement or proof step | Lean |
| --- | --- | --- |
| [Lemma 2, p. 4](https://arxiv.org/pdf/2409.17078v3#page=4) | Every convex region $C$ satisfies $T(C)\ge b_C(r_C-b_C)$. Fixing a blue point and ordering the rays around it gives the bound at that vertex. Each triangle has one blue vertex. | [lemma_two](RedBlue/Lemmas.lean#L11) · [blue_pivot_bound](RedBlue/Sectors.lean#L11) · [count_at_blue_vertices](RedBlue/Counting.lean#L21) |
| [Lemma 3, pp. 4–5](https://arxiv.org/pdf/2409.17078v3#page=5) | $2T(\mathbb R^2)\ge np$. Each occupied sector supplies an empty triangle at its red apex. A triangle can contribute at each of its two red vertices. | [lemma_three](RedBlue/Lemmas.lean#L43) · [occupied_le_incident](RedBlue/SectorsAtRed.lean#L38) · [count_at_red_vertices](RedBlue/Counting.lean#L9) |
| [Bisecting line, p. 5](https://arxiv.org/pdf/2409.17078v3#page=5) | At an apex attaining $p$, both closed half-planes contain $\lceil(n+1)/2\rceil$ red points. The line avoids the blue points. One side contains at least $\lceil m/2\rceil$ blue points. | [minBlueSectors_attained](RedBlue/Lemmas.lean#L35) · [bisect_at_red](RedBlue/Bisect.lean#L13) · [balanced_window](RedBlue/HalfplaneScan.lean#L11) |
| [Rotating ray, pp. 5–6](https://arxiv.org/pdf/2409.17078v3#page=5) | Start at the next red ray and end at the first blue ray where the number of blue points reaches one third of the red count, including the apex. Repeat until the scan runs out of rays. | [first_good](RedBlue/Sweep.lean#L54) · [scan_exists](RedBlue/Sweep.lean#L125) |
| [Equation (1), p. 6](https://arxiv.org/pdf/2409.17078v3#page=6) | Each of the $k$ completed sectors contains a distinct change of color in circular order, so $k\le p$. This holds in either scan direction. | [forward_blocks_le](RedBlue/SectorsSweep.lean#L71) · [reverse_blocks_le](RedBlue/SectorsSweep.lean#L83) |
| [Equation (2), p. 6](https://arxiv.org/pdf/2409.17078v3#page=6) | In each completed sector $G$, $b_G=\lceil r_G/3\rceil$. Lemma 2 gives $T(G)\ge 2r_G^2/9$. | [good_sector_count](RedBlue/Aggregation.lean#L13) · [good_sector_product](RedBlue/SectorBounds.lean#L13) |
| [Equation (3), pp. 6–7](https://arxiv.org/pdf/2409.17078v3#page=7) | The unsuccessful tails of the forward and reverse scans are disjoint away from the apex. One scan therefore covers at least half of the other red points in the half-plane. Counting the apex in each sector gives $\sum_i r_{G_i}\ge n/4$. | [balanced_sweep](RedBlue/Sweep.lean#L206) · [cover_square](RedBlue/Aggregation.lean#L40) |
| [Theorem 1, pp. 3 and 7](https://arxiv.org/pdf/2409.17078v3#page=3) | For $p>\sqrt n$, apply Lemma 3. For $p\le\sqrt n$, sum over disjoint triangle families and apply Cauchy–Schwarz to the sector red counts. Together the cases give $T(\mathbb R^2)\ge n^{3/2}/72$ for $n\ge5$. | [block_triangles_disjoint](RedBlue/WindowTriangles.lean#L10) · [sector_sum_bound](RedBlue/SectorBounds.lean#L23) · [theorem_one_explicit](RedBlue/Main.lean#L14) · [theorem_one](RedBlue/Main.lean#L44) |

## Observations, questions and conjecture

| Paper | Statement and scope | Lean |
| --- | --- | --- |
| [First introductory observation, p. 2](https://arxiv.org/pdf/2409.17078v3#page=2) | For every $n$, there are $n$ points of each color in general position such that every red triangle contains a blue point in its interior. A small contraction of a regular polygon supplies the interior witnesses. A perturbation puts the points in general position. | [inward_triple](RedBlue/MonochromeGeometry.lean#L124) · [no_empty_red_triangle](RedBlue/Monochrome.lean#L51) |
| [Second introductory observation, p. 2](https://arxiv.org/pdf/2409.17078v3#page=2) | Each red-blue pair belongs to an empty mixed triangle when there are at least three input points. Counting the two red-blue pairs in each mixed triangle gives at least $n^2/2$ mixed triangles for $n$ points of each color, $n\ge2$. The minimum is of order $n^2$. | [mixed_triangle_through_pair](RedBlue/IntroMixed.lean#L57) · [mixed_triangle_lower](RedBlue/IntroMixed.lean#L71) · [sparse_balanced_coloring](RedBlue/MinimumUpper.lean#L18) · [Pointwise wording](ERRATA.md#the-number-of-mixed-triangles) |
| [Questions 1 and 2, pp. 2–3](https://arxiv.org/pdf/2409.17078v3#page=2) | Question 1 asks for the minimum number of empty monochromatic triangles. Question 2 asks for the minimum number of empty red-red-blue triangles. Both minimize over balanced colorings in general position. The paper proves bounds on these minima. | [leastMonochromatic](RedBlue/Questions.lean#L18) · [leastRedRedBlue](RedBlue/Questions.lean#L20) · [Question 2 lower bound](RedBlue/Minimum.lean#L16) |
| [Quadratic upper bounds for both questions, pp. 2–3](https://arxiv.org/pdf/2409.17078v3#page=2) | The paper uses the existence of sets with quadratically many empty triangles. The independent Lean proof constructs an $N$-point Horton set with at most $2N^2$ empty triangles. Taking $N=2n$ bounds both minima by $8n^2$. | [Horton construction](RedBlue/HortonExistence.lean#L36) · [allTriangles_bound](RedBlue/HortonTriangleUpper.lean#L137) · [minimum_quadratic_upper](RedBlue/MinimumUpper.lean#L52) |
| [Horton-set remark, §3, p. 7](https://arxiv.org/pdf/2409.17078v3#page=7) | Every balanced coloring of a $2n$-point Horton set gives at least $n^2/32$ empty red-red-blue triangles for $n\ge8$. A consecutive pair in one child and a vertex of the other child span an empty triangle. | [consecutive_horton_clean](RedBlue/HortonGeometry.lean#L37) · [count_from_red_half](RedBlue/HortonCount.lean#L12) · [horton_quadratic](RedBlue/Horton.lean#L71) |
| [Conjecture 1, p. 7](https://arxiv.org/pdf/2409.17078v3#page=7) | The authors conjecture a quadratic red-red-blue lower bound for arbitrary configurations with $m\ge n$. The Lean declaration records the conjecture as an open statement. | [quadraticConjecture](RedBlue/Questions.lean#L24) |

## References used in the proof map

- Bárány and Valtr [4] supply the quadratic upper bound used for Questions 1 and 2. The Lean argument counts empty triangles recursively in Horton's construction [11]. [Bárány and Valtr](https://www.renyi.hu/~barany/cikkek/97.pdf) · [Horton](https://doi.org/10.4153/CMB-1983-077-8) · [Visible-edge count](RedBlue/HortonVisibility.lean#L142)
- The acknowledgments cite an independent proof by Díaz-Bañez, Fabila-Monroy and Urrutia [7]. Their planar Lemma 2.1 allows at least $n-1$ blue points. The formalization here follows the discrepancy and sector argument of Chao, Dong and Wu. [Earlier paper, Lemma 2.1](https://arxiv.org/pdf/2002.10646#page=2) · [Acknowledgments](https://arxiv.org/pdf/2409.17078v3#page=8)

From this package directory, run `lake build` with the pinned Lean 4.31.0 toolchain. [Toolchain](lean-toolchain) · [Dependencies](lake-manifest.json)

From the repository root, run `python scripts/verify.py arxiv-2409-17078 --fetch-cache` to audit the axioms and replay the proofs. [Verification record](AUDIT.md) · [Claim ledger](coverage.json)
