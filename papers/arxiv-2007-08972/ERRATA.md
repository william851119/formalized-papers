# Source notes on On convex holes in d-dimensional point sets

## The dimension-five substitution

Both editions list $h(5)\le 988$. They attribute the four low-dimensional numbers to Proposition 4 and the displayed quality parameters from Niederreiter and Xing’s Table III. The dimension-five entry uses a binary $(1,4)$-sequence, giving a $(1,m,5)$-net. Substituting $d=5$ and $t=1$ into Proposition 4 gives $2^5(2^{1+5-1}-2^1+1)=992$. The same substitution gives the printed 32, 240 and 8000 in dimensions three, four and six. [Preprint, pp. 2–3](https://arxiv.org/pdf/2007.08972v2#page=2) · [Journal, pp. 102–103](https://holzman.technion.ac.il/files/2022/02/on-convex-holes-in-d-dimensional-point-sets.pdf#page=2)

To retain $h(5)\le 988$, add a counting step to the proof of Proposition 12. Each full bin has 32 points, eight in its first quarter. The two points with the prescribed tail prefixes cannot both belong to that quarter. This excludes the extremal arrangement with 31 selected points in each of two bins and gives a 61-good set. Theorem 11 now bounds hole size by $2^4\cdot61=976$, which suffices for the printed claim. [First-quarter count](ConvexHoles/QuarterCounts.lean#L90) · [Two-bin argument](ConvexHoles/QuarterSandwich.lean#L19) · [Geometric bound](ConvexHoles/DimensionFiveImproved.lean#L12)

## The summation in Lemma 7(b)

In the formula for the auxiliary projected point, arXiv v2 indexes the second sum over $U'$ again. The journal changes that index to $V'$. Both terms in both editions have coefficient $\varepsilon/(|U'|+|V'|)$. The Lean proof selects one point of $V'$ with positive weight and carries out the projected lift directly. [Preprint, p. 8](https://arxiv.org/pdf/2007.08972v2#page=8) · [Journal, p. 107](https://holzman.technion.ac.il/files/2022/02/on-convex-holes-in-d-dimensional-point-sets.pdf#page=7) · [Projected lift](ConvexHoles/ProjectedLift.lean#L99)

## The unqualified chart-point claim in Section 3

In the first bullet of Section 3, both versions say that any sufficiently large set of points of the constructed form $P(a)$ contains a hole of size $2^d$. Fixing all but one coordinate gives $2^m$ collinear points of that form. At most two of them can be vertices of the same convex polytope, which refutes the unrestricted wording already in dimension two. [Preprint, p. 8](https://arxiv.org/pdf/2007.08972v2#page=8) · [Journal, p. 108](https://holzman.technion.ac.il/files/2022/02/on-convex-holes-in-d-dimensional-point-sets.pdf#page=8) · [Axis slices](ConvexHoles/OmittedRemark.lean#L54) · [Refutation](ConvexHoles/OmittedRemark.lean#L76)

Add “in general position” to the hypothesis on the set of constructed points. For every fixed $d\ge2$, the corrected statement holds for all sufficiently large subsets satisfying that hypothesis. The proof applies to the points before perturbation and produces exactly $2^d$ vertices whose closed convex hull contains no other point of the subset. [Corrected theorem](ConvexHoles/ChartHole/StageInduction.lean#L86) · [Independent proof](CHART-HOLE.md)
