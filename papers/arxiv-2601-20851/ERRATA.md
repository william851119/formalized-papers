# Source notes on algebraically spread line sets

These notes refer to Chao and Yu’s arXiv:2601.20851v2 of January 29, 2026. [Versioned source](https://arxiv.org/abs/2601.20851v2)

## The exponent in the abstract

Replace the exponent $d/(d-1)$ by $d-1/d$. The latter is the exponent in both Conjecture 1.1 and the conditional Theorem 1.2, and in the authors’ description of the paper. [Abstract](https://arxiv.org/html/2601.20851v2#abstract) · [Introduction](https://arxiv.org/html/2601.20851v2#S1) · [Author’s research page](https://www.twchao.org/research/)

In dimension three let $N$ consist of the points with nonzero first coordinate. At a missing point, the line in the first coordinate direction meets the missing plane only at that point. At a point of $N$, a line parallel to the missing plane stays inside $N$. Thus $N$ is a Nikodym set. The first set of witness lines cuts the missing plane in the entire two-dimensional grid, which is algebraically spread by Example 3.2. The deficit is exactly $q^2$, which exceeds $Cq^{3/2}$ for $q>C^2$. The conditional theorem in the body gives an upper bound with exponent $8/3$ in this dimension. [Theorem 1.2](https://arxiv.org/html/2601.20851v2#S1) · [Example 3.2](https://arxiv.org/html/2601.20851v2#S3)

## The generic locus and its matrix

Before Proposition 3.3, replace “chosen from a countable union” by “chosen outside a countable union.” The proof uses a countable intersection of open sets. In the matrix description, index columns by monomials $\beta$ of degree below $D_n$, and rows by pairs of a point and a differentiation index $\alpha$ of degree below $n$. This gives the displayed entry $H^\alpha x^\beta$ at that point. In the paragraph before Corollary 3.5, hyperplane intersections depend rationally on the coefficients of the hyperplane. Their denominators are nonzero on the transverse locus, where clearing them gives polynomial tests. [Proposition 3.3 and Corollary 3.5](https://arxiv.org/html/2601.20851v2#S3)

## The distinct points in Proposition 2.6

Write “pairwise distinct points $p_1,\ldots,p_r$.” Counting the same point twice would give a false bound even for a simple root. The applications take a set of marked points on each line. [Proposition 2.6](https://arxiv.org/pdf/2601.20851v2#page=3) · [Formal statement](Spread/Multiplicity.lean#L66)

## The point conditions in Claim 4.6

The inclusion on page 6 between the per-line vanishing space and the listed coefficient conditions can be replaced by equality. In coordinates centered at the point and adapted to the line, the coefficients give precisely those vanishing conditions. Equality justifies bounding codimension by the number of conditions. [Claim 4.6](https://arxiv.org/pdf/2601.20851v2#page=6)

## The power inequality on pages 7–8

Replace “concavity” by “convexity” in the application of Jensen’s inequality to the nonnegative multiplicities. The exponent $d/(d-1)$ exceeds one for $d\ge2$, and the displayed inequality has the convex direction. In the subsequent scalar inequality add $A<1$ to $A\ge B\ge0$. For example, the printed assertion fails at $A=2,B=0$. With $A<1$ the difference between the left and right sides is $A(A-B)/(1-A)\ge0$. The incidence count supplies the required strict upper bound in the nonzero case. [Final calculation](https://arxiv.org/pdf/2601.20851v2#page=7)
