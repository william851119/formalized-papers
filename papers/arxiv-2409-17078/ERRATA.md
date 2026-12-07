# Source notes on Empty red-red-blue triangles

## The number of mixed triangles

The second observation on page 2 describes the combined number of empty red-red-blue and red-blue-blue triangles as quadratic. Every balanced configuration has at least $n^2/2$ such triangles for $n\ge2$, and the **minimum** over balanced configurations is $\Theta(n^2)$. The lower bound counts red-blue pairs. A balanced coloring of a Horton set gives the matching order of growth for the minimum. [Paper, p. 2](https://arxiv.org/pdf/2409.17078v3#page=2) · [Pair count](RedBlue/IntroMixed.lean#L71) · [Upper-bound construction](RedBlue/MinimumUpper.lean#L18)

For an individual configuration the combined count can be cubic. Put $2n$ points in convex position and color $n$ red and $n$ blue. Every triple spans an empty triangle. Each mixed type occurs $n\binom{n}{2}$ times, giving $n^2(n-1)$ in total. This rules out a uniform quadratic upper bound on all configurations. Theorem 1 gives a lower bound for one mixed type. [Exact count](RedBlue/IntroMixedConvex.lean#L74) · [Refutation of the uniform upper bound](RedBlue/IntroMixedConvex.lean#L109) · [Theorem 1](RedBlue/Main.lean#L44)

## The concentric polygons

In the first observation on page 2, index the vertices by $j=0,\ldots,n-1$ and use $z_j=\exp(2\pi i j/n)$ for the red points and $(1-\varepsilon)z_j$ for the blue points. For even $n$, a pair of antipodal red vertices and their blue copies lie on one diameter. After choosing $\varepsilon>0$ small enough, perturb the labeled points into general position. Each red triangle already has a blue point strictly inside, so a sufficiently small perturbation preserves all these incidences simultaneously. [Paper, p. 2](https://arxiv.org/pdf/2409.17078v3#page=2) · [Indexed polygon](RedBlue/Monochrome.lean#L12) · [Interior witnesses](RedBlue/MonochromeGeometry.lean#L124) · [Perturbed construction](RedBlue/Monochrome.lean#L51)

## Cardinality notation before equation (3)

Write $\lvert R(\mathcal T)\rvert$ on the left of the inequality immediately before (3). This step compares the number of red points in the tail with half the red count in the half-plane, rounded up. [Paper, p. 7](https://arxiv.org/pdf/2409.17078v3#page=7) · [Two scan directions](RedBlue/Sweep.lean#L206)
