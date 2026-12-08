# Errata and scope

The following notes use the journal’s ascending-power coefficient convention. [Journal article](https://doi.org/10.1016/j.disc.2022.113303)

## Coefficient criteria

- **Theorems 1.1 and 4.1, pp. 3 and 7.** In the ratio test, the number of nonzero roots must be eventually positive. If little-o is defined by norm inequalities, zero is little-o of zero. The monomial sequence $X^n$ then meets the numerical inequality while its coefficient index has variance zero. Require eventual positivity of the denominator. The same qualification applies to graph criteria with the corresponding zero rank or zero matching number. [Monomial boundary](GraphPolyNormal/CriterionBoundaries.lean) · [Edgeless graph boundary](GraphPolyNormal/GraphBoundaries.lean)
- **Theorem 3.1, pp. 4–5.** Use the actual polynomial degree in the squared denominator and let the degrees tend to infinity. An index that only bounds the degree would allow the fixed polynomial $1$ to pass the test after appending zeros. [Degree boundary](GraphPolyNormal/CriterionBoundaries.lean)

## Matching numbers

- **Maximum-degree assertion, p. 5.** The condition $\Delta=o(v)$ alone does not imply normality. Take the paper’s disjoint union of $n$ stars with $n$ leaves each. It has $n(n+1)$ vertices and maximum degree $n$, while the probability of a maximum matching tends to $e^{-1}$. A continuous Gaussian limit cannot have such an atom. Theorem 3.2 supplies the sufficient condition $e=o(\beta^2)$, where $\beta$ is the maximum matching size. [Star calculation](GraphPolyNormal/StarMatchings.lean) · [Theorem 3.2](GraphPolyNormal/CountApplications.lean)
- **Remark 3.1(ii), p. 6.** The unbalanced complete bipartite construction with fixed shore ratio $r>1$ has density $r/(1+r)^2<1/4$. It treats the open range. At $1/4$, complete the short shore to a clique and use $r=1+\sqrt 2$. The matching number still grows linearly, and the maximum-size event retains positive probability. This proves the stated endpoint. [Endpoint proof](GraphPolyNormal/MatchingSharpness.lean)

## Graph polynomials

- **Corollary 4.1 and Remark 4.2(i), pp. 8–9.** For connected graphs, assume eventually at least two vertices. A repeated one-vertex graph has edge density zero and its Laplacian polynomial is $X$. Its coefficient distribution is deterministic. The usual growing-order convention suffices. [Singleton counterexample](GraphPolyNormal/ConnectedBoundary.lean#L17) · [Connected case](GraphPolyNormal/GraphApplications.lean)
- **Remarks 4.1–4.2, pp. 8–9.** A positive limiting density describes the excluded regime among sequences for which the density converges. Arbitrary sequences can also have oscillating density. At density zero, write convergence to zero. In the construction for a prescribed density $r$, round the product $N\sqrt{1-2r}$ when choosing the size of the independent side. [Edge densities and rounding](GraphPolyNormal/SplitDensity.lean)
- **Complete-graph limit, p. 8.** In ascending powers, the polynomial has a factor $X$. The mass tending to $e^{-1}/k!$ occurs at index $k+1$ for fixed $k\ge 0$. [Coefficient limit](GraphPolyNormal/CompleteLimit.lean)
- **Corollaries 4.2 and 4.3, p. 9.** Let the tree orders tend to infinity. Repeating a fixed tree keeps the coefficient distribution fixed. A singleton already yields a deterministic distribution. [Tree criterion](GraphPolyNormal/GraphApplications.lean) · [Subdivision criterion](GraphPolyNormal/SubdivisionCorollary.lean)
- **Identity before Corollary 4.3, p. 9.** For a tree $T$ on $v$ vertices, the magnitude of the coefficient of $X^k$ in its Laplacian polynomial is $m(S(T),v-k)$. At $k=v$ that coefficient is one, while $S(T)$ has $2v-1$ vertices and cannot have a matching of size $v$. Reversing the index reflects the standardized distribution, so the corollary follows. [Correct coefficient identity](GraphPolyNormal/SubdivisionCorollary.lean#L15) · [Singleton counterexample to the printed identity](GraphPolyNormal/SubdivisionReversal.lean#L45) · [Zhou and Gutman](https://doi.org/10.1080/03081080601002254)
