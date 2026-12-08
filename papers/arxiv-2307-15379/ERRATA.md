# Errata for arXiv v3

## Theorem 4.4

The empty tuple family can meet the cardinality hypothesis at the endpoint. Take the distinct-entry system in dimension two and a single block consisting of one point. The block is compatible. It contains no ordered pair of distinct points, so both its tuple family and its shadow are empty. At $t=c_1=1$ the hypothesis reads $0=1(1-1)$, while the printed conclusion would require at least one shadow element. Assume the tuple family is nonempty. The empty cases in which the asserted lower bound is zero also satisfy the inequality. The applications to Theorems 1.2 and 1.3 have positive cardinality. [Theorem 4.4](https://arxiv.org/pdf/2307.15379v3#page=12) · [Counterexample and exact domain](KKEntropy/Boundary.lean) · [Nonempty-family proof](KKEntropy/Shadow.lean)

In the sampling proof, choose a block with probability proportional to its number of good ordered $d$-tuples, and then sample a tuple uniformly in that block. This makes each tuple in the disjoint union equally likely, including when the block sizes differ. Empty blocks receive probability zero. [Sampling argument](https://arxiv.org/pdf/2307.15379v3#page=14) · [Uniform law on the union](KKEntropy/Sample.lean)

## Local corrections

- In Definition 2.6, remove the minus sign before $p_Y(y)$ in the last sum. The first sum already includes the minus sign from the definition of entropy. The final expression is $\sum_y p_Y(y)H(X\mid Y=y)$. [Definition 2.6](https://arxiv.org/pdf/2307.15379v3#page=4) · [Conditional entropy](KKEntropy/EntropyFormulas.lean)
- In the proof of Claim 3.2, keep the counting inequality in its multiplication form when the green degree is one or the type-A count vanishes. The required weak bound includes these endpoints. [Claim 3.2](https://arxiv.org/pdf/2307.15379v3#page=7) · [Local count](KKEntropy/RainbowLocal.lean) · [Endpoint argument](KKEntropy/RainbowEndpoint.lean)
- In the proof of Proposition 3.5, color each old rainbow simplex with the new color $c_{d+1}$. This gives $C'_{d+1}=T$ as in the next line of the paper. [Proposition 3.5](https://arxiv.org/pdf/2307.15379v3#page=9) · [Suspension](KKEntropy/Suspension.lean)
- At $k=r$ in Theorem 5.4, use the zero convention for a binomial coefficient with lower index $-1$. In the asymptotic comparison on the following page, the two leading coefficients also agree for $r=2$, $k=1$. This is the graph case where a nonempty family of pairs needs at least one marked vertex. [Theorem 5.4](https://arxiv.org/pdf/2307.15379v3#page=16) · [Endpoint](KKEntropy/PartialMain.lean) · [Coefficient comparison](KKEntropy/PartialAsymptotic.lean)
- In Theorem 5.5 assume $d\ge 2$. The displayed powers have $d-1$ in their denominators. [Theorem 5.5](https://arxiv.org/pdf/2307.15379v3#page=17) · [Weighted inequality](KKEntropy/Weighted.lean)
- In Appendix A’s first blue family, use the pair $v_j,v_{j+1}$ instead of $v_i,v_{i+1}$. The printed list gives 12 distinct blue edges. The correction gives the stated 16, and the corrected construction has 48 rainbow tetrahedra. [Appendix A](https://arxiv.org/pdf/2307.15379v3#page=19) · [Exact counts](KKEntropy/AppendixA.lean)
