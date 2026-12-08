# Errata

In Definition 5.1 on page 11, the permutation acts on the $k$ coordinates of the ordered edge. Replace the printed $[n]$ by $[k]$. [Definition 5.1](https://arxiv.org/pdf/2412.08075v3#page=11)

The existence of an optimizing random edge on pages 11–12 requires a graph with an edge. On an edgeless graph, assign the entropic density the value zero. This gives the same value as the polynomial radius in Proposition 5.4. In Claim 5.5 require $\beta>0$ before dividing by the partition function. [Claim 5.5](https://arxiv.org/pdf/2412.08075v3#page=12) · [Zero cases](EntropyTuran/SpectralSpecial.lean)

In the Lagrange-multiplier proof of Proposition 5.4 on pages 13–14, the derivative gives the edge-product formula on the support of the optimizing law. Summing over those edges gives the inequality needed for the upper bound. Equality in the finite relative-entropy bound also gives the product formula on all edges. [Support calculation](EntropyTuran/SpectralUpper.lean) · [Equality case](EntropyTuran/SpectralMultiplier.lean)

In the proof of Lemma 7.4 on page 20, the finite sum over the first $i$ positive gaps should run over $\delta_1+\cdots+\delta_i\le N-1$. The full sequence starts at $t_0=1$ and ends at $t_{i+1}=N+1$, so its $i+1$ gaps sum to $N$ and the last gap is at least one. The corrected finite sums have the same limit as $N$ tends to infinity. [Section 7.2](https://arxiv.org/html/2412.08075v3#S7.SS2)

In the proof of Theorem 1.8 on page 22, the second logarithm in the binary entropy formula should read $\log_2(1-\alpha)$. The corrected formula is $h(\alpha)=-\alpha\log_2\alpha-(1-\alpha)\log_2(1-\alpha)$. Its continuous extension satisfies $h(1)=0$, as used to choose $\alpha$ in the proof. [Section 7.3](https://arxiv.org/html/2412.08075v3#S7.SS3)

In the proof of Lemma 8.4 on page 25, the hypothesis $i\le k-s$ gives $k-i\ge s$. Choose $s$ vertices from the common core of size $k-i$. The omitted core vertices lie with this smaller core in the original core face, and each chosen outer vertex lies with it in its own core-plus-vertex face. This gives the homomorphism used to bound the overlap of the supports. [Lemma 8.4](https://arxiv.org/html/2412.08075v3#S8)

In the proof of Proposition A.2 on page 32, maximality gives the strict inequality at $s+1$. The corrected inequality is $k-(s+1)<\sum_{i=1}^{s}i/(r-i)$. Lemma A.1 gives $s<k$ for $k\ge 2$, so $s+1$ lies in the permitted range. The resulting estimate gives the stated limit. [Appendix A](https://arxiv.org/html/2412.08075v3#A1)
