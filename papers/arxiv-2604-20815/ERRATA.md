# Errata

## The range of the 2-coherent construction

In Theorems 1.1 and 2.1, take an integer $t\ge2$. The 2-coherent construction works for every $n\ge n_0(t)$, with an absolute constant in the lower bound. The planar construction in Theorem 2.2 starts with roughly $n/(t-1)$ points and rectangles on each side and takes $t-1$ copies of each. Thus the logarithmic factor initially comes from the smaller configuration. For fixed $t$ it has the required order as $n$ grows. At $t=n$, a uniform lower bound of the displayed order would eventually exceed the total of $n^r$ possible edges. [Theorems 2.1 and 2.2](https://arxiv.org/pdf/2604.20815v1#page=5)

## The sharpness construction after Theorem 3.1

Use $t-1$ boxes from the exceptional part at the group's common point. Using $t$ could create the forbidden complete hypergraph. An alternative avoids dividing the parts into groups. For each choice of the exceptional part $i$, put $t-1$ of its boxes and all the boxes from the other parts at the origin. This gives $(t-1)\prod_{j\ne i}n_j$ edges. Taking the largest of the $r$ resulting counts proves the claimed order when $n_i\ge t-1$ in every part. If a part has fewer than $t$ boxes, the maximum is exactly $\prod_i n_i$. [Section 3](https://arxiv.org/pdf/2604.20815v1#page=7)

## Lemma 4.5

For $b=1$ and $d\ge2$, the displayed $b(\log b)^{d-1}$ is zero. Use $b\max\{1,\log b\}^{d-1}$, or state the lemma for $b\ge2$ and cover the $b=1$ case with the single pair of the two entire parts. Proposition 4.4 uses a large value of $b$. [Lemma 4.5](https://arxiv.org/pdf/2604.20815v1#page=13)

## The last embedding in Section 4.4

When $d<r$, thicken a box from part $j$ in **each** new coordinate other than $j$. This includes boxes in the first $d$ parts. Choose all new intervals to contain zero so that extension by zero preserves every original intersection; projecting away the new coordinates recovers it. This gives the claimed canonical directions and intersection hypergraph. [Section 4.4](https://arxiv.org/pdf/2604.20815v1#page=20)

## Appendix A

In the proof of Proposition A.2, the first endpoint family has $2m$ points. Proposition A.1 gives $e(G_A)<2mt+3n(2s-1)$. Exchanging the roles gives $e(G_B)<2ns+3m(2t-1)$. Every intersecting pair accounts for at least two endpoint incidences, so the conclusion $e(G)<4(mt+ns)$ follows. [Proposition A.2](https://arxiv.org/pdf/2604.20815v1#page=24)

In Proposition A.3, the induction hypothesis for $r-1$ parts uses $4^{r-2}$ in the comparison with $T$. This agrees with the displayed definition of $T$ and gives the stated $4^{r-1}$ after applying the two-part bound. [Proof of Proposition A.3](https://arxiv.org/pdf/2604.20815v1#page=25)
