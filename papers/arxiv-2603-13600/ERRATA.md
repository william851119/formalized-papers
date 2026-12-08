# Errata

Page numbers refer to [arXiv v3](https://arxiv.org/pdf/2603.13600v3).

## Theorem 2.2, page 4

At rank zero the edgeless graph is the unique graph. The displayed bound gives $1/4$. Apply it for positive rank and use the exact count one at rank zero. Lemma 3.1 uses the bound only for nonempty frequency graphs.

## Lemma 2.1, pages 3–4

The trivial case is $r<6$. At $r=6$ the right side can already be smaller than one. Induct on $h$ with the hypothesis $r\ge 6h$. Each of the four smaller quadratic polynomials has rank at least $6(h-1)$, which is exactly what the induction hypothesis requires. The displayed bias estimate holds.

## Ordered bipartite pivots, pages 8–10

- In the tripartite description, exclude both pivot endpoints before toggling the cross-edges. The two exclusive parts are $N(v)\setminus(N(u)\cup\{u\})$ and $N(u)\setminus(N(v)\cup\{v\})$. With the printed parentheses, a graph consisting of the pivot edge alone would lose that edge.
- In the rectangular biadjacency matrix, retain every entry of $X_L M X_R^T$. Equal row and column indices refer to vertices in different parts. Adjacencies used for the $i$th update are taken in $G_{i-1}$.
- For a pivot block with top row $(1,\alpha)$ and first column $(1,\beta)^T$, the remaining matrix is $B'+\beta\alpha$. The displayed block diagonal matrix is obtained by elementary row and column operations. Its lower-right block describes the graph after discarding the two pivot vertices.
- In Question 4.1, read the ambient size $n$ as the side length $r$. The finite failure bound $2(1-q)^{r/2}$ tends to zero whenever $qr\to\infty$.

## Appendix A, page 11

In Lemma A.3, when each candidate class is bounded below by half its expected size, the probability of finding no edge is bounded above by the displayed expression. In Lemma A.4, include the entire prescribed set $S$ in the forbidden set before choosing auxiliary vertices.
