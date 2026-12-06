# Source corrections for the affine-subspace statistics paper

## Edge-statistics background in the introduction

In arXiv:2607.25920v1, §1, the paragraph describing the graph edge-statistics conjecture includes the endpoint $\ell=\binom{k}{2}$ and refers to an arbitrary host graph. The TeX source is `paper-v2.tex`, line 93. These details concern a cited background result. [Affine-subspace paper](https://arxiv.org/abs/2607.25920v1)

**Suggested replacement.** For $0<\ell<\binom{k}{2}$, the inducibility of the family of $k$-vertex graphs with exactly $\ell$ edges is at most $1/e+o_k(1)$. Here inducibility takes the limit, as the number of host vertices tends to infinity, of the maximum proportion of $k$-subsets inducing exactly $\ell$ edges. [Fox and Sauermann, published theorem](https://www.advancesincombinatorics.com/article/12047-a-completion-of-the-proof-of-the-edge-statistics-conjecture)

**Reason.** In a complete host graph, every $k$-subset contains exactly $\binom{k}{2}$ edges. At that endpoint the probability is one, even in arbitrarily large hosts. For a host with exactly $k$ vertices and a nontrivial edge count $\ell$, its unique $k$-subset also has probability one of inducing $\ell$ edges. Both the strict upper endpoint and the large-host convention matter.
