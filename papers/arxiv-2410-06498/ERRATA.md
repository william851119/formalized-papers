# Corrections to arXiv v1

These page and statement numbers refer to the 9 October 2024 preprint. The main hypergraph-joints and entropy inequalities hold with the hypotheses in the statement guide. [Preprint](https://arxiv.org/abs/2410.06498v1) · [Statement guide](README.md)

## Definition 1.3, page 2

If the pattern has an isolated vertex, the number of supporting vertex sets at a fixed edge budget can be unbounded. Take the edgeless pattern on one vertex. A host with a single edge of size $M$ already has at least $M$ supporting singletons. For a nonempty pattern ground set, requiring every vertex to lie in an edge gives a finite, attained maximum. This condition follows from the existence of a fractional edge cover. [Unbounded example](HypergraphJoints/ConeBoundary.lean#L11) · [Refutation](HypergraphJoints/MaximumStatement.lean#L9) · [Attainment](HypergraphJoints/ConeMaximum.lean#L45)

The same example explains the positive base dimension in Theorem 1.6. If $d=0$ is allowed, the edgeless pattern on no vertices has no isolates, but its one-vertex cone is precisely the edgeless singleton. Taking $d\geq 1$ rules this out. [One-vertex cone](HypergraphJoints/ConeBoundary.lean#L11) · [Uniform bound](HypergraphJoints/ConeTheorems.lean#L26)

## Lemma 4.1, page 13

Assume that the flat in the rank identity contains a joint. On an untouched flat the sum of the assigned ranks is zero. This can happen even if the arrangement has a joint and every joint is counted. In the plane, take the coordinate lines in different colors and add the line $y=1$ to the color containing the vertical line. The origin is the only joint. The extra horizontal line receives zero rank, which still satisfies the upper bound needed in Theorem 3.1. [Rank identity](HypergraphJoints/FlatRanks.lean#L51) · [Arrangement with an untouched flat](HypergraphJoints/UntouchedFlat.lean#L57) · [Refutation](HypergraphJoints/RankStatements.lean#L45)

## Proof of Lemma 4.6, page 14

Minimize the lexicographically ordered list of scores after sorting it in descending order. The perturbation lowers the handicaps on the leading block. If any leading score decreases, the perturbed list is lexicographically smaller. Minimality therefore forces the equalities used in the rest of the argument. [Finite balancing argument](HypergraphJoints/BalanceFinite.lean#L36) · [Limiting lemma](HypergraphJoints/BalanceEmpty.lean#L12)

## Lemma 4.8, page 16

Assume that the set of joints is nonempty. At degree zero the ambient polynomial space already has dimension one, while an empty sum of surviving ranks is zero. One line in one color and no lines of a required second color realize the empty joint set. In Theorem 3.1 the prescribed joint masses sum to $1/d!>0$, which supplies the hypothesis. [Dimension bound](HypergraphJoints/LexVanishing.lean#L59) · [Refutation](HypergraphJoints/RankStatements.lean#L52) · [Theorem 3.1](HypergraphJoints/KeyTheorem.lean#L15)

## Entropy conventions

In Definition 1.13 a color with total edge weight zero contributes zero to the entropy sum. Choosing the uniform law on that color supplies the selector also in this case. In Lemma 2.4 a kernel value of zero observed with positive probability gives expected negative log equal to $+\infty$. [Edge selection](HypergraphJoints/Weights.lean#L17) · [Extended logarithmic bound](HypergraphJoints/ConditionalExtended.lean#L14)
