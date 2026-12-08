# Errata for arXiv v1

## Lemma 4.10, page 11

A locally directed acyclic graph can acquire a locally directed cycle if an arbitrary signed realization is inserted into a blown-up vertex. Take two parallel edges with equal signs at the vertex to be replaced and opposite signs at their other endpoint. Replace the first vertex by the endpoints of a single edge and give each of its incidences the opposite sign to the external incidences there. The resulting three vertices form a locally directed cycle. Both original graphs admit topological orders. [Printed statement and counterexample](EdgeInducibility/LocalSubstitutionBoundary.lean) · [Source, page 11](https://arxiv.org/pdf/2509.24064v1#page=11)

Choose the signs of the inserted copy so that its forward sign at each new vertex agrees with the old forward sign. Its topological order can then replace the old vertex in the outer order. The iterated constructions in Theorems 1.5 and 4.13 use this choice. [Compatible substitution](EdgeInducibility/LocalSubstitution.lean)

## Formula domains

- **Theorem 1.5, page 3.** Use the stated lower bound for $k\ge2$. At $k=1$ the denominator $2^k(k^k-k)$ vanishes. The graph is a single edge and has edge inducibility 1. The Lean formula also covers the empty graph under the convention $0^0=1$. [Bound](EdgeInducibility/MatchingBoundary.lean) · [Single edge](EdgeInducibility/TwoPartCopyExact.lean) · [Source, page 3](https://arxiv.org/pdf/2509.24064v1#page=3)
- **Section 5.1, pages 17–18.** The star $K_{1,t}$ and the balanced split graph have density $2^{-t}$ for $t\ge2$. At $t=1$ each is a single edge of density 1. The balanced biclique formula includes $t=1$. For the clique formula on nonempty graphs, $t\ge2$ ensures the standing hypothesis of no isolated vertices. [Single-edge boundary](EdgeInducibility/TwoPartCopyExact.lean) · [Table 1](EdgeInducibility/SmallTable.lean) · [Source, page 17](https://arxiv.org/pdf/2509.24064v1#page=17)

## Corrections to the text

- **Lemma 2.8 and Corollary 2.9, pages 5–6.** Use the pattern’s fractional independence number $\alpha^*(G)$ in the final display of the lemma. In the corollary the normalized quantity is $\operatorname{eind}(G)$. [General bounds](EdgeInducibility/GeneralBounds.lean) · [Source, page 6](https://arxiv.org/pdf/2509.24064v1#page=6)
- **Theorem 3.2, page 7.** In the normalization after pinching pendant edges, the fractional independence number equal to $n$ is $\alpha^*(G′)$ for the graph with the new leaves. [Normalization](EdgeInducibility/SandwichUpper.lean) · [Source, page 7](https://arxiv.org/pdf/2509.24064v1#page=7)
- **Theorem 4.13, page 15.** With the indexing used in the recursion, $H_{4^t}$ has $4^{t+1}$ vertices. Its induced-path density starts at $3/4$, so replace “increases to” with “tends to” when describing its limit $10/31$. [Four-class count](EdgeInducibility/LocalPathCounting.lean) · [Recursive construction](EdgeInducibility/LocalPathSequence.lean) · [Source, page 15](https://arxiv.org/pdf/2509.24064v1#page=15)
- **Appendix A, pages 22–23.** In the final inequality use $\operatorname{aind}(\mathrm{DP}_3)$ for the density over acyclic directed hosts. The triplet counted in the proof is an induced directed path. [Theorem A.1](EdgeInducibility/DirectedPathLimit.lean) · [Source, page 23](https://arxiv.org/pdf/2509.24064v1#page=23)
