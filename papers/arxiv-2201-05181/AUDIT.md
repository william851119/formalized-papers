# Mathematical audit

## Source and provenance

The target is Chao and Dong’s four-page arXiv v2 manuscript, submitted August 11, 2022. The four-page journal article appeared in *The Electronic Journal of Combinatorics* 29(3), P3.59, on September 23, 2022. Their theorem, incidence lemma, equations (1)–(4), case analysis and deletion argument agree. Both PDFs print the same omission in one leaf list. The SHA-256 digests of both files are recorded in the ledger. [arXiv v2](https://arxiv.org/pdf/2201.05181v2) · [Published PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i3p59/pdf) · [Source notes](ERRATA.md)

The Lean code was written for this collection. Mathlib supplies simple graphs, finite cliques, induced graphs, finite sets, permutations and binomial coefficients. The project uses the repository’s pinned Lean and Mathlib versions. Searches by title, arXiv ID and conjecture name found no earlier paper-specific Lean project in the consulted public indexes.

## Mathematical correspondence

The proof counts unordered cliques with Mathlib’s `SimpleGraph.cliqueFinset`. An ordered tuple has a distinguished vertex and an embedding of `Fin t` into the vertex type. Each possible leaf set has exactly $t!$ labelings. Reindexing by the union of the center and leaves gives an induced support with $t+1$ vertices. [Equations (1)–(4)](https://arxiv.org/pdf/2201.05181v2#page=2)

For each such support, remove a distinguished vertex to obtain a clique $S$ and let $k$ count its neighbors in $S$. The proof counts admissible centers in each of the three cases in the paper. For $k=t-1$, the two nonadjacent vertices can each be the $\Phi$ center, and the other $t-1$ vertices can each be the $\Omega$ center. This is the step requiring $2\le t-1$. [Three support cases](https://arxiv.org/pdf/2201.05181v2#page=4)

Deleting a closed neighborhood preserves precisely the cliques outside it. Binomial convexity handles both possibilities for the remainder when that neighborhood is removed. In the equality example a positive-size clique belongs to one complete component, including when the remainder block has zero vertices. The formalization treats the empty graph and degree bound zero. [Theorem 1](https://arxiv.org/pdf/2201.05181v2#page=1) · [Induction](https://arxiv.org/pdf/2201.05181v2#page=2)

The historical triangle reduction and the account of Chase’s earlier proof belong to the introduction. The present proof uses the full range $t\ge3$ in the same double count. [Introduction and bibliography](https://arxiv.org/abs/2201.05181v2)

## Verification

The package pins Lean 4.28.0 and Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The kernel checked the main theorem, integer-parameter form, extremizing graph, incidence lemma, support and label counts, and the counterexample and correction. Independent Codex agents compared the elaborated statements with the source. Their axiom audits found only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. Human review has not taken place. [Ledger and review notes](coverage.json) · [Theorem 1](GLS/TheoremOne.lean#L13) · [Lemma 2](GLS/LemmaTwo.lean#L74) · [Erratum](ERRATA.md)

On 6 December 2026, a clean local checkout at `9ac6234` started with the pinned third-party dependencies and an empty paper build directory. The command below built all 16 production modules, audited 44 declarations and the remaining local helpers, checked the type of the refutation, and completed kernel replay of all 16 modules. The ledger accounts for 16 reviewed results or definitions, including the corrected leaf list, and one refuted intermediate equality. [Tested revision](https://github.com/william851119/formalized-papers/commit/9ac62347395488cb16d3f79b1004d7d65fa65c05)

```sh
python scripts/verify.py arxiv-2201-05181
```
