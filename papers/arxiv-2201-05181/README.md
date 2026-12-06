# A simple proof of the Gan–Loh–Sudakov conjecture

Ting-Wei Chao and Zichao Dong prove that an $n$-vertex simple graph of maximum degree at most $\Delta$ has at most $a\binom{\Delta+1}{t}+\binom{b}{t}$ cliques of size $t\ge3$, where $n=a(\Delta+1)+b$ and $0\le b\le\Delta$. The disjoint union of $a$ complete graphs of order $\Delta+1$ and a complete graph of order $b$ attains the bound. [Journal article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v29i3p59) · [arXiv v2](https://arxiv.org/abs/2201.05181v2)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

## Paper statements and Lean proofs

| Paper statement | Mathematical result | Lean declaration |
| --- | --- | --- |
| [Theorem 1, pp. 1–2](https://arxiv.org/pdf/2201.05181v2#page=1) | The clique bound holds for every finite simple graph of maximum degree at most $\Delta$. The block construction attains equality. | [theorem_one](GLS/TheoremOne.lean#L13) · [integer parameters](GLS/TheoremOne.lean#L23) · [theorem_one_sharp](GLS/TheoremOne.lean#L39) |
| [Closed neighborhoods, p. 1](https://arxiv.org/pdf/2201.05181v2#page=1) | $T_v$ consists of the $t$-cliques meeting the closed neighborhood of $v$. | [closed](GLS/Basic.lean#L12) · [touching](GLS/Basic.lean#L14) |
| [Lemma 2, p. 2](https://arxiv.org/pdf/2201.05181v2#page=2) | Summing $\lvert T_v\rvert$ over the vertices gives at most $\sum_v\binom{\deg(v)+1}{t}$. | [lemma_two](GLS/LemmaTwo.lean#L74) |
| [Induction, p. 2](https://arxiv.org/pdf/2201.05181v2#page=2) | A vertex with few incident cliques allows deletion of its closed neighborhood. Convexity handles both possible remainders. | [exists_good_vertex](GLS/Induction.lean#L11) · [clique_deletion](GLS/Deletion.lean#L30) · [deletion_cases](GLS/DeletionCases.lean#L10) · [bound_from_average](GLS/Induction.lean#L19) |
| [Equations (1) and (2), pp. 2–3](https://arxiv.org/pdf/2201.05181v2#page=2) | Each allowable leaf set has $t!$ orders. Bad tuples repeat a single vertex and are counted by erasing the center. | [phi_tuple_count](GLS/LemmaTwo.lean#L53) · [phi_tuple_partition](GLS/LemmaTwo.lean#L38) · [phi_bad_bound](GLS/LemmaTwo.lean#L57) |
| [Equations (3) and (4), p. 3](https://arxiv.org/pdf/2201.05181v2#page=3) | Ordered neighbor tuples bound the good clique tuples and are themselves bounded by $t!\sum_v\binom{\deg(v)}t$. | [omega_good_bound](GLS/LemmaTwo.lean#L62) · [phi_good_le_omega](GLS/LemmaTwo.lean#L67) |
| [Support of (4), pp. 3–4](https://arxiv.org/pdf/2201.05181v2#page=3) | The good tuples are supported on connected induced subgraphs containing a $t$-clique. | [phi_support_iff](GLS/Support.lean#L11) · [omega_support_iff](GLS/Support.lean#L51) |
| [Three cases, p. 4](https://arxiv.org/pdf/2201.05181v2#page=4) | If the extra vertex has $k$ neighbors in the clique, its support contributes $(1,k)$, $(2,t-1)$ or $(t+1,t+1)$ admissible centers. Each center allows $t!$ orders of the other vertices. | [support_cases](GLS/Fibers.lean#L71) · [labelled_support_cases](GLS/SupportLabels.lean#L49) |

The machine-readable ledger records the source version, hypotheses and reviewed declarations. A separate note gives the corrected leaf list in the middle case. [Claim ledger](coverage.json) · [Source notes](ERRATA.md) · [Proof audit](AUDIT.md)

The package pins Lean 4.28.0 and the Mathlib revision in the Lake manifest. From the repository root, run the following command to build all modules, check their transitive axioms and replay the proofs. [Dependency lock](lake-manifest.json)

```sh
python scripts/verify.py arxiv-2201-05181 --fetch-cache
```
