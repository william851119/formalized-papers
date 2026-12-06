# A Purely Entropic Approach to the Rainbow Triangle Problem

Ting-Wei Chao and Hung-Hsun Hans Yu prove that the number $T$ of rainbow triangles in a three-edge-colored simple graph satisfies $T^2 \le 2RGB$, where $R,G,B$ count unordered edges of each color. Lean checks the paper's key injection, Lemma 2.1. Theorem 1.1 and its entropy argument remain open in this package. [arXiv:2407.14084v1](https://arxiv.org/abs/2407.14084v1)

<!-- coverage:start -->

12/25 listed obligations checked, 12 fidelity-reviewed. Full claim inventory.

Outstanding listed obligations include `counts`, `main`, `sampling`, `conditional-copies`, `joint-chain`, `uniform-neighbor`, `eq-2.1`, `swapped-membership`, `eq-2.2`, `entropy-split`, `entropy-domination`, `entropy-edges`, `log-bound`. See [the ledger](coverage.json).

<!-- coverage:end -->

## Statements and correspondence

- [Rainbow.lean](Rainbow.lean) defines the graph, its color-labeled triangles, the sextuples in $S_x$, and the outputs in $T_x$. `Rainbow.encode` implements the three branches in Figures 3–5. `Rainbow.color_identifies_branch` and `Rainbow.encode_injective` give the proof behind `Rainbow.key_injection`. The two blue-neighbor slots are ordered and can coincide. A red edge is its unordered pair of endpoints, so it carries no extra orientation bit.
- [Rainbow/Triangles.lean](Rainbow/Triangles.lean) proves that each unordered rainbow triangle has exactly one listing with the red-opposite vertex first, then the green-opposite vertex, then the blue-opposite vertex. The converse yields an unordered rainbow triangle from every such listing.
- [Rainbow/Membership.lean](Rainbow/Membership.lean) checks the sample support in §§2.1–2.2 for any two ordered triangles sharing the sampled blue edge. The sentence on p. 2 immediately below $T_x$ transposes the first two coordinates. Its proposed first edge is green, while $S_x$ requires blue. `Rainbow.printedOrder_impossible` proves this for every ordered rainbow triangle. `Rainbow.threeVertex_counterexample` realizes the correct and incorrect orders on the same graph. Page 3 uses the correct order. The ledger retains the literal p. 2 claim as blocked.
- [Rainbow/Factors.lean](Rainbow/Factors.lean) gives mutually inverse maps for factoring $S_x$ and $T_x$ into choices of neighbors, rooted triangles and red edges. [Rainbow/Weights.lean](Rainbow/Weights.lean) establishes the integer Cauchy–Schwarz estimate needed in a possible alternative proof. The numerical identifications of these factors with the graph counts are still outstanding.

## Source and verification

The target is the five-page July 19, 2024 preprint. The arXiv history lists v1. Both authors' publication pages list the work as a preprint. The related *Kruskal–Katona-type problems via the entropy method* gives an earlier proof and has a separate catalogue entry. The exact PDF retrieved on December 6, 2026 has SHA-256 `9af94ceff38fe18fad3373b7f59ce9731f05cf081569a9335c104fff25a15e99`. [PDF](https://arxiv.org/pdf/2407.14084v1) · [Chao's research page](https://www.twchao.org/research) · [Yu's research page](https://sites.google.com/view/hunghsun-hans-yu/research)

This package uses Lean 4.28.0 and its bundled standard library. The Lake manifest has no external packages. From the portfolio root, run

```sh
python scripts/verify.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

The second command also prints the elaborated declarations. To build the modules from this directory directly, run

```sh
lake build +Rainbow +Rainbow.Membership +Rainbow.Triangles +Rainbow.Factors +Rainbow.Weights
```

The [claim ledger](coverage.json) and [audit record](AUDIT.md) distinguish verified source claims from supporting lemmas and outstanding work. The original Lean implementation was written with Codex. The paper's authors have not reviewed this formalization.
