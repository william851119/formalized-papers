# A Purely Entropic Approach to the Rainbow Triangle Problem

Ting-Wei Chao and Hung-Hsun Hans Yu prove that the number $T$ of rainbow triangles in a three-edge-colored simple graph satisfies $T^2 \le 2RGB$, where $R,G,B$ count unordered edges of each color. Lean checks this bound (Theorem 1.1) and the paper's key injection (Lemma 2.1). The formalization of the paper's entropy argument is partial. [arXiv:2407.14084v1](https://arxiv.org/abs/2407.14084v1)

<!-- coverage:start -->

14/25 listed obligations checked, 14 fidelity-reviewed. Full claim inventory.

Outstanding listed obligations include `sampling`, `conditional-copies`, `joint-chain`, `uniform-neighbor`, `eq-2.1`, `swapped-membership`, `eq-2.2`, `entropy-split`, `entropy-domination`, `entropy-edges`, `log-bound`. See [the ledger](coverage.json).

<!-- coverage:end -->

## Statements and correspondence

- [Rainbow.lean](Rainbow.lean) defines the graph, its color-labeled triangles, the sextuples in $S_x$, and the outputs in $T_x$. `Rainbow.encode` implements the three branches in Figures 3–5. `Rainbow.color_identifies_branch` and `Rainbow.encode_injective` give the proof behind `Rainbow.key_injection`. The two blue-neighbor slots are ordered and can coincide. A red edge is its unordered pair of endpoints, so it carries no extra orientation bit.
- [Rainbow/Triangles.lean](Rainbow/Triangles.lean) proves that each unordered rainbow triangle has exactly one listing with the red-opposite vertex first, then the green-opposite vertex, then the blue-opposite vertex. The converse yields an unordered rainbow triangle from every such listing.
- [Rainbow/Membership.lean](Rainbow/Membership.lean) checks the sample support in §§2.1–2.2 for any two ordered triangles sharing the sampled blue edge. The source correction appears in [ERRATA.md](ERRATA.md).
- [Rainbow/Factors.lean](Rainbow/Factors.lean) gives mutually inverse maps for factoring $S_x$ and $T_x$ into choices of neighbors, rooted triangles and red edges. [Rainbow/LocalCount.lean](Rainbow/LocalCount.lean) takes cardinalities. Writing $t_x$ for the number of triangles rooted at $x$, and $b_x,g_x$ for its blue and green degrees, it gives the local bound $t_x\sum_{y\in N_b(x)}(t_x+t_y)\le g_x b_x^2 R$.
- [Rainbow/TriangleCount.lean](Rainbow/TriangleCount.lean) identifies $T$ with the sum of the rooted counts. [Rainbow/Incidence.lean](Rainbow/Incidence.lean) converts sums over colored neighbors to sums over both ends of each unordered edge, including the identity that the green degrees sum to $2G$. [Rainbow/Weights.lean](Rainbow/Weights.lean) proves an integer Cauchy–Schwarz bound for weighted edge sums.
- [Rainbow/MainBound.lean](Rainbow/MainBound.lean) proves `Rainbow.Counting.rainbow_triangle_bound`. Its alternative proof sums the local bound using weights proportional to reciprocal blue degree; vertices with zero blue degree have zero rooted triangles. [Rainbow/FiniteSupport.lean](Rainbow/FiniteSupport.lean) shows that finite color classes suffice even in the presence of infinitely many isolated vertices. The three color classes and the triangles may be empty.

## Source and verification

The target is the five-page July 19, 2024 preprint. The arXiv history lists v1. Both authors' publication pages list the work as a preprint. The related *Kruskal–Katona-type problems via the entropy method* gives an earlier proof and has a separate catalogue entry. The exact PDF retrieved on December 6, 2026 has SHA-256 `9af94ceff38fe18fad3373b7f59ce9731f05cf081569a9335c104fff25a15e99`. [PDF](https://arxiv.org/pdf/2407.14084v1) · [Chao's research page](https://www.twchao.org/research) · [Yu's research page](https://sites.google.com/view/hunghsun-hans-yu/research)

The injection uses Lean 4.28.0 and its bundled standard library. The finite cardinality proofs use Mathlib 4.28.0, pinned to commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The Lake manifest locks the transitive dependencies. From the portfolio root, run

```sh
python scripts/verify.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

The second command also prints the elaborated declarations. To build the modules from this directory directly, run

```sh
lake build +Rainbow.MainBound +Rainbow.Membership
```

The [claim ledger](coverage.json) and [audit record](AUDIT.md) distinguish verified source claims from supporting lemmas and outstanding work. The original Lean implementation was written with Codex. The paper's authors have not reviewed this formalization.
