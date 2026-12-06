# A Purely Entropic Approach to the Rainbow Triangle Problem

Ting-Wei Chao and Hung-Hsun Hans Yu prove that a graph with $R$ red edges, $G$ green edges and $B$ blue edges has at most $\sqrt{2RGB}$ rainbow triangles. Edges and triangles are counted without orientation. The Lean theorem `Rainbow.Entropy.rainbow_triangle_bound_by_entropy` proves $T^2 \le 2RGB$ by the paper's entropy argument. It assumes finite color classes and permits infinitely many isolated vertices. [Paper, Theorem 1.1](https://arxiv.org/pdf/2407.14084v1#page=1) · [Lean proof](Rainbow/Entropy/SourceProof.lean)

<!-- coverage:start -->

24/25 verified as written, 24 fidelity-reviewed. 1 documented correction with checked refutation. Full claim inventory.

No listed obligations remain pending. See [the ledger](coverage.json).

<!-- coverage:end -->

## Following the proof

| Paper location | What Lean checks |
| --- | --- |
| §2.1, Figure 1 | An unordered rainbow triangle has a unique ordering by opposite edge color. When $T>0$, $\Delta$ is uniform over those triangles, and $u$ is uniform over the blue neighbors of its red-opposite vertex $v_r$. Given $v_r$, the choice of $u$ is independent of the opposite red edge. [Triangle ordering](Rainbow/Triangles.lean) · [Primary sampling law](Rainbow/Sampling.lean) · [Conditional law](Rainbow/Entropy/Neighbor.lean) |
| §2.1, equation (2.1) | The second triangle is a conditionally independent copy given the unordered blue edge $L_b=\{v_r,u\}$. The two conditional triangle laws agree. The entropy identities use this experiment, including the equality $H(u\mid\Delta)=H(u\mid v_r)$. [Resampling](Rainbow/Entropy/Resampling.lean) · [Single-draw identity](Rainbow/Entropy/NeighborIdentity.lean) · [Equation (2.1) in bits](Rainbow/Entropy/Bits.lean) |
| §2.2, Lemma 2.1 and (2.2); §2.3, Figures 3–5 | `Rainbow.encode` implements the three branches of the injection from $S_x$ into $T_x$. Its two blue-neighbor slots carry their order and may coincide. The red edge carries no orientation. Applying the injective encoding at each root gives the equality of conditional entropies in (2.2). [Key injection](Rainbow.lean) · [Sample support](Rainbow/Membership.lean) · [Equation (2.2)](Rainbow/Entropy/Encode.lean) |
| §2.2, p. 3 | Conditional subadditivity bounds the encoded tuple. The root and its encoded green neighbor have at most $2G$ possible ordered values. The unordered red and blue edges have at most $R$ and $B$ values. For $T>0$ these estimates give $\log_2(T^2)\le\log_2(2RGB)$. The case $T=0$ follows directly. [Conditional bounds](Rainbow/Entropy/Domination.lean) · [Support counts and logs](Rainbow/Entropy/Bounds.lean) · [Theorem 1.1](Rainbow/Entropy/SourceProof.lean) |

The library computes entropy in nats. The source-facing formulas divide each term by $\ln 2$ to give bits. The ledger links each displayed step to its Lean declarations and records the research direction in §3 separately. The paper's coordinate-order correction and its Lean refutation are in the errata. [Base-two identities](Rainbow/Entropy/Bits.lean) · [Claim ledger](coverage.json) · [Errata](ERRATA.md)

An alternative proof in the package takes cardinalities of the injection, double-counts colored incidences and applies integer Cauchy–Schwarz. The proof by entropy and this counting proof each extend from a finite vertex type to finite color classes by restricting to the vertices incident to edges. [Counting proof](Rainbow/MainBound.lean) · [Finite support](Rainbow/FiniteSupport.lean)

## Source and verification

The target is the five-page preprint arXiv:2407.14084v1. The PDF retrieved on December 6, 2026 has SHA-256 `9af94ceff38fe18fad3373b7f59ce9731f05cf081569a9335c104fff25a15e99`. Both authors' publication pages list the work as a preprint. Their related *Kruskal–Katona-type problems via the entropy method* has a separate portfolio entry. [Version history](https://arxiv.org/abs/2407.14084v1) · [Chao's research page](https://www.twchao.org/research) · [Yu's research page](https://sites.google.com/view/hunghsun-hans-yu/research)

The package pins Lean 4.28.0, Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and PFR at `761a18c8d30f1c0ab88e6b04983d6021c8b24257`. PFR provides the entropy and conditional independent copy theorems. [Lake manifest](lake-manifest.json) · [PFR entropy library](https://github.com/teorth/pfr/blob/761a18c8d30f1c0ab88e6b04983d6021c8b24257/PFR/ForMathlib/Entropy/Basic.lean)

From the portfolio root, run

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/verify.py arxiv-2407-14084 --inspect
```

The first command fetches the pinned Mathlib cache, builds the package and audits its declarations. The second also prints the elaborated statements and definitions. From this paper directory, `lake build` builds the Lean library directly. The formalization and semantic review were performed by Codex agents. Independent human and author review are outstanding. [Audit record](AUDIT.md)
