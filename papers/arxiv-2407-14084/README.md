# A Purely Entropic Approach to the Rainbow Triangle Problem

Ting-Wei Chao and Hung-Hsun Hans Yu prove that a graph with $R$ red edges, $G$ green edges and $B$ blue edges has at most $\sqrt{2RGB}$ rainbow triangles. Edges and triangles are counted without orientation. The Lean theorem `Rainbow.Entropy.rainbow_triangle_bound_by_entropy` proves $T^2 \le 2RGB$ by the paper's entropy argument. It assumes finite color classes and permits infinitely many isolated vertices. [Paper, Theorem 1.1](https://arxiv.org/pdf/2407.14084v1#page=1) · [Lean proof](Rainbow/Entropy/SourceProof.lean#L82)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

## Paper-to-Lean correspondence

The page links open the versioned manuscript. Each declaration link opens its first source line. Entropies in the table are in bits. The Lean entropy library uses nats, so the base-two statements divide by $\ln 2$. [Unit conversion](Rainbow/Entropy/Bits.lean#L11)

| Paper | Mathematical statement | Lean declaration |
| --- | --- | --- |
| [§1, graph and counts](https://arxiv.org/pdf/2407.14084v1#page=1) | Each unordered edge has at most one color. $R,G,B$ count unordered edges, and $T$ counts unordered rainbow triangles. | [Color](Rainbow.lean#L16) · [Graph](Rainbow.lean#L21) · [Edges](Rainbow/Factors.lean#L16) · [IsRainbow](Rainbow/Triangles.lean#L15) · [UnorderedTriangles](Rainbow/TriangleCount.lean#L10) |
| [Theorem 1.1](https://arxiv.org/pdf/2407.14084v1#page=1) | The number of rainbow triangles satisfies $T^2\le 2RGB$, equivalently $T\le\sqrt{2RGB}$. The entropy proof includes $T=0$ and extends to graphs with finite color classes. | [rainbow_triangle_bound_by_entropy_finite](Rainbow/Entropy/SourceProof.lean#L65) · [rainbow_triangle_bound_by_entropy](Rainbow/Entropy/SourceProof.lean#L82) |
| [§2.1, opposite-color labels](https://arxiv.org/pdf/2407.14084v1#page=1) | Every unordered rainbow triangle has a unique ordering $(v_r,v_g,v_b)$ by opposite edge color. This identifies triangles counted by their root with unordered triangles. | [ordered_isRainbow](Rainbow/Triangles.lean#L20) · [exists_unique_orientation](Rainbow/Triangles.lean#L56) · [rootedTriangleEquiv](Rainbow/TriangleCount.lean#L31) · [sum_rooted_eq_triangles](Rainbow/TriangleCount.lean#L38) |
| [§2.1, Figure 1](https://arxiv.org/pdf/2407.14084v1#page=2) | For $T>0$, draw $\Delta$ uniformly and draw $u$ uniformly from the blue neighbors of $v_r$. Given $v_r$, this choice is independent of the opposite red edge. | [primaryLaw_triangleMarginal](Rainbow/Sampling.lean#L55) · [neighborLaw_of_condition](Rainbow/Entropy/Neighbor.lean#L35) · [neighbor_red_condIndepFun](Rainbow/Entropy/Neighbor.lean#L128) |
| [§2.1, resampling](https://arxiv.org/pdf/2407.14084v1#page=2) | Given $L_b=\{v_r,u\}$, the two triangles have equal conditional laws and are conditionally independent. The second red-opposite vertex belongs to $L_b$. | [source_experiment](Rainbow/Entropy/Resampling.lean#L107) · [resampled_copies](Rainbow/Entropy/Resampling.lean#L40) · [resample_anchor](Rainbow/Membership.lean#L13) |
| [§2.1, chain rule](https://arxiv.org/pdf/2407.14084v1#page=2) | $(\Delta,u)$ and $(\Delta,L_b)$ determine one another. Hence $H(\Delta,u)=H(L_b)+H(\Delta\mid L_b)=H(\Delta)+H(u\mid\Delta)$. | [triangle_edge_injective](Rainbow/Entropy/Variables.lean#L26) · [joint_chain_bits](Rainbow/Entropy/Bits.lean#L16) |
| [§2.1, single draw](https://arxiv.org/pdf/2407.14084v1#page=2) | $H(u\mid\Delta)=H(u\mid v_r)$. This gives $H(\Delta)=H(\Delta\mid L_b)+H(L_b)-H(u\mid v_r)$, and the same expression using $\Delta'$ in the conditional term. | [sampled_neighbor_entropies](Rainbow/Entropy/Neighbor.lean#L153) · [single_draw_entropy_bits](Rainbow/Entropy/NeighborIdentity.lean#L14) |
| [Equation (2.1)](https://arxiv.org/pdf/2407.14084v1#page=2) | $2H(\Delta)=H(\Delta,\Delta'\mid L_b)+2H(L_b)-2H(u\mid v_r)=H(\Delta,u,\Delta')+H(L_b)-2H(u\mid v_r)$. | [equation_2_1_bits](Rainbow/Entropy/Bits.lean#L38) |
| [§2.2, ordered triples and $S_x$](https://arxiv.org/pdf/2407.14084v1#page=2) | A source sextuple contains two ordered rainbow triangles, a blue neighbor $y$ of $x$, and a second root $z\in\{x,y\}$. | [Ordered](Rainbow.lean#L27) · [Source](Rainbow.lean#L31) |
| [§2.2, $T_x$](https://arxiv.org/pdf/2407.14084v1#page=2) | A target tuple contains a green neighbor, two blue neighbors in ordered slots that may agree, and an unordered red edge. | [endpoints](Rainbow.lean#L44) · [Target](Rainbow.lean#L47) |
| [§2.2, membership below $T_x$](https://arxiv.org/pdf/2407.14084v1#page=2) | The printed order $(v_b,v_g)$ in the first two positions is impossible. A three-vertex counterexample realizes the error. The proof uses $(v_g,v_b)$ on p. 3. [Erratum E1](ERRATA.md) | [printedOrder_impossible](Rainbow/Membership.lean#L44) · [threeVertex_counterexample](Rainbow/Membership.lean#L73) |
| [§2.2, corrected membership](https://arxiv.org/pdf/2407.14084v1#page=3) | In the order used on this page, $(v_g,v_b,u,v'_r,v'_g,v'_b)$ belongs to $S_{v_r}$. | [sampledSource](Rainbow/Membership.lean#L21) · [sampledSource_coordinates](Rainbow/Membership.lean#L36) |
| [Lemma 2.1](https://arxiv.org/pdf/2407.14084v1#page=2) | For every vertex $x$, there is an injection $S_x\hookrightarrow T_x$. | [key_injection](Rainbow.lean#L133) |
| [§2.2, equation (2.2)](https://arxiv.org/pdf/2407.14084v1#page=3) | With encoded tuple $(w,s_1,s_2,L_r)$, $H(v_g,v_b,u,\Delta'\mid v_r)=H(w,s_1,s_2,L_r\mid v_r)$. | [sampled_condEntropy_encode](Rainbow/Entropy/Encode.lean#L61) · [entropyPair](Rainbow/Entropy/Encode.lean#L84) |
| [§2.2, splitting off the root](https://arxiv.org/pdf/2407.14084v1#page=3) | The root term is $H(v_r)$. Swapping the two labels preserves the remaining conditional entropy, which (2.2) identifies with the encoded entropy. | [entropy_split_root](Rainbow/Entropy/Chain.lean#L110) · [swap_input_entropy](Rainbow/Entropy/Chain.lean#L125) · [source_entropy_steps_bits](Rainbow/Entropy/Bits.lean#L52) |
| [§2.2, subadditivity display](https://arxiv.org/pdf/2407.14084v1#page=3) | The encoded conditional entropy is bounded by the sum of its four conditional marginal entropies, then by $H(w\mid v_r)+2H(u\mid v_r)+H(L_r)$. | [output_conditional_subadditivity](Rainbow/Entropy/Domination.lean#L42) · [blueNeighbor_condEntropy_le](Rainbow/Entropy/Domination.lean#L15) · [encoded_marginal_bounds_bits](Rainbow/Entropy/Intermediate.lean#L17) |
| [§2.2, edge-entropy display](https://arxiv.org/pdf/2407.14084v1#page=3) | Canceling the neighbor terms gives $2H(\Delta)\le H(w\mid v_r)+H(v_r)+H(L_r)+H(L_b)=H(v_r,w)+H(L_r)+H(L_b)$. | [source_entropy_steps_bits](Rainbow/Entropy/Bits.lean#L52) |
| [§2.2, support sizes](https://arxiv.org/pdf/2407.14084v1#page=3) | The oriented green-edge pair has at most $2G$ values. The red and blue edge variables have at most $R$ and $B$ values. The uniform triangle has entropy $\log_2 T$. | [green_pair_entropy_le](Rainbow/Entropy/Bounds.lean#L31) · [red_edge_entropy_le](Rainbow/Entropy/Bounds.lean#L49) · [blue_edge_entropy_le](Rainbow/Entropy/Bounds.lean#L55) · [primary_triangle_entropy](Rainbow/Entropy/Bounds.lean#L62) |
| [§2.2, final logarithmic display](https://arxiv.org/pdf/2407.14084v1#page=3) | For $T>0$, $\log_2(T^2)=2H(\Delta)\le\log_2(2G)+\log_2 R+\log_2 B=\log_2(2RGB)$. | [final_entropy_bound](Rainbow/Entropy/Bounds.lean#L137) · [count_bound_of_log](Rainbow/Entropy/Bounds.lean#L111) |
| [§2.3, construction](https://arxiv.org/pdf/2407.14084v1#page=3) · [Figures 3–5](https://arxiv.org/pdf/2407.14084v1#page=4) | Three cases define the image of each source tuple. The color of the edge between the green slot and the first blue slot identifies which branch was used. | [encode](Rainbow.lean#L67) · [color_identifies_branch](Rainbow.lean#L80) |
| [§2.3, decoding](https://arxiv.org/pdf/2407.14084v1#page=4) | The output determines all six source coordinates. In the third branch, feasibility determines the second root before the red edge is oriented. | [encode_injective](Rainbow.lean#L112) |

[§3](https://arxiv.org/pdf/2407.14084v1#page=4) continues on [p. 5](https://arxiv.org/pdf/2407.14084v1#page=5) with an open research direction about discovering such entropy inequalities and injections systematically. Its status is recorded in the [claim ledger](coverage.json).

### Alternative counting proof

The package also proves Theorem 1.1 by counting the injection, summing over colored incidences and applying integer Cauchy–Schwarz. This gives a second route to the same graph bound. [local_count_bound](Rainbow/LocalCount.lean#L20) · [degree_sum](Rainbow/Incidence.lean#L102) · [weighted_edge_bound](Rainbow/Weights.lean#L57) · [rainbow_triangle_bound](Rainbow/MainBound.lean#L102) · [bound_of_finite_color_classes](Rainbow/FiniteSupport.lean#L97)

## Source and verification

The target is the five-page preprint arXiv:2407.14084v1. The PDF retrieved on December 6, 2026 has SHA-256 `9af94ceff38fe18fad3373b7f59ce9731f05cf081569a9335c104fff25a15e99`. Both authors' publication pages list the work as a preprint. Their related *Kruskal–Katona-type problems via the entropy method* has a separate portfolio entry. [Version history](https://arxiv.org/abs/2407.14084v1) · [Chao's research page](https://www.twchao.org/research) · [Yu's research page](https://sites.google.com/view/hunghsun-hans-yu/research)

The package pins Lean 4.28.0, Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and PFR at `761a18c8d30f1c0ab88e6b04983d6021c8b24257`. PFR provides the entropy and conditional independent copy theorems. [Lake manifest](lake-manifest.json) · [PFR entropy library](https://github.com/teorth/pfr/blob/761a18c8d30f1c0ab88e6b04983d6021c8b24257/PFR/ForMathlib/Entropy/Basic.lean)

From the portfolio root, run

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/verify.py arxiv-2407-14084 --inspect
```

The first command fetches the pinned Mathlib cache, builds the package and audits its declarations. The second also prints the elaborated statements and definitions. From this paper directory, `lake build` builds the Lean library directly. The formalization and semantic review were performed by Codex agents. Independent human and author review are outstanding. [Audit record](AUDIT.md)
