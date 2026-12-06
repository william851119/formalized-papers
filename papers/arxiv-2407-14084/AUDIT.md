# Verification and fidelity record

The target is [arXiv:2407.14084v1](https://arxiv.org/pdf/2407.14084v1). The [ledger](coverage.json) records its checksum, all inventoried assertions and the separate open research direction in §3. The source has five pages and no appendices.

On December 6, 2026, the modules compiled with Lean 4.28.0 for x86-64 Windows, upstream commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`. The five modules in portfolio checkpoint `cd2a1e4` use the bundled standard library. Finite cardinality calculations additionally use Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The repository checkpoint and clean-checkout verification are tracked centrally in [STATUS.md](../../STATUS.md) and [NEXT.md](../../NEXT.md).

### Axiom inspection

The implementing agents built the listed modules and inspected compiled declarations with `#print axioms`. No inspected declaration required an axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.

| Transitive axioms | Declarations in namespace `Rainbow` |
| --- | --- |
| None | `Color`, `Graph`, `Ordered`, `Source`, `endpoints`, `Target`, `vertices`, `IsRainbow`, `ordered_isRainbow`, `resample_anchor`, `sampledSource`, `sampledSource_coordinates`, `printedOrder_impossible`, `Example.Vertex` |
| `propext` | `Example.triangleColor`, `Example.triangle`, `threeVertex_counterexample` |
| All three standard axioms | `encode`, `color_identifies_branch`, `encode_injective`, `key_injection`, `exists_unique_orientation` |

Among the auxiliary declarations in `Rainbow.Counting`, the compiled proof dependencies for `factorSource`, both source round trips, `factor_injection`, `sum_sq_le_length_mul` and `weighted_edge_bound` contain the three standard axioms. The other advertised factor and weight declarations use none.

For the Mathlib modules, `UnorderedTriangles` has no transitive axioms. `edgeEnds`, `edgeEnds_spec` and `edgeEnds_ne` use only `Classical.choice`. The rooted cardinality equivalence, its two cardinality theorems, the local counts and bound, and the four incidence sum theorems use the three standard axioms. The general weighted incidence identity counts both orientations of each unordered edge once. A separate kernel-checked proof recovers its two sides from a neighbor and its starting vertex. Reviewers checked that the finite graph counts come from the actual edge and triangle types.

### Semantic review

Two Codex agents worked separately on the code and its review. They examined elaborated types with universe levels and implicit arguments displayed. For the graph and tuple types they inspected the fields and definition bodies. For the encoder they checked the order and image of each branch against Figures 3–5. The root can be any vertex, symmetry holds for absent and present edges, loops are absent, and the same red edge in either orientation yields the same unordered pair. No finite enumeration, probabilistic assumption, or specially chosen graph enters Lemma 2.1. The finite graphs used in the paper are instances of this unrestricted lemma.

The review of §2.1 used an unordered triangle whose three edge colors are pairwise distinct before any vertex labels are chosen. The unique ordering theorem supplies the labels used in sampling. For §2.2 the reviewers checked the deterministic sample support and the [source correction](ERRATA.md). The distribution and entropy identities require further work. Individual review statuses are in the ledger. There has been no independent human or author review.

The production command `lake build +Rainbow.MainBound` completed with 994 Lake jobs. `#check @Rainbow.Counting.rainbow_triangle_bound` quantifies over an arbitrary vertex type and graph with finite red, green and blue edge classes. Its conclusion is the square of the cardinality of the unordered triangle type bounded by twice the product of the cardinalities of the three unordered edge types. The finite-vertex specialization and the theorem over arbitrary vertex types both depend on the three permitted axioms. In the support module, `vertexSupport` and `supportGraph` have no axiom dependencies. The advertised finiteness, equivalence and bound-transport results use the same three standard axioms.
