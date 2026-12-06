# Ting-Wei Chao’s papers in Lean 4

This collection tracks published papers and public research preprints by Ting-Wei Chao and coauthors. Each active package specifies the source version, the Lean statements corresponding to it and the results checked so far. Bibliographic coverage is provisional. [Paper catalogue](catalogue.json) · [Work queue](STATUS.md) · [Resume instructions](NEXT.md)

For the rainbow-triangle paper, start with `Rainbow.Entropy.rainbow_triangle_bound_by_entropy`, the source proof that $T^2 \le 2RGB$. The package guide maps each step to Lean, and the errata file gives the page-2 coordinate correction. [Theorem 1.1](papers/arxiv-2407-14084/Rainbow/Entropy/SourceProof.lean) · [Package guide](papers/arxiv-2407-14084/README.md) · [Errata](papers/arxiv-2407-14084/ERRATA.md)

<!-- coverage:start -->

| Paper | Formalization | Coverage |
| --- | --- | --- |
| [When Joints Meet Extremal Graph Theory: Hypergraph Joints](https://doi.org/10.1007/s00454-026-00874-2) | — | Queued |
| [When entropy meets Turán: new proofs and hypergraph Turán results](https://doi.org/10.1112/jlms.70473) | — | Queued |
| [Even-degeneracy of a random graph](https://doi.org/10.1002/rsa.70064) | — | Queued |
| [Finite field Nikodym problem for spread line sets](https://arxiv.org/abs/2601.20851v2) | — | Queued |
| [Uniform Set Systems with Uniform Witnesses](https://arxiv.org/abs/2602.17459v2) | — | Queued |
| [Vertex-minor universality of a random graph](https://arxiv.org/abs/2603.13600v3) | — | Queued |
| [A dichotomy for hypergraph Zarankiewicz problems on axis-parallel boxes](https://arxiv.org/abs/2604.20815v1) | — | Queued |
| [Asymptotically sharp bounds for affine subspace statistics in F₂ⁿ](https://arxiv.org/abs/2607.25920v1) | [External formal-papers-2026 (unaudited)](https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920) | Queued |
| [Asymptotics of the Brown–Erdős–Sós problem at integer exponents](https://arxiv.org/abs/2609.38115v1) | — | Queued |
| [On Colorful Kruskal–Katona Theorems](https://arxiv.org/abs/2610.02165v1) | — | Queued |
| [A nearly tight bound on the probability G(n,p) is even-degenerate](https://arxiv.org/abs/2611.03444v1) | — | Queued |
| [The Nikodym Set problem over finite fields](https://arxiv.org/abs/2612.02415v1) | [External Nikodym (unaudited)](https://github.com/ShengtongZhang-alt/Nikodym/tree/0cd3550000630f4653fac67db43c2d264a0ca426) | Queued |
| [Uniform set systems with small VC-dimension](https://doi.org/10.1093/imrn/rnaf269) | — | Queued |
| [The Oddtown problem modulo a composite number](https://arxiv.org/abs/2509.00586v2) | — | Queued |
| [Edge inducibility via local directed graphs](https://arxiv.org/abs/2509.24064v1) | — | Queued |
| [Kruskal–Katona-Type Problems via the Entropy Method](https://doi.org/10.1016/j.jctb.2024.08.003) | — | Queued |
| [A Purely Entropic Approach to the Rainbow Triangle Problem](https://arxiv.org/abs/2407.14084v1) | [Lean package](papers/arxiv-2407-14084/) | 24/25 verified as written, 24 fidelity-reviewed. 1 documented correction with checked refutation. Full claim inventory |
| [Empty red-red-blue triangles](https://arxiv.org/abs/2409.17078v3) | — | Queued |
| [Many cliques with small degree powers](https://arxiv.org/abs/2410.04744v2) | — | Queued |
| [Tight Bound and Structural Theorem for Joints](https://arxiv.org/abs/2307.15380v3) | — | Queued |
| [On convex holes in d-dimensional point sets](https://doi.org/10.1017/s0963548321000195) | — | Queued |
| [Empty axis-parallel boxes](https://doi.org/10.1093/imrn/rnab123) | — | Queued |
| [Digital almost nets](https://doi.org/10.37236/10791) | — | Queued |
| [A simple proof of the Gan-Loh-Sudakov conjecture](https://doi.org/10.37236/10972) | — | Queued |
| [Sharp density bounds on the finite field Kakeya problem](https://doi.org/10.19086/da.30707) | [External kakeya-finite-lean (unaudited)](https://github.com/yooeonwoo/kakeya-finite-lean/tree/98c3dce17c900edea26a1c29c7747f7aad519b00) | Queued |
| [1/k-Eulerian Polynomials and k-Inversion Sequences](https://doi.org/10.37236/8466) | — | Queued |
| [Several improved asymptotic normality criteria and their applications to graph polynomials](https://doi.org/10.1016/j.disc.2022.113303) | — | Queued |

<!-- coverage:end -->

## Reproduce the checks

Install Python 3.11 or later, Git and Lean's toolchain manager Elan. Run these commands from the repository root. Each Lake package supplies its own exact compiler pin and dependency lockfile.

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/verify.py --fetch-cache
python scripts/test_verifier.py arxiv-2407-14084
```

The verifier checks the declared subset. A paper's ledger also retains unproved claims, source discrepancies and the status of statement review. The permitted transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

New original code is licensed under [Apache-2.0](LICENSE). Paper authorship and Lean implementation credits are recorded separately. [Attribution](ATTRIBUTION.md)
