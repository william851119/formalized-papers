# Ting-Wei Chao’s papers in Lean 4

This collection tracks published papers and public research preprints by Ting-Wei Chao and coauthors. Most of our Lean formalizations follow the arXiv versions of the papers.

**Done** means this collection has formalized the main theorem and the paper's proof strategy. All other papers are **Queued**.

For corrections to a paper and their effect on the proofs, check `ERRATA.md` in its Lean package.

<!-- coverage:start -->

| Paper | Our formalization | External formalizations | Coverage |
| --- | --- | --- | --- |
| [When Joints Meet Extremal Graph Theory: Hypergraph Joints](https://arxiv.org/abs/2410.06498v1) | [Lean package](papers/arxiv-2410-06498/) | — | Done · Some boundary cases require correction. The main theorems hold as stated. [Errata](papers/arxiv-2410-06498/ERRATA.md) |
| [When entropy meets Turán: new proofs and hypergraph Turán results](https://arxiv.org/abs/2412.08075v3) | [Lean package](papers/arxiv-2412-08075/) | — | Done |
| [Even-degeneracy of a random graph](https://arxiv.org/abs/2506.01021v2) | [Lean package](papers/arxiv-2506-01021/) | — | Done |
| [Finite field Nikodym problem for spread line sets](https://arxiv.org/abs/2601.20851v2) | [Lean package](papers/arxiv-2601-20851/) | [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/7e5c5c525a8585a53714dc1ad2841354f7368218/proofs/arxiv-2601.20851.lean)<br>[External audit of the spread-line Nikodym conjecture](papers/arxiv-2601-20851/EXTERNAL_AUDIT.md) | Done |
| [Uniform Set Systems with Uniform Witnesses](https://arxiv.org/abs/2602.17459v2) | [Lean package](papers/arxiv-2602-17459/) | — | Done · Theorem 1.5 requires $n \ge d+3$. In Claim 2.12, count only fiber members outside the comparison star. [Errata](papers/arxiv-2602-17459/ERRATA.md) |
| [Vertex-minor universality of a random graph](https://arxiv.org/abs/2603.13600v3) | [Lean package](papers/arxiv-2603-13600/) | — | Done · The bound in Theorem 2.2 applies to positive rank. [Errata](papers/arxiv-2603-13600/ERRATA.md) |
| [A dichotomy for hypergraph Zarankiewicz problems on axis-parallel boxes](https://arxiv.org/abs/2604.20815v1) | [Lean package](papers/arxiv-2604-20815/) | — | Done · In the 2-coherent case, the construction works for all $n \ge n_0(t)$. [Errata](papers/arxiv-2604-20815/ERRATA.md) |
| [Asymptotically sharp bounds for affine subspace statistics in F₂ⁿ](https://arxiv.org/abs/2607.25920v1) | [Lean package](papers/arxiv-2607-25920/) | [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.25920)<br>[Independent audit of the Google DeepMind affine-flat formalization](papers/arxiv-2607-25920/EXTERNAL_AUDIT.md) | Done |
| [Asymptotics of the Brown–Erdős–Sós problem at integer exponents](https://arxiv.org/abs/2609.38115v1) | [Lean package](papers/arxiv-2609-38115/) | — | Done |
| [On Colorful Kruskal–Katona Theorems](https://arxiv.org/abs/2610.02165v1) | [Lean package](papers/arxiv-2610-02165/) | — | Done · Proposition 6.16 needs an extra term for the total variation distance between the laws of B and B′. The main theorems hold as stated. [Errata](papers/arxiv-2610-02165/ERRATA.md) |
| [A nearly tight bound on the probability G(n,p) is even-degenerate](https://arxiv.org/abs/2611.03444v1) | [Lean package](papers/arxiv-2611-03444/) | — | Done |
| [The Nikodym Set problem over finite fields](https://arxiv.org/abs/2612.02415v1) | [Lean package](papers/arxiv-2612-02415/) | [Nikodym](https://github.com/ShengtongZhang-alt/Nikodym/tree/0cd3550000630f4653fac67db43c2d264a0ca426)<br>[External proof audit for *The Nikodym Set problem over finite fields*](papers/arxiv-2612-02415/EXTERNAL_AUDIT.md) | Done |
| [Uniform set systems with small VC-dimension](https://arxiv.org/abs/2501.13850v2) | [Lean package](papers/arxiv-2501-13850/) | — | Done |
| [The Oddtown problem modulo a composite number](https://arxiv.org/abs/2509.00586v2) | [Lean package](papers/arxiv-2509-00586/) | — | Done |
| [Edge inducibility via local directed graphs](https://arxiv.org/abs/2509.24064v1) | [Lean package](papers/arxiv-2509-24064/) | — | Done · Lemma 4.10 requires compatible signs in the blowup. The bound in Theorem 1.5 applies for k ≥ 2. [Errata](papers/arxiv-2509-24064/ERRATA.md) |
| [Kruskal–Katona-Type Problems via the Entropy Method](https://arxiv.org/abs/2307.15379v3) | [Lean package](papers/arxiv-2307-15379/) | — | Done · Theorem 4.4 requires a nonempty family. [Errata](papers/arxiv-2307-15379/ERRATA.md) |
| [A Purely Entropic Approach to the Rainbow Triangle Problem](https://arxiv.org/abs/2407.14084v1) | [Lean package](papers/arxiv-2407-14084/) | — | Done |
| [Empty red-red-blue triangles](https://arxiv.org/abs/2409.17078v3) | [Lean package](papers/arxiv-2409-17078/) | — | Done |
| [Many cliques with small degree powers](https://arxiv.org/abs/2410.04744v2) | [Lean package](papers/arxiv-2410-04744/) | — | Done · Theorem 10(ii) is sharp whenever its real maximizer $u$ is an integer. For nonintegral $u$, the best possible coefficient can be smaller. [Errata](papers/arxiv-2410-04744/ERRATA.md) |
| [Tight Bound and Structural Theorem for Joints](https://arxiv.org/abs/2307.15380v3) | [Lean package](papers/arxiv-2307-15380/) | — | Done · Some corrections are needed. The main theorems hold in their intended ranges. [Errata](papers/arxiv-2307-15380/ERRATA.md) |
| [On convex holes in d-dimensional point sets](https://arxiv.org/abs/2007.08972v2) | [Lean package](papers/arxiv-2007-08972/) | — | Done |
| [Empty axis-parallel boxes](https://arxiv.org/abs/2009.05820v3) | [Lean package](papers/arxiv-2009-05820/) | — | Done · Proposition 8 holds for $d \ge 2$. [Errata](papers/arxiv-2009-05820/ERRATA.md) |
| [Digital almost nets](https://arxiv.org/abs/2102.12872v3) | [Lean package](papers/arxiv-2102-12872/) | — | Done · Theorem 1 holds as stated, using a separate proof for $n<2dt$. Theorem 2 is proved for $n\ge d$, with $\varepsilon<1/4$ for its first lower bound. [Errata](papers/arxiv-2102-12872/ERRATA.md) |
| [A simple proof of the Gan-Loh-Sudakov conjecture](https://arxiv.org/abs/2201.05181v2) | [Lean package](papers/arxiv-2201-05181/) | — | Done |
| [Sharp density bounds on the finite field Kakeya problem](https://arxiv.org/abs/2108.00074v2) | [Lean package](papers/arxiv-2108-00074/) | [kakeya-finite-lean](https://github.com/yooeonwoo/kakeya-finite-lean/tree/98c3dce17c900edea26a1c29c7747f7aad519b00)<br>[External audit of the finite-field Kakeya bound](papers/arxiv-2108-00074/EXTERNAL_AUDIT.md) | Done |
| [1/k-Eulerian Polynomials and k-Inversion Sequences](https://doi.org/10.37236/8466) | [Lean package](papers/ejc-2019-k-inversion-sequences/) | — | Done · Theorem 14 uses the corrected ascent-plateau index range. [Errata](papers/ejc-2019-k-inversion-sequences/ERRATA.md) |
| [Several improved asymptotic normality criteria and their applications to graph polynomials](https://doi.org/10.1016/j.disc.2022.113303) | [Lean package](papers/dm-2023-graph-polynomial-normality/) | — | Done · The maximum-degree criterion stated on p. 5 fails. Corollary 4.1 requires eventually at least two vertices, and the tree corollaries assume growing order. [Errata](papers/dm-2023-graph-polynomial-normality/ERRATA.md) |

<!-- coverage:end -->

## Reproduce the checks

Install Python 3.11 or later, Git and Lean's toolchain manager Elan. Run these commands from the repository root. Each Lake package supplies its own exact compiler pin and dependency lockfile.

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/verify.py --fetch-cache
python scripts/test_verifier.py arxiv-2407-14084
```

The verifier checks the declared subset. A paper's ledger also retains unproved claims, source discrepancies and the status of statement review. The permitted transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

Original Lean source in the paper packages and their cross-paper comparisons is copyright 2026 Ting-Wei Chao and licensed under Creative Commons Attribution–NonCommercial–ShareAlike 4.0 International (`CC-BY-NC-SA-4.0`). Repository tooling uses Apache-2.0. The package guides and attribution record credit paper authors and identify the licenses of external implementations and dependencies. [Lean code license](papers/LICENSE) · [Tooling license](LICENSE) · [Attribution](ATTRIBUTION.md)
