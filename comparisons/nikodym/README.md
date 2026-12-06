# The unrestricted weak Nikodym conjecture over prime fields

Conjecture 1.1 of Chao and Yu asks whether every weak Nikodym set in dimension $d\ge3$ has at most $C_d q^{d-1/d}$ missing points. The later construction by Chao, Hunter, Pohoata, Yu and Zhang gives a counterexample for every such dimension and every proposed constant, over **all sufficiently large prime fields**. The examples are strong Nikodym sets. This comparison concerns the unrestricted conjecture. Theorem 1.2 of the earlier paper assumes that the associated lines are algebraically spread. [Conjecture 1.1 and Theorem 1.2, p. 2](https://arxiv.org/pdf/2601.20851v2#page=2) · [Later Theorem 1.1, p. 2](https://arxiv.org/pdf/2612.02415v1#page=2)

The first package uses a finite set of points and parameterized lines. The second uses sets and geometric lines presented as ranges. Lean proves that both strong definitions and both weak definitions agree, transporting each witness along its parameterization. [Strong definitions](Comparison.lean#L34) · [Weak definitions](Comparison.lean#L38)

For $d\ge3$, the inequality $d<2^{d-1}$ gives $2^{1-d}<1/d$. Taking $\varepsilon=(1/d-2^{1-d})/2$, the later construction leaves at least $q^{d-2^{1-d}-\varepsilon}$ points missing. The ratio of this bound to $q^{d-1/d}$ grows as $q^\varepsilon$. Lean then specializes the original conjecture to a prime field above the threshold. [Prime counterexamples](Comparison.lean#L51) · [Refutation of the original Lean proposition](Comparison.lean#L89) · [Original proposition](../../papers/arxiv-2601-20851/Spread/Conjecture.lean#L7) · [Prime-field construction](../../papers/arxiv-2612-02415/Nikodym/LowerConstruction.lean#L80)

Run these commands from this directory.

```sh
lake build
lake env lean Audit.lean
```

The audit checks the type of the refutation, its transitive axioms, and kernel replay of the comparison module. The two local paper packages share the same Lean and Mathlib pins. [Audit](Audit.lean) · [Dependency lock](lake-manifest.json)

Copyright (c) 2026 Ting-Wei Chao. The original comparison code is licensed under CC-BY-NC-SA-4.0. [License](../../papers/LICENSE)
