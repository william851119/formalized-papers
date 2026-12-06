# The Nikodym Set problem over finite fields

Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu and Shengtong Zhang study how many points a Nikodym set in $\mathbb F_q^d$ can omit. A Nikodym set contains a punctured line through every ambient point. The weak version requires such a line only through each omitted point. [Paper, §1](https://arxiv.org/pdf/2612.02415v1#page=1)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

Theorem 1.1 gives an upper bound $C_d q^{d-2^{1-d}}$ on the number of points omitted by any weak Nikodym set over any finite field, for each fixed $d\ge2$. In the other direction, for every $\varepsilon>0$ and all sufficiently large prime $q$, some true Nikodym set omits at least $q^{d-2^{1-d}-\varepsilon}$ points. The proof bounds induced point–line matchings by cutting algebraic varieties, then constructs product matchings by reducing a multiquadratic order modulo a prime. [Paper, Theorems 1.1–1.3](https://arxiv.org/pdf/2612.02415v1#page=2)

The main Lean statement is `Nikodym.finite_field_nikodym`. Its upper bound uses Hilbert functions, local jets and induction through the irreducible components of successive polynomial cuts. Its construction uses integral multiquadratic orders, trace level sets and mixed-radix digits. The package also proves the sharp prime-field deficit exponent and weak-set density limit. [Theorem 1.1](Nikodym/MainTheorem.lean) · [Upper-bound induction](Nikodym/VarietyInduction.lean) · [Matching construction](Nikodym/LowerConstruction.lean) · [Asymptotic corollaries](Nikodym/SharpExponent.lean) · [Claim ledger](coverage.json)

The authors cite a separate registered Lean proof of their main theorem. This package is an independent implementation from the versioned paper. It pins Lean 4.28.0 and Mathlib in the Lake manifest. [Registered proof](https://palomar-registry.org/entry?id=PALOMAR-2026-09-06-000002&version=1) · [Source and verification record](AUDIT.md) · [Source notes](ERRATA.md) · [Lake manifest](lake-manifest.json)

From the repository root, run the verifier to build the package, replay its modules and audit the transitive axioms. Add `--inspect` to see the elaborated declarations.

```sh
python scripts/verify.py arxiv-2612-02415 --fetch-cache
```
