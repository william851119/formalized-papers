# Audit of the spread-line Nikodym theorem

The formalization follows all eight pages of Chao and Yu, arXiv:2601.20851v2, January 29, 2026. The ledger records the PDF checksum and the assumptions, dependencies and declarations for each claim. [Source](https://arxiv.org/abs/2601.20851v2) · [Proof index](README.md) · [Ledger](coverage.json)

## Scope of the theorem

In every positive dimension the finite field, its extension and the associated witness lines are chosen after the dimension-only constant. A witness line contains its assigned missing point and meets the set at its other $q-1$ points. The section hypothesis requires distinct intersection points and the jet-vanishing criterion of Definition 3.1. The formal proof gives the constant $2d$, handles empty witness families, and treats dimension one separately. The introduction’s planar bound also has an independent proof with no spreadness hypothesis. [Main theorem](Spread/MainTheorem.lean) · [Weak Nikodym sets](Spread/WeakNikodym.lean) · [Planar estimate](Spread/SmallDimension.lean)

In §3 the jet matrix has polynomial entries. Full-rank minors certify spread configurations over extensions, and countably many open conditions describe the very general locus. Hyperplane intersections are rational on the transverse chart. Lean clears their denominators and constructs a further field extension with algebraically independent parameters to obtain one spread hyperplane avoiding every base-field point. The paper allows a further extension to choose such a hyperplane. [Jet minors](Spread/Minors.lean) · [Open conditions](Spread/HyperplaneLocus.lean) · [Avoiding hyperplane](Spread/GenericExtension.lean)

Section 4 uses a change of affine coordinates, the root count on horizontal Hasse derivatives, and repeated division by the hyperplane equation. This forces vanishing on the test space. The codimension proof counts low and high jets at each marked point, computes the volumes of the printed regions, and passes to the degree limit followed by the limit in $\varepsilon$. The moment inequality counts the incidences of the actual marked lines. Jensen’s and Bernoulli’s inequalities then give Theorem 4.1, which applies to the $q-1$ punctured points of each associated line. [Vanishing](Spread/Vanishing.lean) · [Rank estimates](Spread/ClaimEstimates.lean) · [Closed polytope faces](Spread/PolytopeFaces.lean) · [Incidences](Spread/NormalizedBound.lean) · [Geometric bound](Spread/GeometryBound.lean)

## Corrections and later work

The abstract’s exponent contradicts a spread family of vertical witnesses in dimension three. Section 4 also needs two elementary corrections in its final argument. Each has a Lean refutation and a checked replacement. Theorem 1.2 is proved with the exponent printed in the body. [Counterexample to the abstract](Spread/AbstractExponent.lean) · [Analytic corrections](Spread/IncidenceErrata.lean) · [Errata and fixes](ERRATA.md)

Conjecture 1.1 asks for the bound for all weak sets. The later prime-field construction refutes this conjecture in every dimension at least three. A separate Lean package translates the two papers’ definitions and applies the independently formalized construction. [Later paper](https://arxiv.org/abs/2612.02415v1) · [Cross-paper proof](../../comparisons/nikodym/README.md)

An earlier formal statement of Conjecture 1.1 was submitted by AkiRA-COM-FP. Alireza Karimi’s subsequent dimension-three refutation credits Shengtong Zhang’s construction. Those external Lean files carry their existing license. This portfolio independently implements the mathematical arguments and uses its own Kakeya and Nikodym packages. [Formal statement](https://github.com/lefttosolve2/open-math-agents/pull/65025) · [Refutation by alireza-karimi](https://github.com/lefttosolve2/open-math-agents/blob/7e5c5c525a8585a53714dc1ad2841354f7368218/proofs/arxiv-2601.20851.lean) · [Zhang’s cited revision](https://github.com/shengtongz/Nikodym/tree/38d16dcdbaef04f6f85e5dee92905b7db2eba930) · [Original portfolio code license](../LICENSE)

## Review

Independent Codex agents compared the definitions, theorem quantifiers, constructions, jets, volumes, incidence counts and counterexamples against the versioned source. The inventory covers 33 reviewed formalizations and three refuted printed statements, together with the separately recorded conjecture and question. Human and author review remain open. [Individual reviews](coverage.json)

## Reproduced verification

On December 6, 2026, a clean checkout at `ea006c0` rebuilt the package with Lean 4.28.0 and the committed Lake lockfile. The verifier audited 117 distinct ledger declarations and their transitive axioms, checked the three refutations against their propositions, and kernel-replayed all 40 modules. The Kakeya dependency came from its pinned public Git revision. [Tested source](https://github.com/william851119/formalized-papers/commit/ea006c081d964d3cf9bfb354d935222470806523) · [Dependency lock](lake-manifest.json)

```sh
python scripts/verify.py arxiv-2601-20851 --fetch-cache
```

An independent build of the cross-paper comparison used the same published Kakeya pin and the two local paper packages. Its four declarations passed the axiom audit and its comparison module passed kernel replay. [Comparison and reproduction commands](../../comparisons/nikodym/README.md)
