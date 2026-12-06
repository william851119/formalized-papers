# Source and verification record

The reference is arXiv:2612.02415v1, submitted on December 1, 2026. The pinned PDF has 21 pages. The mathematical text ends on page 19. `main.tex` uses the same running theorem, lemma, proposition and definition numbering as the PDF. The ledger maps both source locations to specific proof obligations. [Versioned PDF](https://arxiv.org/pdf/2612.02415v1) · [Source archive](https://arxiv.org/src/2612.02415v1) · [Claim ledger](coverage.json)

| File | SHA-256 |
| --- | --- |
| Versioned PDF | `cd82ec028886d1d89fec4d5a6b2a0dac4ac737774bc4b49d5181d2292dd8c9b2` |
| Source archive | `87a0f4f45a4aba0b2c937b462eb25041ad5c2416e684e5083205024e6e032388` |
| Archive member `main.tex` | `2f696b930cbc4fedbb671eeef449b56bb1f324aa68f23a73baebf24f00c9f38c` |

## Mathematical scope

The first conclusion of Theorem 1.1 holds for weak Nikodym sets over all prime powers. The second constructs true Nikodym sets for all sufficiently large primes once $d$ and $\varepsilon$ are fixed. The construction gives a Cartesian product of distinguished points in an induced matching. Its complement gives the claimed true set when $d\ge2$. The one-dimensional matching assertion in Theorem 1.3 has its own one-point proof. [Source, pp. 2–3](https://arxiv.org/pdf/2612.02415v1#page=2)

The upper bound in §2 inducts on the dimension of an irreducible variety over the algebraic closure. Matched lines must be contained in the variety as algebraic lines. The parameter count uses an affine Hilbert function and local Hilbert–Samuel functions, simultaneous interpolation on the rational grid, the tangent cone, a finite-degree estimate due to Sombra and a weighted count of standard monomials. The sparse case uses the product of all rational line equations in a coordinate plane. For the dense case a positive multiplicity is chosen before applying Bézout to the next cut. [Source, §§2.1–2.4](https://arxiv.org/pdf/2612.02415v1#page=3)

The lower bound in §3 uses traces, norms and boxes in a fixed totally real multiquadratic order. Bounds on every conjugate let a finite-field incidence lift to an equality in the order. For higher dimensions the first differing mixed-radix digit would have a nonzero square of integral trace strictly less than one. Counting the trace-level sets gives the fixed-order exponent. A finite family of radicand tuples then supplies an order at every sufficiently large prime. Section 3.4 exhibits polynomials that vanish on the completed lines of this construction. [Source, §§3.1–3.4](https://arxiv.org/pdf/2612.02415v1#page=10)

The source notes document the prime-field wording in Theorem 1.2, the degree inequality inside the proof of Lemma 2.5 and the diagonal residue in the proof of Lemma 2.6. The jet interpolation claim has a direct repair that preserves its degree bound. For Lemma 2.2 the quotient in the displayed degree estimate presupposes a nonempty matching. Clearing the denominator gives an equivalent estimate in that regime and accommodates the empty matching with the constant polynomial one. [Source notes](ERRATA.md)

## Provenance and review

The historical comparison in §3.1 gives an ordinary matching of size at least a positive constant times $q^{5/4}$ for every sufficiently large prime. The package verifies the needed integer square-difference-free sets through Krachun’s ranked-block construction, including the finite block certificate. The separately cited power-saving upper bound on such sets explains a limitation of this comparison. [Integer comparison](Nikodym/IntegerComparison.lean) · [Ranked-block source, §§1–2](https://arxiv.org/abs/2608.01325v1)

The authors identify a prior Opus-produced Lean formalization of Theorem 1.1 in their AI disclosure. Palomar records it as `PALOMAR-2026-09-06-000002`, version 1. The portfolio catalogue records its Apache-2.0 repository and commit `0cd3550000630f4653fac67db43c2d264a0ca426`. The proofs in this local package are developed from the pinned paper and ordinary Mathlib. Coverage requires successful local verification and comparison to the paper. [Authors’ disclosure, p. 3](https://arxiv.org/pdf/2612.02415v1#page=3) · [Registration](https://palomar-registry.org/entry?id=PALOMAR-2026-09-06-000002&version=1) · [Registered source revision](https://github.com/ShengtongZhang-alt/Nikodym/tree/0cd3550000630f4653fac67db43c2d264a0ca426)

The local package pins Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Independent Codex agents compared the elaborated prime-field construction with §§3.2–3.3, including the split-prime family, both fixed-order exponents and the strong Nikodym predicate. The unconditional Theorem 1.3 and the constructive half of Theorem 1.1 use only `propext`, `Classical.choice` and `Quot.sound`. [Theorem 1.3 and prime-field construction](Nikodym/LowerConstruction.lean) · [Planar specialization and Fact 3](Nikodym/PlaneCorollaries.lean)

The same review checked the full-grid jet correction, its degree reduction, the line-multiplicity criterion, and normalized Hilbert-function growth in §2.4. Lemma 2.7 derives a component of the requisite dimension in the actual tangent cone by Krull’s height theorem. The tangent-cone dimension is exact, and equality in the local jet bound holds at regular points. Lemma 2.8 establishes Sombra’s all-degree estimate by projection and a Veronese embedding. Both estimates feed the dense branch of the unconditional cutting-polynomial lemma. [Tangent cone](Nikodym/TangentExact.lean) · [Regular points](Nikodym/RegularPoint.lean) · [Sombra’s bound](Nikodym/Sombra.lean) · [Cutting polynomial](Nikodym/CuttingPolynomial.lean)

Independent reviewers also checked dimension induction and the combined main theorem against the pinned text, including the arbitrary finite-field quantifier for weak sets and the large-prime quantifier for the strong construction. The compiled combined statement and the sharp-exponent corollaries have the same three standard axioms. The proof of Lemma 2.6 uses the corrected interpolation identity recorded in the source notes. The false printed intermediate claim has its own checked refutation. Human and author review are outstanding. [Combined theorem](Nikodym/MainTheorem.lean) · [Asymptotic corollaries](Nikodym/SharpExponent.lean) · [Claim-by-claim record](coverage.json) · [Source notes](ERRATA.md)

## Reproduced verification

On 6 December 2026 a clean checkout built the paper modules from source at `9eff1fe`, using the locked third-party dependencies. The checkout then advanced to `910930b`, which contains the same Lean sources and emits a separate kernel replay command for each module. Running the verifier at that revision rebuilt the declared targets, checked the transitive axioms of all 168 listed declarations and all local helpers, checked the type of the refutation, and replayed all 107 modules with the Lean 4.28.0 kernel. The 48 ledger entries comprise 47 reviewed results or definitions, including the corrected selector, and one refutation. [Tested revision](https://github.com/william851119/formalized-papers/commit/910930baa4fc2b272dc55c2c15a60ab0a0c1949b) · [Dependency lock](lake-manifest.json)

```sh
python scripts/verify.py arxiv-2612-02415
python scripts/test_verifier.py arxiv-2612-02415
```

The verifier fixtures accepted a proof using `propext` and rejected an admitted proof, a transitive unsupported axiom, an incorrectly typed refutation, and a claim with a missing correction.
