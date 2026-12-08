# Audit of Digital almost nets

A December 8, 2026 Git comparison confirmed that the current Lean sources, compiler pin, Lake configuration, dependency lock and claim ledger match revision `b3422246577c97160d061db81d88cdf67474450d`. At that revision the Linux proof job passed the build, transitive axiom audit and kernel replay. This check includes the updated proofs in `Sampling.lean` and `TruncatedTypes.lean`. [Verified revision](https://github.com/william851119/formalized-papers/commit/b3422246577c97160d061db81d88cdf67474450d) · [Linux verification](https://github.com/william851119/formalized-papers/actions/runs/48001366414)

Boris Bukh and Ting-Wei Chao prove an existence theorem for digital almost nets and lower bounds on their multiplicity. The versioned arXiv text and the journal article use different numbers for their intermediate results. The proof index maps both editions to Lean declarations. The ledger identifies the exact PDFs by SHA-256. [arXiv v3](https://arxiv.org/abs/2102.12872v3) · [Journal](https://doi.org/10.37236/10791) · [Proof index](README.md) · [Ledger](coverage.json)

## Construction in Theorem 1

The Lean conclusion gives a finite set with exactly the required cardinality, bounded occupancy in every basic box of the specified volume, and exact occupancy at a coarser level for that same set. The proof counts monic irreducibles of the chosen degree by Möbius inversion. It uses their residues to construct the coordinate maps, applies the polynomial Chinese remainder theorem to count points, and groups the resulting targets by truncated polynomial data. The sampling argument proves its binomial law and tail estimates before breaking ties among repeated points inside grid cells. The choice of multiplicity in the arbitrary-size assertion precedes the choice of level. [Polynomial counts](AlmostNets/PolynomialCount.lean) · [Target construction](AlmostNets/PolynomialTargets.lean) · [Sampling](AlmostNets/HighSampling.lean) · [Theorem 1](AlmostNets/TheoremOne.lean)

At small levels the block-hit probability differs from the printed one. The subsequent assertion that each block itself has the specified exact multiplicity also requires a lower bound on the level. We prove the construction for those levels by independent sampling on a finite grid. This gives the stated bound on the error and the exact-net conclusion throughout the range of Theorem 1. [Actual block probabilities](AlmostNets/BlockRange.lean) · [Small-level construction](AlmostNets/SmallSampling.lean) · [Errata](ERRATA.md)

## Rank argument in Theorem 2

The paper restricts a net to a test slab, indexes rows by subsets of coordinates, and evaluates digit characters on the selected points. Their Gram matrix has unit diagonal. Cancellation of roots of unity controls each off-diagonal entry. The Lean proof derives the perturbed-identity rank estimate from entrywise powers, the trace estimate and the number of monomials in a matrix factorization. It also checks the rank comparison for the real part of a complex matrix. The final estimates include the integer rounding in the subset parameter and both asymptotic conclusions. [Digit characters](AlmostNets/Character.lean) · [Gram matrix](AlmostNets/Gram.lean) · [Rank proof](AlmostNets/Perturbed.lean) · [Realification](AlmostNets/Realification.lean) · [Theorem 2](AlmostNets/TheoremTwo.lean)

Both editions omit a level hypothesis required for the first bound. A level-one diagonal net gives counterexamples at arbitrarily large dimension. There is a separate failure of the uniform first bound as the error tends to one, even when the level equals the dimension. The proof index states the repaired hypotheses separately for each conclusion. The polynomial-error corollary allows every eventually positive error below one, and the exponential corollary includes exact nets. [Level counterexample](AlmostNets/LowerErratum.lean) · [Large-error counterexample](AlmostNets/LargeError.lean) · [Corrections](ERRATA.md)

## Arbitrary axis-parallel boxes

The one-sided observation on page 3 concerns boxes with arbitrary real endpoints. Lean constructs a finite union of translates of a scaled almost net and computes the multiplicity from the cardinality of the entire union. For each fixed base, dimension and positive tolerance, a single multiplicity works at every level. Each open box of the prescribed volume contains at least the stated fraction of that multiplicity. The dimension dependence of this construction is larger than the bound for basic boxes in Theorem 1. The paper poses the two-sided arbitrary-box result with comparable parameters as an open problem. [Inner grid](AlmostNets/InnerMesh.lean) · [Translated sets and normalization](AlmostNets/ArbitraryBoxes.lean) · [Question in the source](https://arxiv.org/pdf/2102.12872v3#page=3)

## Sources for the independent proofs

The paper cites Alon and Spencer for concentration and Alon for the perturbed-identity rank bound. This package proves the forms used in the argument directly. The earlier box construction and the application to convex holes have separate source articles. [Alon and Spencer, fourth edition](https://www.wiley.com/en-gb/the-probabilistic-method-4th-edition-p-9781119061953) · [Alon's rank theorem](https://doi.org/10.1017/S0963548307008917) · [Empty axis-parallel boxes](https://arxiv.org/abs/2009.05820v3) · [On convex holes in d-dimensional point sets](https://arxiv.org/abs/2007.08972v2)

## Verification

The package pins Lean 4.28.0 and Mathlib at revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The portfolio verifier checks the transitive axioms of the ledger declarations, the types of the refutations, and replays every production module using Lean's kernel. Source-fidelity reviews are by Codex agents. Human and author review remain open. [Dependency lock](lake-manifest.json) · [Source reviews](coverage.json)

```sh
python scripts/verify.py arxiv-2102-12872 --fetch-cache
```

On December 6, 2026, the clean checkout rebuilt the paper with its pinned dependencies. At revision `61c81d5`, the package verifier checked 122 distinct declarations and their transitive axioms, verified the four counterexamples against the precise statements they refute, and replayed all 56 modules in Lean’s kernel. The source inventory contains 37 reviewed entries, four refuted statements and two questions posed as open in the paper. [Tested revision](https://github.com/william851119/formalized-papers/commit/61c81d57606455c25c1d338b294f1e2de698b9f0) · [Theorem correspondence](README.md)
