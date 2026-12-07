# Verification of The Oddtown problem modulo a composite number

The target is the 17-page arXiv v2 by Boris Bukh, Ting-Wei Chao and Zeyu Zheng, dated 4 August 2026. The versioned PDF has SHA-256 digest `feab9799b3907feaff237f77cd35ec62765e60702e8ce6c1322531fe06f69350`. The second version adds the lower-bound construction. [Preprint record](https://arxiv.org/abs/2509.00586v2) · [First version](https://arxiv.org/abs/2509.00586v1) · [Coverage ledger](coverage.json)

## Statement and proof comparison

* **Theorem 1.1.** The number of distinct prime divisors determines the leading term. Each low-rank estimate is proved over the full prime-power residue ring. The norm determinant gives an ordered-monomial factorization of the projective matrix. The proof then takes tensor products, fills prescribed orders with a block-diagonal sum and appends binary columns for each unordered pair of primes. The family consists of the actual row supports. Its cardinality supplies the quantitative bound, the ratio limit and the modulus-six estimate. [Projective rank](Oddtown/ProjectiveRank.lean) · [Superimposition](Oddtown/LowerGluing.lean) · [Theorem and consequences](Oddtown/LowerTheorem.lean)
* **Theorem 1.2.** Lifting a right inverse from the residue field to the prime-power ring and eliminating primitive integer relations gives the rank bound of Lemma 3.1. Pivot coordinates distinguish the binary vectors in the complementary subspace. The elementary estimates use base-two logarithms, include every integer $n\ge4$ and give the additive constant 11. [Prime-power right inverse](Oddtown/UpperDual.lean) · [Cube bound](Oddtown/Cube.lean) · [Constants](Oddtown/UpperConstants.lean) · [Theorem](Oddtown/UpperTheorem.lean)
* **Theorem 1.3.** Pivot coordinates turn the rank question into a probability estimate for a uniform binary input. The Fourier transform of its image factors into cosine terms. Inverting the transform on selected columns bounds the probability of a binary output. Two bad odd primes force enough repeated columns to give a larger saving by deletion. Summing the remaining estimates yields the displayed $\varepsilon$, with the smallest odd prime divisor omitted. [Pivot normalization](Oddtown/Normalize.lean) · [Fourier transform](Oddtown/FourierLaw.lean) · [Inversion](Oddtown/Inversion.lean) · [Repeated columns](Oddtown/BadPrimes.lean) · [Prime weights](Oddtown/SharpPrimes.lean)
* **Lemma 3.7.** A maximal admissible column family and a short residual vector encode each column. Summing its centered integer magnitudes and possible signs gives the entropy bound for every real threshold $\sigma>0$. The proof of Lemma 3.5 selects exactly $\lceil d/(12p^2\log_2 p)\rceil$ columns. [Counting residuals](Oddtown/CoverVolume.lean) · [Entropy estimate](Oddtown/CoverEntropy.lean) · [Column selection](Oddtown/Cover.lean)

## Reproduction

The package pins Lean 4.31.0 and Mathlib commit `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. From the repository root, run the following command to build the package, check the ledger declarations, audit the transitive axiom dependencies and replay the proofs. [Dependency lock](lake-manifest.json) · [Repository verifier](../../scripts/verify.py)

```sh
python scripts/verify.py arxiv-2509-00586 --fetch-cache --inspect
```

A fresh build on 7 December 2026 replayed all 58 local modules and verified the transitive axioms of the entire package. The ledger lists 90 distinct declarations. The only axioms allowed by the check were `propext`, `Classical.choice` and `Quot.sound`.

The repository verifier also passed on the committed source with `python scripts/verify.py arxiv-2509-00586 --inspect`. It inspected the declarations and replayed all 58 modules. [Tested revision](https://github.com/william851119/formalized-papers/commit/83b4cf73f9a69bd7d89f82001d142ae2bb082871)
