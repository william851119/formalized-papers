# Asymptotically sharp bounds for affine subspace statistics in F₂ⁿ

Ting-Wei Chao, Zixuan Xu and Dmitrii Zakharov study the largest fraction of affine $d$-flats that can meet a subset of $\mathbb F_2^n$ in exactly $s$ points. Write $\lambda^*(d,s)$ for the limit of this maximum as $n\to\infty$. [Paper, §1](https://arxiv.org/pdf/2607.25920v1#page=1)

<!-- coverage:start -->

**Coverage** — Done

<!-- coverage:end -->

For odd $j$, $k\ge4$ and $j2^k\le2^d$, Theorem 1.2 places $\lambda^*(d,j2^k)$ within $4\cdot 2^{-3k/2}$ of $1-(1-2^{-(d-k)})2^{-k}$. The construction for the lower bound uses parallel flats. The upper bound uses the Fourier support of a restriction and counts flats meeting the original set in the wrong number of points. The Lean declaration is `AffineStats.theorem_one_two`. [Asymptotic estimate](AffineStats/MainAsymptotic.lean) · [Finite upper bound](AffineStats/FiniteBound.lean) · [Lower bound](AffineStats/PropositionOne.lean)

For a singleton intersection, Theorem 1.3 gives $\lambda^*(d,1)=(1-2^{-d})^{2^d-1}$ for every $d\ge1$. These values tend to $1/e$. Independent random marking gives the lower bound. For the upper bound the proof compares a geometric flat with a labeled random cube and applies the Gowers–Cauchy–Schwarz inequality to the complement indicator. The Lean declaration is `AffineStats.theorem_one_three`. [Singleton theorem and limit](AffineStats/Theorem13.lean) · [Bernoulli construction](AffineStats/Bernoulli.lean) · [Cube inequality](AffineStats/Cubes.lean)

The formalization uses Lean 4.28.0 and the Mathlib revision pinned in the package manifest. From the portfolio root, run `python scripts/verify.py arxiv-2607-25920 --fetch-cache` to build and audit the package, or add `--inspect` to print the elaborated statements. The source archive for arXiv v1 names its TeX member `paper-v2.tex`. The audit records the source checksums, proof provenance and review status. [Lake manifest](lake-manifest.json) · [Source-to-Lean ledger](coverage.json) · [Audit](AUDIT.md) · [Source notes](ERRATA.md)
