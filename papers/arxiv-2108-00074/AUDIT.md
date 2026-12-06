# Audit of the finite-field Kakeya bounds

The source is Bukh and Chao’s nine-page article in *Discrete Analysis* 2021:26, DOI 10.19086/da.30707. The journal points to arXiv:2108.00074. Version 2 carries the journal masthead, article number and DOI. The ledger records the SHA-256 hashes of the PDF, the source archive and its TeX member. [Journal](https://doi.org/10.19086/da.30707) · [Pinned arXiv version](https://arxiv.org/abs/2108.00074v2) · [Source inventory](coverage.json)

## Statements and proof strategy

Lean uses ambient dimension $n+1$ with a natural number $n$, so the theorem includes dimension one. A Kakeya set contains an entire affine line in each nonzero direction. An almost Kakeya set needs a line only in each direction whose distinguished coordinate can be normalized to one. The theorem bounds its cardinality by the same expression over every finite field. The Section 4 construction gives actual finite sets in every positive dimension over each odd finite field and a remainder constant depending only on the dimension. [Theorems 1 and 1′](Kakeya/Main.lean) · [Proposition 11](Kakeya/OddConstruction.lean)

Section 2 has its own proof in three variables. A restricted monomial space has dimension $q^3+q^2$. At a point, double vanishing imposes four independent conditions. Restriction along each selected line gives enough roots to force the restricted polynomial to vanish. Its leading homogeneous component then contradicts the individual degree bounds. [Three-dimensional proof](Kakeya/ThreeDimensional.lean) · [Four independent conditions](Kakeya/ThreeDimensionalJets.lean)

Section 3 uses the horizontal Hasse derivatives, their orders on selected lines, and generalized Schwartz–Zippel to prove injectivity on the test space. To count the constraints the proof splits them by homogeneous degree. The high indices correspond to lattice points in a dilated polytope. The formalization proves both dissections in Figure 1 and calculates their Lebesgue volumes. It sums integer slices to establish the required lattice-point error. It then compares the leading terms of the test-space dimension and the local bounds, summing incidences over the actual selected lines. [Vanishing lemma](Kakeya/ZeroPolynomial.lean) · [Low and high constraints](Kakeya/ConstraintSplit.lean) · [Polytope](Kakeya/PolytopeVolume.lean) · [Lattice-point estimate](Kakeya/LatticeVolume.lean) · [Global comparison](Kakeya/GlobalCodimension.lean)

Section 4 uses the square construction over odd fields and averages the size of its union with a translate of a horizontal Kakeya set. A translate attains at most the average. Enlarging that union to the specified integer size proves the two-sided error estimate. These sets witness the directional hypotheses. The paper also asks how to close the second-order gap for almost Kakeya sets. [Construction](Kakeya/OddAlmost.lean) · [Averaging](Kakeya/Horizontal.lean) · [Final size estimate](Kakeya/OddConstruction.lean)

## Review and provenance

Independent Codex agents compared the Lean definitions and statements to the versioned paper, including the quantifiers in the asymptotic estimates, the three-variable proof, the general-dimensional proof, the polytope, and the odd-field construction. The inventory covers 30 mathematical obligations and one open question. Of the obligations, 29 have reviewed proofs or definitions and one printed remark has a verified refutation. The correction is included in the 29. Human and author review remain outstanding. [Proof index](README.md) · [Claim-by-claim reviews](coverage.json) · [Source corrections](ERRATA.md)

The package was developed independently from the mathematical source. Palomar lists a separate formalization in the GitHub repository `yooeonwoo/kakeya-finite-lean` at revision `98c3dce17c900edea26a1c29c7747f7aad519b00`, which has its own Apache-2.0 license. The portfolio’s independent Lean source carries the notice in the paper-package license. Dependencies keep their own notices. [Registered implementation](https://github.com/yooeonwoo/kakeya-finite-lean/tree/98c3dce17c900edea26a1c29c7747f7aad519b00) · [Registration](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000035&version=1) · [Portfolio code license](../LICENSE)

## Reproduced verification

On 6 December 2026, a clean local checkout at `129c41e` started with the pinned third-party dependencies and an empty paper build directory. The command below built all 42 production modules using Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. It audited 101 declarations, checked the remaining local helpers and the refutation’s type, and completed kernel replay of all 42 modules. [Tested revision](https://github.com/william851119/formalized-papers/commit/129c41ea382d2485983df84ba45b595f40d02c0c)

```sh
python scripts/verify.py arxiv-2108-00074
```
