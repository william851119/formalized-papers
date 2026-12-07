# Status at 2026-12-07

The catalogue cross-checks 27 works against the author’s research page, the arXiv author index and independent bibliographic records. It groups preprints with journal versions and records 26 full-text checksums. Bibliographic coverage is provisional.

## Rainbow triangles

This five-page paper was chosen first because its key lemma is self-contained and the entire source, including its diagrams, is accessible at a fixed version. The Lean package proves Lemma 2.1, the injection from six labeled vertices into a green neighbor, two ordered blue neighbors and an unordered red edge. It also proves that each unordered rainbow triangle has a unique color-based ordering. [Package](papers/arxiv-2407-14084/) · [Full claim ledger](papers/arxiv-2407-14084/coverage.json)

The package proves Theorem 1.1 by the paper's entropy argument. From a uniformly chosen rainbow triangle, it draws a blue neighbor of the vertex opposite red. It constructs the second triangle conditionally independently given the same unordered blue edge. The injection preserves the conditional entropy in (2.2). The green pair has at most twice as many values as there are green edges, giving the factor two in the final bound. The proof handles zero triangles before taking logarithms. Restriction to incident vertices permits arbitrarily many isolated vertices. A second proof uses finite counting. [Entropy proof](papers/arxiv-2407-14084/Rainbow/Entropy/SourceProof.lean) · [Counting proof](papers/arxiv-2407-14084/Rainbow/MainBound.lean)

**Coverage** — Done. [Claim ledger](papers/arxiv-2407-14084/coverage.json) · [Proof and fidelity audit](papers/arxiv-2407-14084/AUDIT.md)

A fresh checkout of `9ee0f60` rebuilt and kernel-replayed all 23 paper modules. The audit checked 129 ledger declarations and all transitive axiom dependencies. [Tested revision](https://github.com/william851119/formalized-papers/commit/9ee0f601b8d40de31b175e33e2456455481effec)

## Affine subspace statistics

The package proves Theorems 1.2 and 1.3 by the paper’s arguments. It derives the restriction-rank formula for arbitrary surjective maps, proves the binary Fourier support bound, counts bad flats in a restriction and gives an absolute error constant for the asymptotic estimate. For singleton intersections it proves that independent random marking attains the limiting optimum and that this optimum tends to $1/e$. [Package](papers/arxiv-2607-25920/) · [Theorem 1.2](papers/arxiv-2607-25920/AffineStats/MainAsymptotic.lean) · [Theorem 1.3](papers/arxiv-2607-25920/AffineStats/Theorem13.lean)

A fresh checkout of `4eb1d0b` rebuilt and kernel-replayed all 30 paper modules and checked all 129 listed declarations for transitive axiom dependencies. The semantic audit covers 37 source obligations. [Tested revision](https://github.com/william851119/formalized-papers/commit/4eb1d0ba89200167b8e1ae2066058c7849636d88) · [Paper audit](papers/arxiv-2607-25920/AUDIT.md)

## Finite-field Nikodym sets

The Lean package proves both conclusions of Theorem 1.1, the matching bounds in Theorems 1.2 and 1.3, and the sharp exponent for prime fields. The upper bound for weak sets holds over every finite field. The proof uses polynomial cuts of irreducible varieties and a multiquadratic construction over sufficiently large primes. [Combined theorem](papers/arxiv-2612-02415/Nikodym/MainTheorem.lean) · [Claim ledger](papers/arxiv-2612-02415/coverage.json) · [Proof audit](papers/arxiv-2612-02415/AUDIT.md)

A clean checkout built the Nikodym proofs and replayed all 107 modules with Lean 4.28.0. The axiom audit checked 168 ledger declarations and their dependencies. [Tested revision](https://github.com/william851119/formalized-papers/commit/910930baa4fc2b272dc55c2c15a60ab0a0c1949b) · [Reproduction commands](papers/arxiv-2612-02415/AUDIT.md#reproduced-verification)

## Finite-field Kakeya sets

The package proves the density bounds for Kakeya and almost Kakeya sets over every finite field, the separate three-dimensional argument, and the odd-field construction. A clean build replayed 42 modules and audited 101 declarations. [Proof index](papers/arxiv-2108-00074/README.md) · [Verification](papers/arxiv-2108-00074/AUDIT.md#reproduced-verification)

## Gan–Loh–Sudakov clique bound

The package proves the sharp bound for all clique sizes $t\ge3$ by the paper’s neighborhood-deletion and ordered-tuple argument. A clean build replayed 16 modules and audited 44 declarations. [Proof index](papers/arxiv-2201-05181/README.md) · [Verification](papers/arxiv-2201-05181/AUDIT.md#verification)

## Nikodym sets with spread witness lines

Theorem 1.2 holds under the spreadness hypothesis, with constant $2d$. The source-to-Lean index covers both genericity and the polynomial proof. A separate comparison with the later Nikodym construction refutes unrestricted Conjecture 1.1 for every dimension at least three. [Proof index](papers/arxiv-2601-20851/README.md) · [Comparison](comparisons/nikodym/README.md) · [Proof audit](papers/arxiv-2601-20851/AUDIT.md)

## Digital almost nets

Theorem 1 constructs a finite digital almost net with the stated error at every positive level. Theorem 2 follows from the paper’s digit-character rank argument under the hypotheses in the proof index. The errata give the counterexamples and the small-level repair. [Proof index](papers/arxiv-2102-12872/README.md) · [Errata](papers/arxiv-2102-12872/ERRATA.md)

## On convex holes in d-dimensional point sets

All twelve numbered results are mapped to Lean. The proof of Theorem 1 passes from digital nets to a binary construction, then perturbs the points into general position. For the Section 3 remark, every sufficiently large subset of the unperturbed construction in general position in dimension $d\ge2$ contains a $2^d$-hole. The Section 3 counting bounds use independently checked planar five-hole and six-hole proofs. [Paper](https://arxiv.org/abs/2007.08972v2) · [Proof of the chart remark](papers/arxiv-2007-08972/CHART-HOLE.md) · [Proof index](papers/arxiv-2007-08972/README.md) · [Verification](papers/arxiv-2007-08972/AUDIT.md)

## Empty red-red-blue triangles

Theorem 1 and Lemmas 2 and 3 are proved using the paper’s discrepancy and two-direction sweep argument. A separate counting argument verifies the concluding remark for every balanced coloring of a Horton set. Lean rebuilt and replayed all 42 modules. [Statement index](papers/arxiv-2409-17078/README.md) · [Audit](papers/arxiv-2409-17078/AUDIT.md)

## Uniform set systems with small VC-dimension

The package proves all 21 numbered results established in arXiv v2. It includes the combinatorial and polynomial bounds, the stability theorem for singleton witnesses, both proofs for full-size witnesses and the Section 6 constructions. A clean build replayed all 72 modules. [Statement index](papers/arxiv-2501-13850/README.md) · [Verification](papers/arxiv-2501-13850/AUDIT.md)

## The Oddtown problem modulo a composite number

The package proves all 17 numbered results in arXiv v2. It includes the prime-power construction, the leading-coefficient limit and both logarithmic upper bounds. All 58 modules passed kernel replay. [Statement index](papers/arxiv-2509-00586/README.md) · [Verification](papers/arxiv-2509-00586/AUDIT.md)

## Work queue

The collection has eleven completed papers and sixteen queued papers.

1. Complete the other queued papers, comparing journal and arXiv versions before choosing a target, particularly for the corrected joints and VC-dimension papers. [Catalogue](catalogue.json)
2. **Last in the portfolio** is the Du–Chao–Yeh graph-polynomial paper, *Several improved asymptotic normality criteria and their applications to graph polynomials*. When the other 26 papers are finished, obtain the full text through the authors or licensed access and check the notice on that version. The publisher preview and Crossref record establish no public ShareAlike grant. [Journal article](https://doi.org/10.1016/j.disc.2022.113303) · [Catalogue and rights review](catalogue.json)
