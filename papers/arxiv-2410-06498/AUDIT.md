# Source and verification

## Edition

The statement guide follows Ting-Wei Chao and Hung-Hsun Hans Yu’s 21-page arXiv v1 of 9 October 2024. The source PDF has SHA-256 `46a6767e1eaabd5b1cba4781b1b844d422055023dfdda77672205ecbc0d6b017`. The publisher records a revision on 20 June 2026 and online publication on 14 August 2026. The title, authors and abstract agree. The full journal text was unavailable for a line-by-line comparison. Page numbers and corrections in this package refer to the preprint. [arXiv record](https://arxiv.org/abs/2410.06498v1) · [Source PDF](https://arxiv.org/pdf/2410.06498v1) · [Journal record](https://doi.org/10.1007/s00454-026-00874-2)

## Mathematical checks

The guide indexes every numbered theorem, lemma, definition, proposition and example in v1. The ledger also records the optimization defining multiplicity, the matching lower bound for the fractional-cover exponent, the strict partial-shadow comparison and the tensor arguments in Section 6. Three entries pair a proposition expressing the unrestricted printed claim with a Lean proof of its negation and a link to its corrected version. [Statement guide](README.md) · [Ledger](coverage.json) · [Corrections](ERRATA.md)

Theorem 3.1 uses the local polynomial derivative ranks on each flat and a first nonzero derivative of an ambient polynomial. The weighted projection inequality bounds the number of surviving multiindices. After normalization, balancing gives the required allocation on each connected component. The proof includes zero point masses and zero cover weights by approximation. Each allocation factor lies in $[0,1]$, which controls an exponent tending to zero even when its base also vanishes. [Projection of surviving indices](HypergraphJoints/ProjectionRanks.lean#L26) · [Rank limit](HypergraphJoints/KeyRankLimit.lean#L59) · [Components](HypergraphJoints/KeyComponents.lean#L24) · [Zero weights](HypergraphJoints/KeyClosure.lean#L70)

The geometric entropy inequality yields both the joint count and its multiplicity form. For exact fractional covers, generic hyperplane arrangements approach the constant as the family grows. This establishes sharpness for the bound uniform over fields. Theorem 1.6 uses a common coordinate chart for all edges at a support, so its constant works simultaneously for all cone sizes. In Section 6 the axis-parallel specialization gives Finner’s and Shearer’s inequalities. The final note’s unit allocation is realized by successive conditional masses. [Main inequalities](HypergraphJoints/Main.lean#L18) · [Sharpness](HypergraphJoints/Sharpness.lean#L32) · [Uniform cone bound](HypergraphJoints/ConeTheorems.lean#L26) · [Unit allocation](HypergraphJoints/AxisUnitAllocation.lean#L20)

## Mathematical sources used

- The proof of Theorems 1.1 and 1.4 specializes the partial-shadow theorem from the authors’ companion paper. The strict comparison in the introduction uses the six-set construction and its lower bound from Bollobás and Eccles. [Lovász, *Combinatorial Problems and Exercises*](https://doi.org/10.1090/chel/361) · [Chao–Yu, Theorem 1.7](https://arxiv.org/pdf/2307.15380v3#page=5) · [Bollobás–Eccles](https://doi.org/10.1017/S0963548314000790)
- For Theorem 1.2 the formal proof derives the upper estimate from hypergraph joints. It proves the lower estimate by rounding the sizes in a blowup obtained from the dual fractional cover. [Friedgut–Kahn](https://doi.org/10.1007/BF02780332) · [Two-sided bound](HypergraphJoints/ConeTheorems.lean#L16)
- The local jet ranks and their variation in Section 4 use the derivative allocation method for joints of varieties. The needed rank identities, inequalities and choice of retained derivatives have independent Lean proofs here and in the companion packages. [Tidor–Yu–Zhao](https://arxiv.org/abs/2008.01610) · [Chao–Yu on joints](https://arxiv.org/abs/2307.15380) · [Chao–Yu on entropy and joints](https://arxiv.org/abs/2307.15379)
- The weighted finite projection inequality is proved by entropy. Finner’s and Shearer’s inequalities are proved from the geometric result by specialization and tensor powers. [Loomis–Whitney](https://doi.org/10.1090/S0002-9904-1949-09320-5) · [Finner](https://doi.org/10.1214/aop/1176989534) · [Chung–Graham–Frankl–Shearer](https://doi.org/10.1016/0097-3165(86)90019-1)

## Build and proof checks

The package uses Lean 4.31.0. The Lake configuration records the Mathlib revision and the two companion packages. Run `lake build` in this directory to compile the library. The portfolio verifier checks the ledger’s declaration names, elaborated types, source modules and negative certificates. It checks all local declarations for axioms outside `propext`, `Classical.choice` and `Quot.sound` and replays the compiled modules in Lean’s kernel. [Lake configuration](lakefile.toml) · [Dependency manifest](lake-manifest.json) · [Verifier](../../scripts/verify.py)

Ting-Wei Chao licenses the original Lean code under CC BY-NC-SA 4.0. The arXiv record identifies the preprint’s license, and each dependency retains its own license. [Code license](../LICENSE) · [arXiv license](https://creativecommons.org/licenses/by-nc-sa/4.0/)

Lean replayed all 88 package modules from a clean checkout of the source revision. The declaration and transitive axiom checks passed, including all three refutation certificates. [Verified source revision](https://github.com/william851119/formalized-papers/commit/2d3e993168c17a40f0871e3f7772661a9439b71c)
