# Proof verification and sources

The source is the 12-page arXiv v3 of *Vertex-minor universality of a random graph*. Its SHA-256 digest is `4b3b9dbddce0e412b3014e53c1b532ccdd7517353b41a21fe1e8d6ee43d6225f`. The source PDF is distributed under Creative Commons Attribution 4.0. [arXiv record](https://arxiv.org/abs/2603.13600v3) · [PDF](https://arxiv.org/pdf/2603.13600v3) · [Paper license](https://creativecommons.org/licenses/by/4.0/)

The package pins Lean 4.31, Mathlib and the portfolio's earlier independent finite-probability formalization. The binary vector laws used for the estimates have independent Bernoulli coordinates, and the random graph law samples each unordered non-loop edge once. The statement ledger records each source page, hypothesis and proof strategy. [Package configuration](lakefile.toml) · [Dependency revisions](lake-manifest.json) · [Statement ledger](coverage.json)

The paper uses the fair random graph universality result of Ascoli, Frederickson, Frederickson, McFarland and Post, and MacWilliams' count of alternating binary matrices. The package proves the required results independently. Section 4 credits Mathieu Rundström with the argument using successive column spans. The source credits the complementary sparse and dense result in Appendix A to an internal OpenAI model, communicated by Mehtaab Sawhney. [Ascoli et al.](https://arxiv.org/abs/2602.09049) · [MacWilliams, *Orthogonal Matrices Over Finite Fields*](https://doi.org/10.1080/00029890.1969.12000160) · [Paper references and acknowledgments](https://arxiv.org/html/2603.13600v3)

Run `lake build` in this package to elaborate the full library. The collection verifier rebuilds the package against its pinned dependencies, checks declaration kinds and axioms against the ledger, and replays the compiled proof objects. [Verification script](../../scripts/verify.py)

The original Lean code follows the collection's Creative Commons Attribution–NonCommercial–ShareAlike 4.0 license. Third-party sources and dependencies keep their own licenses. [Collection license](../LICENSE) · [Code license terms](https://creativecommons.org/licenses/by-nc-sa/4.0/)

Lean replayed all 95 modules from the archived source commit. The verifier checked 24 ledger entries and the transitive axioms of every local declaration. [Verified source revision](https://github.com/william851119/formalized-papers/commit/bfe122aff726ea565509d6e03736c4bc9fc4025e)
