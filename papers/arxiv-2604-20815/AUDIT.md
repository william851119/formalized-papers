# Proof verification and sources

The source is the 25-page arXiv v1 of *A dichotomy for hypergraph Zarankiewicz problems on axis-parallel boxes*. Its SHA-256 digest is `bedf520580c24cf669c4bedd5bf3aab972e9c3b333d61da84a9afe9588cd2245`. The source paper carries the Creative Commons Attribution 4.0 license. [arXiv record](https://arxiv.org/abs/2604.20815v1) · [PDF](https://arxiv.org/pdf/2604.20815v1) · [Paper license](https://creativecommons.org/licenses/by/4.0/)

The package works with finite labelled families of closed real boxes. Labels distinguish repeated boxes when counting edges and forbidden complete partite subhypergraphs. The package pins Lean 4.31 and Mathlib. [Package configuration](lakefile.toml) · [Dependency revisions](lake-manifest.json) · [Statement ledger](coverage.json)

Theorem 2.2 uses the planar construction of Basit, Chernikov, Starchenko, Tao and Tran. Lean constructs point and rectangle incidences from words in two opposite digit orders, then takes disjoint copies and repeats labels. [Basit et al.](https://arxiv.org/abs/2009.02922v2)

For Theorem 3.2 and Lemma 4.3, Lean proves the incidence bound by sweeping the horizontal heights and maintaining consecutive blocks of active vertical segments. Lemma 4.5 uses an independently proved dyadic cover for intersecting boxes. The source attributes the sharp planar bound to work of Fox and Pach and its explicit segment form to Chan, Keller and Smorodinsky. [Source discussion, pp. 7–8](https://arxiv.org/pdf/2604.20815v1#page=7) · [Chan, Keller and Smorodinsky, Proposition 2.4](https://arxiv.org/html/2412.06490v2#S2) · [Biclique cover, Lemma 11](https://doi.org/10.4230/LIPIcs.SoCG.2025.33)

Run `lake build` in the package to build the library. The collection verifier checks the declaration kinds and axioms recorded in the ledger and replays the compiled proof objects. [Verification script](../../scripts/verify.py)

The original Lean code uses the collection's Creative Commons Attribution–NonCommercial–ShareAlike 4.0 license. Third-party sources and dependencies retain their own licenses. [Collection license](../LICENSE) · [Code license terms](https://creativecommons.org/licenses/by-nc-sa/4.0/)

Lean replayed all 73 modules from the archived source commit. The verifier checked 24 ledger entries and the transitive axioms of every local declaration. The statement index covers all 19 numbered items, including the three open questions. [Verified source revision](https://github.com/william851119/formalized-papers/commit/fa543d7d4383b2664d573fccd4c1c0e660304a47)
