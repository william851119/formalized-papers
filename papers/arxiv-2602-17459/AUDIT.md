# Verification

The formalization follows the 11-page arXiv v2 PDF dated 23 March 2026. Its SHA-256 is `6ed30f8513cb9c64a9395c5f6b7514cb78e02870c3739f61e85a58fe78c38538`. Version 1 posed a question about piercing number three. Version 2 gives the construction for prescribed piercing number. The authors credit ChatGPT 5.4 Pro with the three-center construction and identify §3.2 as their generalization in the page 2 footnote. [Version 1](https://arxiv.org/abs/2602.17459v1) · [Version 2](https://arxiv.org/abs/2602.17459v2) · [PDF](https://arxiv.org/pdf/2602.17459v2) · [Statement ledger](coverage.json)

## Proof checks

**Witnesses and compression.** The system stores the choice of witness separately from membership in an expanded fiber. A sunflower replacement must still cover assigned sets and meet every member containing the witness. Bounds are uniform over the ground-set size. [Model](UniformWitnesses/Basic.lean#L19) · [lemma2_2](UniformWitnesses/Modeling.lean#L112) · [System.claim2_3](UniformWitnesses/FiberCount.lean#L16)

**Deletion and approximation.** The deletion estimate chooses one presentation and recovers its parent. The pair count includes overlapping witness sets. An explicit constant depending only on $d$ bounds the symmetric difference for every real $K≥0$. [System.F1_card_le_E](UniformWitnesses/Injection.lean#L70) · [System.forbidden_incidence](UniformWitnesses/ApproxPairs.lean#L60) · [System.claim2_10](UniformWitnesses/ApproxEstimates.lean#L68) · [proposition2_7](UniformWitnesses/Approximation.lean#L76)

**Equality case.** The chosen star uses a most frequent singleton center. Outside members of nonsingleton fibers and restricted forbidden faces are counted against missing star members, which gives the contradiction if the loss is positive at sufficiently large $n$. [System.modal_dominance](UniformWitnesses/Approximation.lean#L16) · [System.claim2_12_outside](UniformWitnesses/ThinFibers.lean#L60) · [System.restricted_capacity](UniformWitnesses/Restricted.lean#L38) · [System.lemma2_14](UniformWitnesses/RestrictedCount.lean#L84) · [System.maximal_is_star](UniformWitnesses/Extremal.lean#L34)

**Constructions.** The two-center construction includes a member avoiding each single vertex. In the block construction every member contains a distinguished center, and a set of fewer than $k$ points misses at least one constructed member. The distinct isomorphism assertions use vertex degrees and explicit block relabelings. [section3_1](UniformWitnesses/NonStar.lean#L10) · [Construction.family_card](UniformWitnesses/Construction.lean#L54) · [Construction.Blocks.piercing](UniformWitnesses/BlockPiercing.lean#L38) · [Construction.section3_1_nonisomorphic](UniformWitnesses/ConstructionIso.lean#L30) · [Construction.Blocks.choices_isomorphic](UniformWitnesses/BlockIso.lean#L92)

The ledger records exact negations for four printed statements, alongside the corrected declarations. [Errata](ERRATA.md)

## Sources

The arXiv record and the authors’ publication lists yielded no journal edition or formal erratum for this paper. Searches by title, arXiv identifier, authors, and Lean terminology yielded no separate formalization. This collection’s earlier uniform VC-dimension package supplies the missing-trace definitions and its independent numerical Erdős–Ko–Rado proof. The present package proves the sunflower lemma used for the model construction. [Chao](https://www.twchao.org/research) · [Xu](https://sites.google.com/view/zixuanxu/home) · [Zakharov](https://web.mit.edu/zakhdm/www/) · [Earlier paper](https://arxiv.org/abs/2501.13850) · [Earlier Lean package](../arxiv-2501-13850/README.md) · [Erdős–Ko–Rado](https://doi.org/10.1093/qmath/12.1.313) · [Erdős–Rado](https://doi.org/10.1112/jlms/s1-35.1.85)

## Reproduction

The package pins Lean 4.31.0, Mathlib revision `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`, and the earlier uniform VC-dimension package in the same repository at an exact Git revision. The verification checkout uses the published SmallVC source in the subdirectory `papers/arxiv-2501-13850` at revision `684b16c2fc1d22680f9be4e5b8f561cf32ff01f9`. [SmallVC source at that revision](https://github.com/william851119/formalized-papers/tree/684b16c2fc1d22680f9be4e5b8f561cf32ff01f9/papers/arxiv-2501-13850)

The repository verifier builds the package, checks its ledger declarations and negative certificates, audits the axioms, and replays the proofs in the Lean kernel. Run the following from the repository root. [Dependency lock](lake-manifest.json) · [Verifier](../../scripts/verify.py)

```sh
python scripts/verify.py arxiv-2602-17459 --fetch-cache --inspect
```

The [verified source revision](https://github.com/william851119/formalized-papers/commit/1b8b9d7e44772c1c6644914e9157149615a1a537) passed kernel replay for all 35 modules, the declaration and refutation checks, and the transitive axiom audit.
