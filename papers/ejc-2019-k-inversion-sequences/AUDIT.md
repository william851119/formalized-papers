# Verification

The statement numbers refer to the 18-page journal version published on 16 August 2019. The package ledger identifies the source snapshot by SHA-256 `50463bf46348f932d2e34e460a0c587294c18ed292bd5a63166a21fbe1dde507`. [Article](https://doi.org/10.37236/8466) · [Journal PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i3p35/pdf/) · [Statement ledger](coverage.json)

## Proof checks

- **Equations (1) and (2).** The three finite equivalences transfer the normalized inversion-sequence ascent positions to ordinary permutation ascent positions. Summing over freely chosen colors on the nonrecords gives (2). The independent cycle-to-word bijection proves (1). [phi](KInversions/Arrays.lean#L68) · [alpha](KInversions/BlockEncoding.lean#L44) · [betaEquiv](KInversions/Lex.lean#L92) · [blockFreeColors](KInversions/Polynomial.lean#L11) · [equation2](KInversions/Polynomial.lean#L44) · [foata_weighted_sum](KInversions/Foata.lean#L77) · [equation1](KInversions/Polynomial.lean#L63)
- **Proposition 1.** The ordinary inversion table counts earlier larger values. The record positions attain their maximum allowed entry. A permutation ascent corresponds to a weak fall between neighboring inversion entries, which accounts for the complementary exponent. [theta_countGreater](KInversions/InversionTable.lean#L20) · [theta_rise](KInversions/InversionTable.lean#L49) · [theta_complement_ascents](KInversions/InversionTable.lean#L91) · [theta_maxEntrySet](KInversions/InversionTable.lean#L37) · [proposition1](KInversions/InversionTable.lean#L118)
- **Lemma 12.** A word on n values has exactly k copies of each and forbids a smaller letter between equal values. The construction removes the maximum run and identifies its gap by the end or interior of a record block. The recursive map carries both sets of values specified in the lemma. [Stirling.unique_block_start](KInversions/StirlingBlocks.lean#L17) · [stirGapGrowth](KInversions/StirlingInsert.lean#L157) · [sourceSlots_end](KInversions/StirlingSlots.lean#L42) · [sourceSlots_inner_root](KInversions/StirlingSlots.lean#L56) · [sourceSlots_inner_other](KInversions/StirlingSlots.lean#L66) · [stirlingPhi_insert](KInversions/StirlingBijection.lean#L24) · [lemma12](KInversions/StirlingBijection.lean#L30)
- **Theorem 14 and Corollary 15.** The four named equivalences compose in the order specified by the paper. Cardinality of the value set ending permutation ascents equals the number of ascent positions. The corrected plateau range admits the final possible run. The three refutations in the ledger use the literal printed upper endpoint. [card_permAscValues](KInversions/ColoredInsertion.lean#L24) · [stirlingPsi](KInversions/StirlingBijection.lean#L50) · [theorem14](KInversions/StirlingBijection.lean#L55) · [corollary15](KInversions/StirlingBijection.lean#L65) · [Source corrections](ERRATA.md)

## Sources

The article is the source for the three array and colored-permutation maps and their composition with the Stirling-word map. The independent Foata–Schützenberger construction is used to pass from (2) to (1). Savage's survey gives the question, and Savage and Viswanathan give its earlier enumerative identity. A search by the paper title and the terms “Stirling permutations”, “k-inversion sequences” and “Lean” found no separate Lean proof of this paper. [Journal article](https://doi.org/10.37236/8466) · [Foata and Schützenberger](https://doi.org/10.1007/BFb0060799) · [Monograph on arXiv](https://arxiv.org/abs/math/0508232) · [Savage](https://doi.org/10.1016/j.jcta.2016.06.006) · [Savage and Viswanathan](https://doi.org/10.37236/16)

## Reproduction

The package pins Lean 4.31.0 and Mathlib commit `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. From the repository root, run the following command to check the ledger, compile the Lean modules, inspect the named results and their axioms, and replay the proofs. [Dependency lock](lake-manifest.json) · [Repository verifier](../../scripts/verify.py)

```sh
python scripts/verify.py ejc-2019-k-inversion-sequences --fetch-cache --inspect
```

All 29 modules passed kernel replay at the [verified journal-package revision](https://github.com/william851119/formalized-papers/commit/dd601cbc10f9c1b69b27813561b8927c756a11e8). The verifier also checked the statement ledger, the refutations of the printed index range and transitive axiom dependencies.
