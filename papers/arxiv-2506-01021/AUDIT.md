# Sources and proof verification

## Source and licenses

The statement numbers and page references follow the 33-page arXiv v2 of 1 May 2026. The PDF used for the statement comparison has SHA-256 `302ba83f44277299d36f2bac8bd08b3f2b45f41957ec96d1332a266aa632825e`. Its authors are Ting-Wei Chao, Dingding Dong and Zixuan Xu. The journal record is *Random Structures & Algorithms* 68(3), 2026. [Versioned PDF](https://arxiv.org/pdf/2506.01021v2) · [Revision history](https://arxiv.org/abs/2506.01021#submission-history) · [Journal record](https://doi.org/10.1002/rsa.70064)

The v2 arXiv edition identifies the paper’s license as Creative Commons Attribution 4.0 International. Ting-Wei Chao licenses the original Lean code under Creative Commons Attribution–NonCommercial–ShareAlike 4.0 International. Dependencies retain their respective licenses. [Preprint license notice](https://arxiv.org/html/2506.01021v2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Lean source license](../LICENSE)

## Proof strategy

Section 3 builds the finite probability estimates for independent edge bits, including the effect of fixing parity observations. For a bipartite graph the proof conditions on one side’s degree parities, uses switches to compare compatible strings on the other side, and combines balanced blocks. [Parity estimates](EvenDegeneracy/Random/Layered.lean) · [Switching argument](EvenDegeneracy/Random/Switching.lean)

Section 4 implements the removal procedure on the actual graph. It records the previous queries and proves the conditional law for the next pivot and its helper candidates. The general success bound covers prescribed orders and balanced helper blocks for the full asymptotic range in Proposition 4.3. [Removal procedure](EvenDegeneracy/UWProcess.lean) · [Conditional round probabilities](EvenDegeneracy/ConditionalRounds.lean) · [Proposition 4.3](EvenDegeneracy/Proposition43.lean)

Section 5 runs both removals on the same graph. Given their joint record, the proof compares the two induced surviving graphs with independent partially revealed graph laws. Averaging this estimate gives Theorem 2.3. Section 6 constructs a positive-probability completion at finite sizes and applies the squared recurrence to obtain the stretched exponential bound. [Joint comparison](EvenDegeneracy/Stars/PairedComparison.lean) · [Completion](EvenDegeneracy/Completion.lean) · [Recurrence](EvenDegeneracy/Recurrence.lean) · [Main theorems](EvenDegeneracy/Main.lean)

## Reproducing the checks

Run `lake build` from this package with Lean 4.31.0. The manifest pins Mathlib and the collection’s finite-law library, which supplies finite probability distributions and pushforwards. The repository verifier checks declaration names and types, inspects axioms, and replays every local module in the kernel. From the collection root, run `python scripts/verify.py arxiv-2506-01021 --inspect`. [Configuration](lakefile.toml) · [Manifest](lake-manifest.json) · [Finite-law library](https://github.com/william851119/formalized-papers/tree/914cf50228737c0732758645b6be02a85e19226a/papers/arxiv-2410-04744) · [Verification script](../../scripts/verify.py)

Lean replayed all 140 modules from the archived source commit. All 61 entries in the statement ledger passed the declaration checks. The transitive axiom check passed for every local declaration. [Verified source revision](https://github.com/william851119/formalized-papers/commit/942b2518efd34c2499bba91b941b76bd085bb9aa)
