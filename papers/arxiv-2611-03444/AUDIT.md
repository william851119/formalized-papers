# Sources and verification

## Source and licenses

Ting-Wei Chao and Bruce Reed submitted the nine-page arXiv v1 on 2 November 2026. The pages in the statement index refer to that version. The PDF retained for the comparison has SHA-256 `b7f8d534fd8fd193e38cee74ee37c21dcc2ce910b37bdfe0e18b02b635cd71bf`. [Version history](https://arxiv.org/abs/2611.03444#submission-history) · [Versioned PDF](https://arxiv.org/pdf/2611.03444v1)

The arXiv record identifies the authors’ license for the paper as CC BY-NC-SA 4.0. Ting-Wei Chao licenses the original Lean source under CC BY-NC-SA 4.0. The pinned dependencies retain their respective licenses. [Paper license notice](https://arxiv.org/html/2611.03444v1) · [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/) · [Lean code license](../LICENSE)

## Correspondence with the proof

For the introductory lower bound, the earlier package independently proves the parity obstruction attributed to Janzer and Yip. It prescribes the edges of a star to make every degree odd on an even core. For odd order it also isolates one vertex. This package converts the explicit probability bound into the exponential estimate used in the introduction. [Janzer and Yip](https://arxiv.org/abs/2409.11152) · [Independently proved obstruction](https://github.com/william851119/formalized-papers/blob/942b2518efd34c2499bba91b941b76bd085bb9aa/papers/arxiv-2506-01021/EvenDegeneracy/Random/LowerTheorem.lean) · [Introductory bound](NearlyEven/LowerBound.lean)

The scan queries the updated label of each candidate in order. To estimate a survivor event, fix the sequence selected when the proposed survivors are omitted. On that event the full scan has the same sequence. The parities at successive selected vertices and at termination determine the fresh edge bits. The proof counts the probability of those assignments before averaging over the fixed sequences. [Greedy scan](NearlyEven/Greedy.lean) · [Parity equations](NearlyEven/ScanCheckpoints.lean) · [Suffix bound](NearlyEven/ScanEstimate.lean)

The recursion leaves one block untouched in each scan and conditions on the coordinates shared between blocks. The child instances use disjoint sets of fresh edges and bits. For the base case, one assignment on the reserved star completes every even-parity leftover. The scalar estimates give the failure bound for large instances. Exposing the edges at one vertex then supplies the two possible starts of a graph ordering and transfers the bound to $G(n,p)$. [Conditional block probabilities](NearlyEven/BlockAssembly.lean) · [Base construction](NearlyEven/CompletionRun.lean) · [Scalar decay](NearlyEven/ScalarDecay.lean) · [Graph transfer](NearlyEven/GraphTransfer.lean)

## Reproducing the checks

With Lean 4.31.0, run `lake build` in the package directory. From the collection root, run `python scripts/verify.py arxiv-2611-03444 --inspect`. The verifier resolves the statement declarations, inspects their axioms and replays each local module in the Lean kernel. [Package configuration](lakefile.toml) · [Pinned dependencies](lake-manifest.json) · [Verifier](../../scripts/verify.py)

Lean 4.31.0 replayed all 66 modules from the archived source commit. The verifier checked 14 ledger entries, including all 11 numbered items, and the transitive axioms of every local declaration. The statement index links to 77 distinct Lean declarations. [Verified source revision](https://github.com/william851119/formalized-papers/commit/bcce8a0cac8005e8a5a6826b4eb106679efb4815)
