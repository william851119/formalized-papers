# Proof verification and sources

The package uses finite sets of distinct edges. In the Ramsey lower bound the intermediate hypergraph retains labels so that equally supported edges can carry different multiplicities. All three main theorems use ordinary limits of the normalized extremal counts. [Source paper](https://arxiv.org/abs/2609.38115v1) · [Statement ledger](coverage.json)

For the upper bounds, Lean verifies the deletion of rooted blocks and the forest count for the remaining components. For the odd lower bound, the proof starts with a diamond and repeatedly samples transversal copies. It bounds the expected number of conflicts, deletes one participating copy per conflict, and controls the total number of reserved sets. For the even triple-system lower bound, it starts with the seven explicit triples from the paper and iterates the diamond construction.

For Lemma 3.4 the package independently proves the seed-packing estimate it uses. It colors the potential reserved sets, bounds the number of admissible copies at each blue set, samples a sparse family of copies, and proves an almost-perfect conflict-free matching estimate by a finite sequence of random rounds. The one-edge seed gives the high-girth partial Steiner system used in equation (3). [Seed packing, Glock et al.](https://doi.org/10.1090/bproc/170) · [Conflict-free hypergraph matchings, Glock et al.](https://doi.org/10.1112/jlms.12899) · [High-girth partial Steiner systems, Delcourt and Postle](https://arxiv.org/abs/2204.08981)

The package proves the ordinary limit needed in Theorem 1.2 by specializing the deletion and packing argument to triple systems. Section 4 proves both directions of the comparison with Ramsey coloring numbers. [Delcourt and Postle](https://doi.org/10.1090/proc/16668) · [Bennett, Cushman and Dudek](https://doi.org/10.37236/12659)

Run `lake build` from this package. The collection verifier checks the theorem links and the transitive axioms of the local declarations, and replays the compiled proofs. [Dependency revisions](lake-manifest.json) · [Collection verifier](../../scripts/verify.py)

The paper authors are Ting-Wei Chao, Xinqi Huang and Hong Liu. This Lean implementation is an independent formalization. The arXiv version and the original Lean code are available under CC BY-NC-SA 4.0. The linked references and software dependencies retain their respective licenses. [Paper and license record](https://arxiv.org/abs/2609.38115v1) · [Collection code license](../LICENSE) · [License terms](https://creativecommons.org/licenses/by-nc-sa/4.0/)

Lean 4.31.0 replayed all 152 modules from the archived source commit. The verifier checked 44 ledger entries and the transitive axioms of every local declaration. The statement index covers all 42 numbered items, including the open Question 5.1. [Verified source revision](https://github.com/william851119/formalized-papers/commit/9ad375f642730b0fbe6d207d5a42abde3f079dab)
