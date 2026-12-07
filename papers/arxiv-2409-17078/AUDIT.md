# Verification of Empty red-red-blue triangles

The target is the nine-page arXiv v3 preprint by Ting-Wei Chao, Zichao Dong and Zhuo Wu, revised on 30 September 2024. The PDF used for review has SHA-256 digest `4781640a57722bbdcfafebf93009a82555eb15678c4ef6c3e0c5af1b9bbab7f2`. Sections 1–3 contain the mathematical text. The final two pages contain the acknowledgments and references. The arXiv record links the preprint’s CC BY-NC-SA 4.0 license. [Version record](https://arxiv.org/abs/2409.17078v3) · [Paper license](https://creativecommons.org/licenses/by-nc-sa/4.0/)

## Scope and fidelity

The ledger contains 25 entries. They cover the three numbered results, all three numbered estimates, the constructions and unnumbered claims, the two extremal questions and Conjecture 1. One entry refutes a pointwise reading of the second introductory observation. The two questions and the conjecture are recorded with their original quantifiers. [Paper-to-Lean index](README.md) · [Claim ledger](coverage.json) · [Source corrections](ERRATA.md)

The plane is the two-dimensional real Euclidean space. The color classes are disjoint. General position excludes collinear triples. Emptiness tests the closed convex hull against the entire input. Theorem 1 is uniform in the blue count. Its two explicit constants are a threshold of five red points and a factor of 1/72. [Definitions](RedBlue/Basic.lean#L11) · [Theorem 1](RedBlue/Main.lean#L44)

The proof orders rays by angle and cuts the circular order at the possible gap of at least a half-turn. In Lemma 3 each occupied gap supplies a short adjacent edge at an end of its blue run. The bisector is constructed through a minimizing red vertex, with the correct red boundary count for either parity. In equation (1) the proof injects the good sectors into cyclic color transitions. The scan and its reflection give the tail bound for equation (3). Repeated apex incidences enter the red counts exactly once per sector, and the corresponding triangle families are pairwise disjoint. [Lemma 3](RedBlue/Lemmas.lean#L43) · [Bisector](RedBlue/Bisect.lean#L13) · [Equation (1)](RedBlue/SectorsSweep.lean#L71) · [Summation](RedBlue/Aggregation.lean#L40)

The introduction uses a quadratic bound for the minimum number of empty triangles. Its independent Lean proof constructs sparse Horton sets at every cardinality. The corresponding lower bound for every balanced coloring of a Horton set in Section 3 uses consecutive pairs in one half and vertices in the other. The only assertion refuted in the ledger is the universal quadratic *upper* bound one could infer from the introduction. The main proof and the Horton-set claim pass the source comparison. Codex agents reviewed the elaborated statements and proof strategy against arXiv v3. Contributors reviewed one another’s modules as well as their own. No human review is recorded. [Sparse configurations](RedBlue/MinimumUpper.lean#L18) · [Horton lower bound](RedBlue/Horton.lean#L71) · [Counterexample](RedBlue/IntroMixedConvex.lean#L74)

## Reproducing the checks

On 7 December 2026, a fresh local copy with an empty paper build directory rebuilt the entire package using Lean 4.31.0, Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` and this collection’s convex-holes package at `4a34e737bb73fc9ca9834965d90e202cdd0ba2b5`. The verifier inspected 62 named declarations, checked the transitive axioms of every declaration in every local module and kernel-replayed all 42 modules. The only axioms permitted were `propext`, `Classical.choice` and `Quot.sound`. It also checked that the refutation has precisely the type of the negated proposition. [Dependency lock](lake-manifest.json) · [Verifier](../../scripts/verify.py)

The repository verifier also passed on the committed source at `44d0db5`, including all 42 kernel replays and the elaborated-statement inspection. [Tested revision](https://github.com/william851119/formalized-papers/commit/44d0db5e3c0ef4efa161292aa9fba805b2b03af4)

Run the following from the repository root.

```sh
python scripts/verify.py arxiv-2409-17078 --fetch-cache --inspect
```
