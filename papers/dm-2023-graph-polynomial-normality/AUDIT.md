# Verification and sources

The statement index uses the author-supplied, 11-page version of record in *Discrete Mathematics* **346** (2023), article 113303. It covers the 25 decimal-numbered statements, Theorem A and the additional arguments identified in the ledger. Each journal link in the guide is paired with a page reference. [Journal DOI](https://doi.org/10.1016/j.disc.2022.113303) · [Statement ledger](coverage.json)

The source PDF bears a 2022 Elsevier copyright notice reserving all rights. The version reviewed has no ShareAlike grant. The original Lean code is licensed under CC BY-NC-SA 4.0. Mathlib and its dependencies retain their respective licenses. The package contains original mathematical descriptions and a DOI reference to the journal article. [Code license](../LICENSE) · [Publisher sharing policy](https://www.elsevier.com/en-gb/about/policies-and-standards/sharing)

## Reproducing the checks

On December 8, 2026, a source-only package build with Lean 4.31.0 completed 3,234 Lake jobs. Lean’s kernel then replayed all 67 package modules. The audit checked 149 distinct source-to-Lean references across 38 ledger entries, including the refutation of the maximum-degree implication. The package guides passed 123 local link checks. A separate checkout of the exact Git archive repeated the package verification, the transitive axiom checks and all 67 kernel replays. Codex agents compared the Lean statements and their hypotheses with the journal article. [Tested source revision](https://github.com/william851119/formalized-papers/commit/0e5edfedd634824953cdb890d32b20db9d024eb7) · [Statement and proof index](README.md)

The package pins Lean 4.31.0 and Mathlib. An ordinary `lake build` builds the umbrella library. From the collection root, the following command runs the declaration checks, axiom audit and independent kernel replay.

```shell
python scripts/verify.py dm-2023-graph-polynomial-normality --inspect --fetch-cache
```

The audit checks project declarations for dependencies on axioms other than Lean’s standard propositional extensionality, classical choice and quotient soundness. The source index distinguishes author statements, a cited normality theorem, cited conjectures and their counterexamples, and corrections to proof steps. [Verification script](../../scripts/verify.py) · [Dependency lock](lake-manifest.json) · [Errata](ERRATA.md)
