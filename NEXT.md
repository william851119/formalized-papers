# Resume the formalization

Run `git status --short --branch` and read the current package ledger, audit and latest commits. The project keeps downloaded sources and toolchains outside the tracked tree. Recheck the version and SHA-256 before working from a fresh paper download.

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/test_verifier.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

## Next mathematical step

The counting proof of Theorem 1.1 is in `Rainbow.Counting.rainbow_triangle_bound`. Continue with the paper's own proof, starting at §2.1. For T > 0, take Δ uniform on the unordered rainbow triangles. Given its red-opposite vertex x, draw u uniformly from the blue neighbors of x. This generally gives different masses to the pairs (Δ,u). Show that the required neighborhood is nonempty and resample conditioned on the **unordered** blue edge. Handle T = 0 directly.

PFR commit `761a18c8d30f1c0ab88e6b04983d6021c8b24257` pins the same Lean and Mathlib. Its APIs have been source-inspected only. Test a minimal import before adding the dependency. Use `ProbabilityTheory.condIndep_copies'` for the conditional independent copy. Inspect `IdentDistrib.condEntropy_eq`, `chain_rule` and `ent_of_cond_indep` for equation (2.1). [Conditional independence](https://github.com/teorth/pfr/blob/761a18c8d30f1c0ab88e6b04983d6021c8b24257/PFR/ForMathlib/ConditionalIndependence.lean) · [Entropy](https://github.com/teorth/pfr/blob/761a18c8d30f1c0ab88e6b04983d6021c8b24257/PFR/ForMathlib/Entropy/Basic.lean)

For (2.2), package the valid tuple together with its root x. The map sending (x,s) to (x,encode s) is injective on this dependent domain. Apply joint entropy invariance, then subtract the entropy of x by the chain rule. PFR uses natural logarithms. Preserve the source's base-two convention by dividing by log 2. Keep the transposed coordinates on p. 2 distinguished from the correct statement on p. 3. [Ledger](papers/arxiv-2407-14084/coverage.json) · [Independent tasks](STATUS.md)
