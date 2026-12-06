# Resume the formalization

Run `git status --short --branch` and read the current package ledger, audit and latest commits. The project keeps downloaded sources and toolchains outside the tracked tree. Recheck the version and SHA-256 before working from a fresh paper download.

```sh
python scripts/verify.py arxiv-2407-14084
python scripts/test_verifier.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

## Next mathematical step

In `Rainbow.Counting`, `Rooted g x` is the type of ordered pairs completing a triangle rooted at x, `Neighbors g x c` is the c-colored neighborhood, and `Edges g c` uses unordered endpoint sets. Define their finite cardinalities t(x), b(x), g(x), R, G and B on a finite graph. Use `factor_injection` with the cardinalities of a product, a dependent sum and a disjoint union to derive

```text
t(x) · ∑ {t(x) + t(y) | y a blue neighbor of x} ≤ g(x) · b(x)² · R.
```

Next enumerate each unordered blue edge exactly once. For integer weights w(x), use `Rainbow.Counting.weighted_edge_bound` to bound the squared sum of edge loads. Take w(x) = M / b(x) for positive blue degree, with M a common positive multiple of these degrees. At an isolated blue vertex prove t(x) = 0 from the first blue edge in `Ordered`. Use both endpoint incidences, the green handshaking identity and `Rainbow.exists_unique_orientation` to obtain T² ≤ 2RGB. These graph-to-sum steps still need Lean proofs.

The entropy proof is a separate chain of source claims. Begin with the joint law of (Δ,u) on finite support and its conditional independent copy over the unordered blue edge. Prove equation (2.1) under T > 0. Preserve the p. 2 coordinate discrepancy and the separate proof of the corrected p. 3 statement. [Coverage ledger](papers/arxiv-2407-14084/coverage.json) · [Other independent tasks](STATUS.md)
