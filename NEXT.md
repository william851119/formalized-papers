# Resume the formalization

Read `git status --short --branch`, the latest commits, and the state of each paper in the catalogue. The rainbow-triangle package contains both the source entropy proof and the earlier counting proof. The audit gives the tested revision. [Proof audit](papers/arxiv-2407-14084/AUDIT.md) · [Source corrections](papers/arxiv-2407-14084/ERRATA.md)

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/test_verifier.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

## Next paper

Continue Chao and Yu’s *Finite field Nikodym problem for spread line sets* at arXiv:2601.20851v2. Theorem 1.2 assumes algebraic spreadness after a field extension. Check the point and line genericity arguments in §3 and the polynomial vanishing, codimension and incidence estimates in §4. Record Conjecture 1.1 separately from the theorem proved under this hypothesis. [Mathematical source](https://arxiv.org/abs/2601.20851v2) · [Catalogue](catalogue.json)

Keep work on the next paper local until its full claim ledger, source review and clean-build audit are complete. Leave the Du–Chao–Yeh graph-polynomial paper until every other paper in the portfolio is finished. Its catalogue entry records the rights review for use when that turn arrives. [Queue](STATUS.md) · [Project instructions](AGENTS.md)
