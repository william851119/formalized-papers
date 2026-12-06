# Resume the formalization

Read `git status --short --branch`, the latest commits, and the state of each paper in the catalogue. The rainbow-triangle package contains both the source entropy proof and the earlier counting proof. The audit gives the tested revision. [Proof audit](papers/arxiv-2407-14084/AUDIT.md) · [Source corrections](papers/arxiv-2407-14084/ERRATA.md)

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/test_verifier.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

## Next paper

Continue the independent formalization of *The Nikodym set problem over finite fields* at arXiv:2612.02415v1. The lower bound in Theorem 1.1 concerns weak Nikodym sets over prime powers. Its construction gives genuine Nikodym sets over all sufficiently large primes. Track both quantifier ranges and the reductions to induced matchings. The versioned PDF and source archive are in local source storage. The catalogue retains a link to the external Lean implementation. [Mathematical source](https://arxiv.org/abs/2612.02415v1) · [Catalogue](catalogue.json)

Keep work on the next paper local until its full claim ledger, source review and clean-build audit are complete. Leave the Du–Chao–Yeh graph-polynomial paper until every other paper in the portfolio is finished. Its catalogue entry records the rights review for use when that turn arrives. [Queue](STATUS.md) · [Project instructions](AGENTS.md)
