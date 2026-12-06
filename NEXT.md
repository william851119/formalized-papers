# Resume the formalization

Read `git status --short --branch`, the latest commits, and the state of each paper in the catalogue. The rainbow-triangle package contains both the source entropy proof and the earlier counting proof. The audit gives the tested revision. [Proof audit](papers/arxiv-2407-14084/AUDIT.md) · [Source corrections](papers/arxiv-2407-14084/ERRATA.md)

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/test_verifier.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

## Next paper

Continue Bukh and Chao’s *Digital almost nets*. Compare the journal and arXiv statements, the random construction in §2, and the rank bound and dimension hypotheses in §3. [arXiv v3](https://arxiv.org/abs/2102.12872v3) · [Journal](https://doi.org/10.37236/10791)

Keep work on the next paper local until its full claim ledger, source review and clean-build audit are complete. Leave the Du–Chao–Yeh graph-polynomial paper until every other paper in the portfolio is finished. Its catalogue entry records the rights review for use when that turn arrives. [Queue](STATUS.md) · [Project instructions](AGENTS.md)
