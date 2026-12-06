# Resume the formalization

Read `git status --short --branch`, the latest commits, and the state of each paper in the catalogue. The rainbow-triangle package contains both the source entropy proof and the earlier counting proof. The audit gives the tested revision. [Proof audit](papers/arxiv-2407-14084/AUDIT.md) · [Source corrections](papers/arxiv-2407-14084/ERRATA.md)

```sh
python scripts/verify.py arxiv-2407-14084 --fetch-cache
python scripts/test_verifier.py arxiv-2407-14084
python scripts/verify.py arxiv-2407-14084 --inspect
```

## Next paper

Start an independent Lean development of *Asymptotically sharp bounds for affine subspace statistics in F₂ⁿ*. Check arXiv:2607.25920v1 against the PDF and TeX checksums in the catalogue. Read the whole source and make a claim ledger, including the conjecture concerning a singleton. For the restriction-rank count in §2.1, quantify over the paper's arbitrary surjective linear map. The catalogue retains the external implementation as a comparison source. [Mathematical source](https://arxiv.org/abs/2607.25920v1) · [Catalogue](catalogue.json)

Keep work on the next paper local until its full claim ledger, source review and clean-build audit are complete. Leave the Du–Chao–Yeh graph-polynomial paper until every other paper in the portfolio is finished. Its catalogue entry records the rights review for use when that turn arrives. [Queue](STATUS.md) · [Project instructions](AGENTS.md)
