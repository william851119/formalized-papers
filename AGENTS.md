# Working in this repository

1. Inspect `git status`, `catalogue.json`, `STATUS.md`, `NEXT.md` and the active package's ledger and audit before editing. Preserve existing work and pins.
2. Identify a work by its stable catalogue ID. Record the exact version, link, byte checksum, source assumptions, definitions, results, constructions, discrepancies and remaining obligations. Keep private material and downloaded sources in ignored local storage.
3. Work in the paper's Lake package. Check upstream definitions first. Keep drafts outside verified modules and classify conditional results against the exact source claim. Before crediting a proof, inspect its elaborated statement, relevant definition bodies, quantifiers, domain and nondegenerate examples.
4. Run `python scripts/verify.py <id>` from the root and run the portfolio verifier before a checkpoint. Run `python scripts/test_verifier.py <id>` after changes to verification. Regenerate README coverage with `python scripts/verify.py --update-status`. Commit the code and record the tested revision and commands in a subsequent audit update.
5. Allow only `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom closure. Record who checked source fidelity. Whole-paper completion requires complete source enumeration, clean-build verification and review of every required claim.
6. Publish only to `william851119/formalized-papers` after checking the GitHub identity, exact push URL and Git transport. Respect branch history. Keep manuscript distribution rights separate from code licensing.
