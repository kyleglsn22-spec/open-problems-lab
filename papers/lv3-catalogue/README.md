# Paper draft: small limit cycles in three-species Lotka–Volterra community modules

A draft paper (LaTeX, arXiv style) on the lab's certified catalogue of small limit cycles in 3-species
Lotka–Volterra webs. It is written for ecologists first, with the mathematics stated precisely.

**Status: draft.** Author: Christopher Gilson. No human expert has reviewed the work yet. All cycle counts are
best known lower bounds. The numbers come from [`ledger/lv3-limit-cycles.md`](../../ledger/lv3-limit-cycles.md)
and its linked notes as of 29 November 2026; check the ledger again before submission, because searches are ongoing.

| File | What it is |
| --- | --- |
| `lv3-catalogue.tex` | The paper source (plain `article` class, bibliography inline, no extra files needed) |
| `lv3-catalogue.pdf` | Built PDF of the current draft |
| `reproduce.sh` | Re-runs all 27 certificates cited in the paper (26 three-species plus the four-species one; about 70 s; needs `pip install python-flint mpmath numpy scipy`) |

Build: `pdflatex lv3-catalogue.tex` twice.

Reproduce: from the repository root, `bash papers/lv3-catalogue/reproduce.sh`. Every line should show
`"certified": true`.

Open items before submission are listed in the paper's appendix (references to complete and verify, papers we have
not read, expert check of the hand proofs).
