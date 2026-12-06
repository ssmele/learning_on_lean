# Paper draft: The Erdős–Neumann-Lara conjecture for shift graphs

`main.tex` is a self-contained LaTeX source (amsart, bibliography inline). Build with

    latexmk -pdf main.tex

or `pdflatex main.tex` twice.

Before circulating:
- fill in the author block (marked `TODO(author)`);
- decide the wording of the AI-assistance acknowledgement (also marked `TODO(author)`);
- novelty: closest prior work is Soukup, arXiv 1608.06981, Thm 4.5 (infinite cardinals);
  see ../NOTES.md §15 for the literature check.

Scope: Theorems 1.3, 1.4 and Sections 3–5 are formally verified (see ../*.lean and Section 8).
Section 6 (degree bound, large girth) is paper only: proofs re-checked line by line on 2026-12-06;
Proposition 6.4 rests on computations/cyc_enum.py; Corollary 6.5 cites LPS Ramanujan graphs.
Section 7 (Mycielski graphs) is paper plus computation; the odd-walk bound used after
Proposition 7.2 is numerical only and is stated as conditional.
