# Paper draft: Shift graphs have unbounded dichromatic number

`main.tex` is a self-contained LaTeX source (amsart, bibliography inline). Build with

    latexmk -pdf main.tex

or `pdflatex main.tex` twice. On GitHub, the workflow `.github/workflows/erdos761-paper.yml` rebuilds
`main.pdf` in this directory whenever `main.tex` changes on `main` (it can also be run by hand).

Before circulating:
- decide the wording of the AI-assistance acknowledgement (marked `TODO(author)` in main.tex);
- novelty: closest prior work is Soukup, arXiv 1608.06981, Thm 4.5 (infinite cardinals);
  see ../NOTES.md §15 for the literature check.

Scope: Section 7 of the paper lists exactly what is formally verified (see ../*.lean): unboundedness
for every r, the quantitative bound for pairs along n = 2^L (E761Shift.shift_dichromatic_of_lt, added
2026-12-06 after an expert-style review found the 2^k type count), the sparse criterion for TT_n, and the
C4-free examples. The line-digraph theorem and the sparse criterion for general D, the 2^K lifting
lemma and Section 6 are paper only;
Proposition 6.4 rests on computations/cyc_enum.py; Corollary 6.5 cites LPS Ramanujan graphs.
Generalized Mycielski material (embedding, odd-walk obstruction, SAT computations) was removed
from the paper on 2026-12-06 to keep it to shift graphs; it lives in ../NOTES.md §14–17 and
../computations/ as a starting point for follow-up work.
Primary sources checked: Erdős 1979 (Manitoba) and Neumann-Lara 1982 (JCTB); see ../NOTES.md §19–20.
