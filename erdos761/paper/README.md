# Paper draft: Shift graphs have unbounded dichromatic number

`main.tex` is a self-contained LaTeX source (amsart, bibliography inline). Build with

    latexmk -pdf main.tex

or `pdflatex main.tex` twice. On GitHub, the workflow `.github/workflows/erdos761-paper.yml` rebuilds
`main.pdf` in this directory whenever `main.tex` changes on `main` (it can also be run by hand).

Before circulating:
- decide the wording of the AI-assistance acknowledgement (marked `TODO(author)` in main.tex);
- novelty: closest prior work is Soukup, arXiv 1608.06981, Thm 4.5 (infinite cardinals);
  see ../NOTES.md §15 for the literature check.

Scope: Theorems 1.3, 1.4 and Sections 3–5 are formally verified (see ../*.lean and Section 8).
Section 6 (degree bound, large girth) is paper only: proofs re-checked line by line on 2026-12-06;
Proposition 6.4 rests on computations/cyc_enum.py; Corollary 6.5 cites LPS Ramanujan graphs.
Section 7 (Mycielski graphs) is a short remarks section: two proved propositions, one paragraph of
computations (see computations/logs), and the odd-walk bound posed as an open question in Section 9.
Primary sources checked: Erdős 1979 (Manitoba) and Neumann-Lara 1982 (JCTB); see ../NOTES.md §19–20.
