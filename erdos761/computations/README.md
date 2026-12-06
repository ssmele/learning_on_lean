# Computations for Erdős 761 (Mycielski graphs, shift-graph embeddings)

Python 3. Needs `python-sat` (CaDiCaL via PySAT) for the fast solver, `z3-solver` for the older
encodings, and `scipy` for `shiftfrac.py`. Run from this directory.

Solvers
- `fastdi.py`: CEGAR search for an orientation with no k-dicolouring. CaDiCaL master over edge
  directions; exact dicolouring check with lazy cycle cuts; counterexample colourings are polished
  (fewer monochromatic edges) before being learned. Also `mycielski_r` (generalized Mycielskian).
- `fastdi2.py`: same, adding automorphism images and several polished colourings per round.
- `dicol.py`, `dicol2.py`: earlier z3 encodings (integer ranks); `verify95.py`: second, independent
  encoding (Boolean precedence with transitivity) used to confirm δ(M^4(C5)) ≥ 3.
- `local.py`: heuristic local search over orientations.

Experiments
- `batch.py`, `randtower.py`, `grow.py`: δ of Mycielski towers (exact search, random orientations).
- `embed*.py`, `levtest.py`, `forced.py`: SAT tests of S(n+1,s) ⊆ M_r(S(n,s)).
- `shiftfrac.py`: fractional chromatic number and odd girth of small shift graphs.
- `oddcyc.py`, `oddwalk.py`: shortest odd cycles / odd closed walks through each vertex of S(n,s).

`logs/` holds the outputs; lines starting `ARCS` are explicit orientations (certificates), e.g. the
orientation of M^4(C5) in `logs/local.log` and `logs/batch_M2^4C5_chi7.log`.
