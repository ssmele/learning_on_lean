# Erdős Problem 954 (Rosen's greedy sequence): numerical study

This is a study of the upper bound in Erdős Problem 954. The target (`Erdos954.erdos_954.variants.upper`) is that the number of pairs a_i + a_j ≤ x is at most (1 + o(1))x.

**Status:** no proof of either target, and no Lean.

A summary was posted as a DEAD END note (#929806) on Left to Solve: https://lefttosolve.com/p/Erdos954.erdos_954.variants.upper. The exact text is in `forum_note_929806.txt`.

The study builds on notes by dsquirrel (Theorem Star and its t* = 0 barrier), DavidS416 (spacing and contact lemmas) and jgabel27 (atomic self-similar solutions and scans).

## Contents

- `WRITEUP.md`: working notes in discovery order, sections 2.1–2.41.
  - Claims are tagged [P] (proved on paper), [N] (numerical) or [H] (heuristic).
  - Later sections correct earlier ones where noted: see 2.6 → 2.27, 2.17, 2.31 → 2.36 and 2.37.
- `cont/`: the continuum greedy model (`cont.py`), plus the renormalized variant `cont_ss.py` and seed builders.
- `fp/`: the renormalized octave map T_q (`tmapq.py`). It contains the log-periodic search, the Lyapunov screens, the Mellin multipliers, the gap and quadratic-term analysis, and the multi-step and cascade tests.
- Top-level `*.py` and `*.c` files: sequence generation, gap statistics, the echo law, the birth and success statistics, and other analyses.

## Data (not included, regenerable)

The large data files are excluded:
- the terms to 2^36 (`t36.bin`),
- the gap table (`g36.txt`),
- block sums,
- continuum-model outputs (`*.npy`).

Regenerate the terms with the C generators (`gen.c` / `gen2.c`) and the other data with the scripts. Some scripts expect these files in the working directory.
