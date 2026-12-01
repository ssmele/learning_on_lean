# Left to Solve submission (Lean 4.33.1)

Single-file version of the disproof for Left to Solve, which checks proofs against
formal-conjectures at the pinned commit `9097e2f9` (Lean 4.33.1, Mathlib v4.33.1).

* `submission/Erdos456.erdos_456.parts.i.lean` — the file to submit (1459 KiB, 29k lines).
  First line `import FormalConjectures.ErdosProblems.«456»`, last line
  `theorem OMA.disproof : ¬ (type_of% @Erdos456.erdos_456.parts.i) := erdos_456_parts_i_disproved`.
* `Flat/` — the same code as one module per original module (generated; builds incrementally).
* `scripts/` — how it is produced:
  * `Deps.lean`: run in `../lean435` to list the declarations the final theorem depends on (`deps435.tsv`).
  * `flatten.py`: copies the needed declarations from LeanLab (goldbach-lean) and `../lean435/Erdos456Work`,
    strips comments, drops unused declarations, expands `notation`, removes module-system syntax and
    attributes the checker forbids, and applies the documented `PATCHES`, `REGEX_PATCHES`, `RENAMES_433`
    and `PATCHES_433` (4.35 → 4.33 API differences). `--target 435` checks the trimming on Lean 4.35.
  * `concat.py`: joins `Flat/` (in `order.txt` order) into the submission file.
  * `check_local.sh`: runs Left to Solve's own `tools/check.sh` and `tools/lint.py` on the file.

Status (checked locally with `check_local.sh`): lint passes and `check.sh` accepts —
"kernel accepted; axioms within propext, Classical.choice, Quot.sound" — in 8 minutes on a 22-core machine
(36 CPU-minutes, 11.4 GB). The file is over the checker's 512 KiB cap, so submitting it needs a
per-problem size exception (`tools/large_proofs.txt`) from the maintainers; the local run simulates one.

Regenerate:

```
python3 scripts/flatten.py --deps scripts/deps435.tsv --leanlab <goldbach-lean>/entries/bombierivinogradov1965 \
  --ours ../lean435 --out . --target 433
python3 scripts/concat.py --src . --out submission/Erdos456.erdos_456.parts.i.lean --header fc
```

The argument is David Turturean's (manuscript: https://www.overleaf.com/read/hqwctkrwwkgx#334083,
his Lean repository with literature results assumed: https://github.com/davidturturean/erdos-456).
Bombieri–Vinogradov, Siegel–Walfisz and their prerequisites come from goldbach-lean
(https://github.com/sthubbar/goldbach-lean, Apache-2.0), whose strong-PNT files are ported from
PrimeNumberTheoremAnd (Apache-2.0); see the header of the submission file.
