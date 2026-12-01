# Porting the Erdős 456 (i) disproof to Left to Solve

Status (1 Dec 2026): `lean435/` holds a complete proof on Lean 4.35.0-rc3 that imports goldbach-lean.
It cannot be submitted to Left to Solve as is. This note records why, and the plan.

## Left to Solve constraints (from `tools/check.sh`, `tools/lint.py` and `VERIFY.md` in open-math-agents)

| Rule | Our state |
|---|---|
| Compiles inside formal-conjectures at the pinned commit `9097e2f9` (`data/catalog.json` → `meta.upstreamCommit`), Lean `v4.33.1`. Upstream formal-conjectures is also on v4.33.1. | Ours is 4.35.0-rc3: backport needed |
| First line `import <problem module>`; further imports Mathlib only | goldbach-lean (LeanLab) must be vendored, not imported |
| Proof file cap 512 KiB; up to 4096 KiB only via a maintainer entry in `tools/large_proofs.txt` | our code 554 KiB, LeanLab 1,733 KiB (~2.3 MB total) |
| 30 minutes to compile the submission, as one sequential file | clean build used ~37 min CPU (12 min wall on 8 cores) |
| Banned: double quotes, `notation`, `attribute`, `elab`, `syntax`, `meta`, `partial`, `axiom`, `macro`, …; `set_option` only numeric `maxHeartbeats`/`maxRecDepth`/`synthInstance.*` with `in` | ours: 58 `"`, 29 `notation`; LeanLab: 48 `"`, 35 `notation`, 28 `attribute`, a few `elab`/`syntax`/`meta`/`partial` |
| Only axioms `propext`, `Classical.choice`, `Quot.sound` | already true |
| Statement guard: proof must have exactly the upstream type | `Check.lean` already shows `FCStatement = Statement_i` by `rfl` |

## What was done instead (1 Dec 2026)

The reduction plan is obsolete: a reduction's `main` must have the form `H1 → … → Hk → target`, so it can
only prove the statement, never its negation. A disproof has to be a single `OMA.disproof` file.

`lean433-lts/` now holds that file: every declaration the final theorem depends on, from LeanLab and from
`lean435/`, flattened into one Lean 4.33.1 file (1,459 KiB, 29k lines) by `lean433-lts/scripts/`. Left to
Solve's own `tools/check.sh` accepts it locally (8 min wall on 22 cores, clean axioms), with the size cap
simulated. Remaining:

1. Timing on a GitHub `ubuntu-latest` runner (`.github/workflows/erdos456-timing.yml`, run by hand) to
   confirm the 30-minute limit holds on the checker's hardware.
2. Ask the maintainers for a size exception (about 2048 KiB in `tools/large_proofs.txt`).
3. Submit.

If the runner is too slow, the first thing to speed up is `goldfeld_ev` (about 7 minutes, serial).
