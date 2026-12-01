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

## Plan: a Left to Solve reduction

Reductions (`reductions/<id>.R<n>.lean`) prove the target from hypotheses H1, H2, …; each Hk becomes a
separately claimable step `<id>.R<n>.Hk` with its own proof file under the same caps. The problem counts
as solved when every step is. Check first whether `Erdos456.erdos_456.parts.i` already has reductions
(take the next free R number), and read the reduction rules in `CONTRIBUTING.md` /
`CONTRIBUTING_AGENTS.md` (the linter refuses trivial hypotheses).

Our proof already uses exactly two external theorems, so the natural reduction is:

* **R (this proof):** `¬ erdos_456.parts.i`, assuming
  * **H1 = Bombieri–Vinogradov, π form** — `LeanLab.PNTPort.BVMax.BVPi`
    (as used in `Goldfeld.lean` via `bvPi`);
  * **H2 = Siegel–Walfisz** — `LeanLab.HeathBrown1985.SiegelWalfisz` (via `siegelWalfisz`).
  The definitions these mention (`piAP`, `piN`, `liD`, `liN`, `psi`, …) must be restated in the file.
  Also used: `psi_sub_thetaAP` (BVMax/Primes.lean) — an elementary lemma, prove it in the file.
* **Step H1, step H2:** proved from vendored LeanLab code (Apache-2.0: keep LICENSE, notices, a
  PORTING.md of changes; credit Steve Hubbard / goldbach-lean). Split further by more reductions if a
  file exceeds the caps (e.g. zero-free region → Siegel → SW; large sieve + Vaughan → BV).

## Next session

1. Read the reduction rules; check existing reductions for 456 (i).
2. Draft the R file: hypotheses H1, H2 stated exactly as LeanLab states them.
3. Backport our ~11.8k lines to 4.33.1 (most began on 4.33; known renames such as
   `prod_le_prod₀` → `prod_le_prod`, module-system headers removed, the opens header inlined).
   Remove double quotes and `notation` (expand `vM`, the sieve-port notations). Shrink below 512 KiB
   (strip comments/docstrings, drop unused lemmas, or split into further reductions).
4. Get R compiling with `tools/check.sh` against the pinned formal-conjectures (`~/fc` is a 4.33.1 checkout).
5. Then plan the H1/H2 steps: trim LeanLab to the declarations actually used, vendor, backport.

Folder layout planned: `erdos456-disproof/lean433-lts/` next to `lean435/`, with `vendor/LeanLab/`
and `scripts/` (vendor transform, concatenation, lint/size check).
