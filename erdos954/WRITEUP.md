# Erdős Problem 954 (Rosen's sequence): structure of the error term

Draft, 1 December 2026. Local only, not shared.

Each claim carries a label:
- **[P]** proved here (short proofs included);
- **[P*]** proved here, modulo a named classical theorem;
- **[N]** exact computation (finite; proves nothing asymptotic);
- **[H]** heuristic.

## 0. Setting and prior work

Let a₀ = 0 and a₁ = 1, and let a_{k+1} be the least n such that the number of pairs i ≤ j ≤ k with j ≥ 1 and aᵢ + aⱼ ≤ n is less than n. Define:
- A(x) = #{k : a_k ≤ x};
- r(n) = #{i ≤ j, j ≥ 1 : aᵢ + aⱼ = n};
- S(x) = Σ_{n≤x} r(n);
- E(x) = S(x) − x ≥ 0;
- Q(z) = Σ_k z^{a_k};
- E(z) = Σ_n E(n) zⁿ;
- r⁺(n), the number of pairs of *positive* terms (i ≤ j, both ≥ 1) summing to n.

Erdős (1977, p. 71) asks whether E(x) = O(x^{1/4+o(1)}). The upper variant asks only for S(x) ≤ (1+o(1))x.

This note builds on earlier work, which it does not repeat:
- Katsurado: contact identities, interval bounds, and the one-step reflected recursion (Left to Solve reduction #124418).
- DavidS416: generating-function identities; "E = O(x^θ) implies A(x) = √(8x/π) + O(x^{θ/2})" with the resulting gap bound; a conditional propagation estimate; strict superadditivity of the sequence.
- jgabel27: an exact scan to 2²⁸ and atomic self-similar obstructions.
- dsquirrel: the scaling-limit reduction, and the barrier in the t* = 0 case.
- The Erdős Problem a Day report (erdosproblemaday.com/report/954): the reflected-walk reformulation and exact data to 10⁸.
- Public data: bitterlemma/erdos-954 (to 10¹⁰) and cubres/erdos-954-computations (audited, to 10¹⁴).
- "Worker 84" (github.com/1337isnot1337/solved-conjectures, issue #1152): continuation results and a close-pairs criterion.

Our own computations run to 2³⁶ ≈ 6.9·10¹⁰ (418,222 terms). They agree with jgabel27's values at 2²⁸, and two independent generators agree to 2³².

## 1. Exact structure

**1.1 [P] Record-low form.** Put W(n) = Σ_{m≤n} (r⁺(m) − 1). Then for n ≥ 2:
- E(n) = max(0, E(n−1) + r⁺(n) − 1);
- n is a term iff E(n−1) = 0 and r⁺(n) = 0;
- equivalently, the terms are exactly the strict running minima of W, and W(a_{k+1}) = W(a_k) − 1.

So E(n) = W(n) − min_{m≤n} W(m). The one-step recursion is Katsurado's H1. The record-low form is a restatement of it.

*Proof.* S(n) = S(n−1) + r⁺(n) + 1_A(n), because the pair (0, n) contributes exactly when n is a term. By minimality, a term n satisfies S_old(n−1) ≥ n − 1 and S_old(n) < n, so E(n−1) = 0 and r⁺(n) = 0. Conversely, if E(n−1) = 0 and r⁺(n) = 0, then S_old(n) = n − 1 < n, so n is a term. ∎

**1.2 [P] Generating identity.**

  Q(z)² + Q(z²) = 2/(1−z) + 2(1−z)E(z)   for |z| < 1.

*Proof.* Σ r(n)zⁿ = (Q(z)² + Q(z²))/2 − 1, where the −1 removes the pair (0,0). Also Σ r(n)zⁿ = (1−z)·Σ S(n)zⁿ = z/(1−z) + (1−z)E(z). ∎

Set V(z) = (1−z)²E(z). Then (1−z)Q(z)² = 2 + 2V(z) − (1−z)Q(z²). Since a_k ≍ k², we have Q(z²) = O((1−z)^{−1/2}), so the last term tends to 0.

## 2. The upper variant reduces to non-oscillation

**2.1 [P] Pointwise bound from the Abel mean.** E drops by at most 1 per step, so E(x+m) ≥ E(x) − m. Summing gives

  V(1 − 1/x) ≥ E(x)² / (2x²) · (1 − 1/x)^{x+E(x)}.

Hence V → 0 implies E(x) = o(x).

**2.2 [P*] Theorem.** The upper variant holds iff lim_{z→1⁻} (1−z)Q(z)² exists. It suffices that the limit exists; its value does not matter.

*Proof.*
- (⇒) If S ~ x then E = o(x), so V → 0 and the limit is 2.
- (⇐) Suppose (1−z)Q(z)² → L. Q has nonnegative coefficients, so the Hardy–Littlewood–Karamata theorem gives A(x) ~ C√x. Then a_k ~ k²/C², so a_{k+1}/a_k → 1.
- E(x) is less than the gap containing x [P: E decreases by at most 1 per step and E(a_{k+1} − 1) = 0]. So E(x) ≤ a_{k+1} − a_k = o(x). ∎

**Consequence.** The difficulty is ruling out log-periodic oscillation of the term density across scales. Uniqueness of the scaling limit (dsquirrel's "Theorem Star") would be one way. Eventual monotonicity of V would be another.

**2.3 [N] Monotonicity of V.** V(1 − 1/X) is strictly decreasing on a grid of 257 points, X = 2¹²…2²⁸ (16 points per octave):

| X | V |
|---|---|
| 2¹² | 3.2e-3 |
| 2²⁰ | 3.7e-4 |
| 2²⁸ | 9.5e-5 |

V^{−1/2} grows roughly linearly in log X, suggesting E/x ≍ (log x)^{−2}. Its detrended rate shows a ~2.5% wiggle with period 7–9 octaves, but that rests on only 1.7 cycles and is inconclusive.

**2.4 [N] No self-sustaining banded states.**
- *Sweep:* we forced the terms into windows [q^k, q^k(1+w)) for 672 pairs (q, w) with q ∈ [1.3, 16].
- *Constraint never slack:* in no case did the constraint stop binding, except in far-from-equilibrium transients.
- *Release:* released at 2²⁰, every candidate decays to ordinary behaviour; max gap/x falls from about 0.2 to about 0.04 over 10 octaves.

This agrees with our earlier smeared-atom and log-periodic seeding runs (`agentB/`), and with jgabel27's negative band fits.

**2.5 [N/H] The upper variant and the scaling limit.**
- *Background (others' claims):*
  - dsquirrel: limit measures ν exist, with H = ν*ν([0,t]) ≥ 2t and H = 2t on supp ν. "Theorem Star" says that if ν is atomless with ν([a,b]) ≤ C√(b−a), then H ≡ 2t. This is claimed proved except in the case t* = 0.
  - jgabel27: atomic self-similar solutions ν_q exist for q ≥ 9/4.
  - DavidS416: a_{k+j} − a_k ≥ j(j+1)/2, which gives ν([a,b]) ≤ √(2(b−a)).
- *Barrier = numerical marginality [H]:* Hölder-1/2 is exactly critical for the echo integral ∫(t−s)^{−1/2}dν(s). Each dyadic shell contributes O(C), so the integral diverges logarithmically, cut off at resolution 1/X in the discrete problem. This is plausibly the same phenomenon as dsquirrel's cubic-vs-Hölder barrier and the ≈1/log x decay of gap/x.
- *Real clusters are far better than Hölder [N].* Let M(w) = max_a #A∩[a,a+w].
  - Inside clusters (w ≲ 2¹⁶–2¹⁹): M(w) ≈ 0.55·√(2w) at every scale, so clusters are locally quadratic, like miniature Rosen sequences.
  - Mesoscopic windows: M(w)/√(2w) falls to ≈ 0.07–0.1. In density units, window counts stay within 1.1–1.7× the smooth density for w ≥ X/2⁷.
  - Largest cluster: 109, 329 and 514 terms at 2²⁸, 2³², 2³⁵. That is o(√X), roughly X^{0.13}.
  - So limit measures look like bounded multiples of the smooth density, not merely Hölder.
- *Proposed split of the upper variant:*
  - (A) Clusters are o(√x): A(x+w) − A(x) ≤ D·w/√x + o(√x) uniformly. Then limit measures satisfy g ≤ D·√(2/(πt)), a class that is compact and invariant under dilation.
  - (B) Theorem Star for that class, including t* = 0. With bounded density the echo integral converges, so the logarithmic barrier is absent. jgabel27 found no atomless counterexample numerically.
  - *Neither is proved.* (A) is linked to the upper variant itself: the obvious bound uses E = O(x) and gives only O(√x).

**2.6 [P-in-limit + N] Extremal-ratio squeeze for limit measures.**
- *Setting:* K is the (compact, dilation-invariant) set of limit measures, F_ν(t) = ν([0,t]) and F₀ = √(8t/π). Put R̄ = max_K F(1)/F₀(1) and R_ = min_K F(1)/F₀(1).
- *Monotonicity [P]:* if F ≤ F̃ pointwise (both nondecreasing), then ∫F(t−u)dF(u) ≤ ∫F̃(t−u)dF̃(u), by symmetry of the pair count. Hence 2R_²t ≤ H(t) ≤ 2R̄²t.
- *Where the extremes sit [P]:* a maximizer and a minimizer can be chosen with the extreme at t = 1 ∈ supp ν, because F/F₀ strictly decreases inside gaps. So H(1) = 2 at both.
- *Two inequalities [P]:*
  - (I) H[F_low](1) ≤ 2, with F_low = max(R_F₀, R̄F₀(1) − ω(1−u)), where ω bounds ν((1−δ,1]);
  - (II) H[F_up](1) ≥ 2, with F_up = min(R̄F₀, R_F₀(1)).
- *Unconditional numbers [N, quadrature] — SUPERSEDED, see 2.27:* with DavidS416's ω(δ) = √(2δ),
  - R̄ ≤ 1.582, i.e. limsup A(x)/√x ≤ 2.53 (compare H1: A(x) ≤ 10√x);
  - R_ ≥ √π/2 ≈ 0.886, which is trivial.
- *Under a density bound D:* R̄ ≤ 1.03, 1.07, 1.11, 1.16, 1.34 for D = 1.2, 1.5, 2, 3, 10.
- *The loop does not close [P].* Bounding the density back in terms of the ratios fails. Excess capacity e ≤ 2(R̄²−1)t lets mass m ≲ (4/(R_c))√(R̄²−1+δ) sit in a window of width δ. That is a √δ concentration for every δ ≫ R̄²−1, no better than Hölder. So the inequalities allow "fractal" √δ concentrations at all scales however close R̄ is to 1. Excluding them is exactly (A).
- *Conclusion:* (A) and (B) do not separate under this method. What is needed is a concentration bound that improves as the measure approaches smooth. Real data has mesoscopic M(w)/√(2w) ≈ 0.07, far inside the allowed region.

**2.7 [N + derivation] The chunk law: clusters are fresh Rosen sequences driven by the deficit.**
- *Derivation:* at a gap end t₀, the old terms' pair sums fill a fraction 1 − d of the needed density. The new terms C pair with the small terms (counting function A(u) ≈ √(8u/π)), so the greedy rule requires ∫A(w−c)dn(c) = d·w. Abel inversion gives exactly

  n(w) = d·√(2w/π)   (density d/√(2πw)).

  This holds as long as the old pairs' density stays below 1.
- *Measured:* for the 12 largest-gap cluster starts at 2²⁶ and 2³⁰ (`starB/chunk.py`), with d taken from the old pairs in [t₀, t₀+w], observed/predicted is 0.86–1.12 whenever the deficit persists (d > 0.2) — 27 window measurements across 19 clusters. The window measurements with d near 0 or negative belong to clusters that have already stopped. Full deficit d ≈ 1 reproduces the maximal window count M(w) ≈ 0.80√w of 2.5.
- *Cluster ends:* a cluster stops when the old pairs' density surges past 1. Pairs of two earlier √-chunks produce a step in pair density of height d₁d₂/2, since the convolution of two inverse-√ profiles is constant.
- *Limit version [P*, by the same Abel inversion]:* at the right end t₀ of a gap where the background pair density is 2 − 2d, any limit measure has density ≈ d·√2·(t−t₀)^{−1/2}/c. This holds in the scaled normalization with small-term profile F₀ = c√u, c = √(8/π).
- *Exact marginality [H]:* let N_c be the number of clusters per octave and W the deficit-window length. Then the terms per octave ≈ N_c·√W should be ≍ √X, and the block spacing ≈ X/N_c² should be ≈ W. These two conditions are identical, so the cluster/block system is self-consistent for every ratio W/X. That is why both directions are hard: the drift of W/X, and hence of chunk mass, is subleading. In data W/X ≈ 2^{−14} at both 2²⁶ and 2³⁰, while max chunk mass/√X falls slowly (0.0067, 0.0050, 0.0028 at 2²⁸, 2³², 2³⁵).

**2.8 [N] The drift: clusters per octave grow linearly in log X.** Over 2¹⁸–2³⁵:
- *Clusters:* the number of gaps longer than X/2¹⁰ in [X,2X] is N_c ≈ 13.5·(log₂X − 12.8), with rms residual 7. It rises 75 → 295 and never decreases between octaves.
- *Max gap:* max gap/X ≈ 0.19/(log₂X − 13.0). The 1/log fit beats a power law (X^{−0.12}) in residual, 0.146 vs 0.172. Both lines vanish near X ≈ 2¹³, as in agent B's fit 1/δ ≈ 8.3(k − 12.7).
- *Coverage:* gaps longer than X/2¹³ cover ≥ 98% of every octave, so terms occupy a vanishing fraction.

So the marginal cluster/block system (2.7) gains a roughly constant number, about 13–16, of clusters per octave. That predicts the upper variant with E(x)/x and gap/x ≍ 1/log x. A proof of the upper variant would follow from:

**Conjecture C (cluster proliferation).** For each fixed η > 0, the number of gaps longer than ηX in [X,2X] tends to ∞. More strongly, it is ≥ β·log X.

C alone does not bound the largest gap. But C together with the chunk law (each cluster's mass ≤ √(2W/π)) is the natural route: everything reduces to showing that the deficit windows W shrink relative to X.

**2.9 [N] Weighted-Rosen collapse.** Define the model where m(n) ≥ 0 terms of weight ε sit at integer n, S(n) = ε²·#pairs + ε·#terms, and m(n) is minimal with S(n) ≥ n (`eps/eps.c`). It reproduces Rosen exactly at ε = 1.
- *Collapse:* at ε = ½ and ¼, to 2²⁶, the cluster count N_c and the max gap/X agree with the original at the same k_eff = log₂(X/ε²), within about ±10%. The number of distinct positions differs by up to 2×.
- *Why — it was expected:* the model is essentially the original binned into blocks of 1/ε² integers, since ε²·pairs ≥ x′ is the binned inequality. So this does not separate "intrinsic continuum drift" from "discreteness drift".
- *What it does show:* the only parameter is the mass granularity, i.e. the number of terms per octave n_oct. N_c ≈ 27·log₂ n_oct − const, and position resolution below the cluster scale is irrelevant.
- *Consequence:* the upper variant is the statement that granularity → 0 forces infinitely many clusters per octave.

**2.10 [N] The drift is intrinsic to the continuum dynamics.** This uses a scale-invariant continuum greedy (`cont/cont.py`):
- *Masses:* term masses are real-valued, in bins of width X/2^R, re-binned every octave. Mass granularity is zero.
- *Pairs:* pairs with the initial segment below X/2^{R−6} use the smooth √ profile analytically. Other pairs are binned (FFT for the past, online for the current octave).
- *Smooth start:* it stays smooth. The density converges to the √ profile within 1.3%, with no gaps.
- *Start from the real Rosen terms below 2²⁰:*

| R | clusters/octave (gaps > X/2¹⁰) | max gap/X |
|---|---|---|
| 13 | 108 → 209 (6 oct.) | 0.026 → 0.014 |
| 15 | 111 → 227 (7 oct.) | 0.029 → 0.011 |
| 17 | 97 → 185 (6 oct.) | 0.022 → 0.015 |
| original Rosen, 2²⁰→2²⁷ | 96 → 192 | 0.027 → 0.014 |

- *Reading the table:* with no granularity and a resolution-independent drift of about 15–17 clusters per octave, the log drift is a property of the scale-invariant continuum dynamics itself.
- *Clusters collapse to atoms:* in the model they become one-bin atoms (density up to 2^R·g₀·…). So the drift lives in the dynamics of atom configurations, i.e. the octave-to-octave map of the limit equations with atoms allowed.
- *Two regimes:* the smooth state is a stable fixed point. The clustered state flows toward it marginally, gaining a roughly constant number of clusters per octave.

**2.11 [N] V as a Lyapunov function, and where it fails.**
- *Continuum model:* V(T) = T^{−2}∫E(t)e^{−t/T}dt is strictly decreasing on a 1/128-octave grid, with 0 increases in 769 steps. This holds from both the Rosen seed and the atomic seed. The relative step is −2.5·10⁻⁴ to −3.8·10⁻³.
- *Real sequence:* the windowed mean excess never increases at full-octave steps (0/19) and increases at 7/76 quarter-octave steps.
- *Term-only form:* in the limit, V decreasing ⟺ D(T) = Σ_a(1 − 2a/T)e^{−a/T} ≥ 0 ⟺ φ(T) = T^{−1/2}Σ_a e^{−a/T} is nonincreasing. The smooth profile gives D ≡ 0. φ ≥ √2 asymptotically (E ≥ 0), so φ eventually monotone ⇒ φ converges ⇒ the upper variant, by 2.2.
- *Caveat [N]:* in the real sequence D(T) changes sign. It is negative at 109 of 449 points on a 1/64-octave grid for T ∈ [2²⁶, 2³³), with |D|/√T ≲ 3·10⁻⁶. The finite-T identity carries the diagonal term (1−z)Q(z²) ~ T^{−1/2}. That term keeps V itself monotone at the scales computed, but it becomes negligible against V′ ~ V/log T asymptotically. So V-monotonicity for the integer sequence is not established, and granularity noise of order 10⁻⁶ competes with it.
- *Candidate theorem:* V is monotone in the continuum dynamics, the octave map of the limit equations. Combined with compactness, that would give Theorem Star for greedy-generated measures, and so the upper variant.

**2.12 [N/H] Amplitude equation.**
- *Gap form of dV/dτ [P]:* with τ = ln T, integrating by parts over gaps gives dV/dτ ∝ −Σ_gaps A_g(2 − t_g/T)e^{−t_g/T}, where A_g = ∫_gap E. So V decreases iff the excess area grows sub-linearly with scale. This is equivalent to the drift and gives no leverage by itself.
- *Two channels [H]:*
  - the echo channel (chunk law) transmits relative amplitude with multiplier exactly 1, so it is marginal;
  - comparable pairs (step height d₁d₂/2) act quadratically.

  This predicts da/dτ = −κa² for a = √V (≈ √(E/x) ≈ gap/x up to constants).
- *Measured [N]:*

| system | 1/√V slope in ln T | κ |
|---|---|---|
| real sequence, 2¹⁴–2²⁸ | 7.96 (rms rel. residual 4%) | local 6.7–7.5 |
| continuum model, Rosen seed | 7.24 | — |
| continuum model, atomic seed (large a = 0.13 → 0.04) | 4.35 | — |

  The equation is consistent across systems at small amplitude, with κ ≈ 7–8.
- *Consequences:* E(x)/x ≈ 1/(κ ln x)² and gap/x ≈ c/ln x. In cluster terms a ≈ 2.6/N_c with dN_c/dτ ≈ 19.5 per e-fold.
- *Puzzle:* if comparable-pair blocks landed at random, they would split deficit windows at a rate ∝ N_c, giving exponential growth of N_c. The additive growth means the blocks avoid clusters, plausibly because of the phase locking of §3. New clusters would then come from global events such as period births, not per-cluster splitting.
- *A proof along these lines needs:* (i) no unstable linear modes about the smooth state (the echo channel is exactly neutral), and (ii) κ > 0 for the quadratic channel, uniformly.

**2.13 [N] Cluster growth is not tied to period births.** N_c(gaps > X/2¹⁰), on a 1/16-octave grid over 2¹⁸–2³⁵, was detrended against the linear fit.
- *No birth alignment:* binned by phase within the 3.25-octave birth cycle, the residual averages vary only by ±3, which is noise level. Half-octave residuals show no bumps at the births.
- *Slow wave instead:* the residual has a slow wave of about ±15 with period ≈ 10 octaves (minimum near 2²⁴·⁵, maximum near 2²⁸). It is the same order as the ~7–9-octave wiggle in V (2.3).
- *Conclusion:* "new clusters come from period births" is not supported. Cluster creation is roughly uniform in log scale, modulated by a long wave.

**2.14 [N] The clusters are sustained by comparable-pair feedback, and Rosen sits inside a proliferation phase.** All runs use the continuum model from the Rosen seed at 2²⁰, R = 14, for 8 octaves (`cont/cont.py`, args 6–7).
- *Smoothing partner bands:* pair interactions see the smooth √ profile instead of the actual mass, for partners in a band:

| band smoothed | κ | N_c |
|---|---|---|
| none | 8.5 | 102 → 188 |
| [X/2, X) | 131 | → 1: fully smooth after 8 octaves |
| [X/4, X/2) | 43 | — |
| [X/16, X/4) | 18 | — |
| [X/1000, X/16) | 18 | — |

  Structure at comparable distances sustains the clusters. Left alone the dynamics relaxes fast, κ ≈ 130, so the observed κ ≈ 8 is the residual of a near-cancellation.
- *Scaling the partner deviation by λ:* H = smooth + λ(actual − smooth).

| λ | 0.9 | 1.0 | 1.05 | 1.1 | 1.2 | 1.4 | 1.7 |
|---|---|---|---|---|---|---|---|
| κ | 10.7 | 8.5 | 11.3 | 2.9 | 1.3 | −0.95 | −2.8 |

- *Transition at λ* ≈ 1.25–1.3:*
  - Below it is a proliferation phase: N_c grows and gaps → 0, so the upper variant holds.
  - Above it is a coarsening phase. At λ = 1.7, N_c falls 48 → 28 and max gap/X rises 0.05 → 0.11, so macroscopic gaps persist and the upper variant would fail.
- *Margin:* Rosen (λ = 1) lies about 20–25% inside the proliferation phase.
- *Reformulation:* the upper variant becomes a gain bound. The comparable-pair self-regeneration gain is ≈ 1/λ* ≈ 0.77 < 1. That is a strict inequality with room, unlike the marginal amplitude equation, and it is the natural target for a rigorous estimate.

**2.15 [N] κ as a function of feedback strength, and a correction.**

| λ | 0 | 0.5 | 0.75 | 0.9 | 1.0 | 1.1 | 1.2 | 1.4 | 1.7 |
|---|---|---|---|---|---|---|---|---|---|
| κ | smooth at once | 79 | 36 | 9–11 | 8.5 | 2–3 | 1.5 | −1 | −3 |

- *Shape:* κ(λ) decreases smoothly but not linearly, crossing 0 at λ* ≈ 1.3.
- *Correction to 2.14:* the margin is in parameter space, not in a contraction constant. The per-octave amplitude gain is 1 − κ·a·ln 2. At λ = 1 that is ≈ 0.93 at a ≈ 0.012, and it tends to 1 as a → 0. So no fixed-norm contraction (gain ≤ c < 1) can hold. The decay is genuinely second order, and a proof must establish the sign of the quadratic coefficient κ.
- *What the λ-scan shows:* that sign is robust, since κ(1) is far from the transition. It is not an accident of fine tuning.

**2.16 [N] Global attraction, and Conjecture L.**
- *Minimal clustered seeds:* N evenly log-spaced √-chunks per octave, N = 2–32, chunk width 10% of the period. Even 2/octave fragments at once into about 40 gaps per octave. κ ≈ 4–7 in every case.
- *Very coarse seeds:*
  - one chunk per 2, 3 or 5 octaves (a ≈ 0.12–0.21, max gap up to 0.43X);
  - a decays at every step, e.g. 0.207 → 0.074 over 6 octaves for the 5-octave seed;
  - κ(a) ≈ 2–4 at a ≈ 0.1–0.2, rising to 7–8 at a ≈ 0.01.
- *No coarsening basin* was found at λ = 1.
- *V strictly decreasing at 1/64 octave* in every true-dynamics run (λ = 1): the Rosen, atomic, N = 2–32 and coarse seeds, plus the band-smoothed and λ < 1 runs. That is 0 increases in about 4,000 steps, with V spanning 10⁻⁵–4·10⁻². It fails only for λ ≥ 1.1, in the approach to the transition.

**Conjecture L.** For the continuum greedy, from any admissible initial segment, V(T) = T^{−2}∫E(t)e^{−t/T}dt is nonincreasing. Equivalently, the Laplace-smoothed normalized count φ(T) = ∫₀^∞ R(uT)√u e^{−u}du is nonincreasing, where R(t) = F(t)/√t.

Conjecture L for limit measures, together with compactness, gives Theorem Star for greedy-generated measures and hence the upper variant (2.2, 2.11). Sufficient condition: R itself nonincreasing. That is false pointwise, since R rises inside clusters, so the averaging is essential.

**2.17 [N] Conjecture L is false in general. The smooth state is linearly stable, and clustered states form a separate slow attractor.** All seeds are smooth below 2²⁰ with one admissible defect: the mass of [lo,hi]·X₀ is moved into a √-chunk at lo·X₀, so E ≥ 0. V counts the seed's own excess (`cont/defect.py`).

| seed | moved mass / octave mass | V trajectory | N_c |
|---|---|---|---|
| [0.69,0.70], [0.699,0.70], [0.6999,0.70] | ≲ 1.4% | 4·10⁻⁵ → 2·10⁻⁸ over 7 octaves (V ∝ T^{−1.9}, exponential in τ) | 0 throughout |
| [0.6,0.7] (adm1) | ≈ 10% | 3.8·10⁻³ → 8.6·10⁻⁵ at 2²⁴, then **up** to 1.1·10⁻⁴ | 2 → 291 → 187 |
| [0.85,0.99] (adm3) | — | min 1.0·10⁻⁴ at 2²³, then up to 1.7·10⁻⁴ | 2 → 206 → 160 |
| [0.3,0.5] (adm2) | — | monotone decrease to 7·10⁻⁴ | → 106 |

- *Small defects:* they decay fast and leave no clusters. The smooth state is linearly stable.
- *Large defects:* they nucleate a full cluster state, i.e. the instability is subcritical. That state has V ≈ 1–2·10⁻⁴ and N_c ≈ 160–190, the same as the Rosen-seeded run at that scale. Coarse seeds decay down onto it, and defects rise up onto it, so it is an attracting slow manifold, parametrized roughly by N_c, with drift dN_c/dτ > 0.
- *Consequence:* V is not a global Lyapunov function. The refined target is **Conjecture L′:** V is nonincreasing along trajectories on the cluster manifold, in particular along eternal ones (the limit measures K). Numerically: the real sequence has 0/1024 increases on a 1/64-octave grid over 2¹²–2²⁸.
- *Open question:* individual Rosen clusters carry only about 0.4% of an octave's mass, below the single-defect threshold of a few percent. The cluster state is therefore sustained collectively (see 2.14), not by single large defects. Whether the manifold reaches the smooth state's basin at small a, which would mean eventual faster-than-log convergence, is unknown. Granularity (the discrete problem) may keep re-seeding it, cf. the lattice-seed instability in §3.4.

**2.18 [N] No collapse over 20 octaves.** This is the continuum model, Rosen seed, R = 13, from 2²⁰ to the equivalent of 2⁴⁰.
- N_c grows steadily from 108 to 392, about 15 per octave, and max gap/X falls from 0.026 to 0.006. There is no sudden collapse to the smooth basin.
- V decreases from 2.3·10⁻⁴ to 1.2·10⁻⁵, with 1 increase in 512 steps of 1/32 octave.
- The effective κ over the whole range is ≈ 21, larger than the 7–8 measured at a ≈ 0.01. Since κ(a) ≈ 2–4 at a ≈ 0.1–0.2, κ grows as a shrinks, so the decay may be somewhat faster than 1/log at small amplitude. Caveat: at R = 13, gaps > X/2¹⁰ are only 8 bins, so resolution may contribute.

**2.19 [N] The cluster manifold is not low-dimensional.** Over 112 post-relaxation octaves from 16 runs:
- *Not a function of N_c:* the octave-mean excess V_o ~ N_c^{−1.84}, with rms log scatter 1.17 (a factor of about 3).
- *Second moment does better:* using Σg²/X² instead reduces the scatter to 0.75. The per-gap excess area/g² has median 0.057 (IQR 0.039–0.077).
- *History dependence:* that ratio varies 0.02–0.13 between runs, and coarse seeds keep steeper excess profiles.
- *Conclusion:* there is no 1–2-parameter reduction of the octave map.

**2.20 [N] Bistability and nucleation thresholds in the continuum model.**
- *Single defect* in a smooth state, admissible: ≤ 10.4% of an octave's mass decays to exactly zero excess within one octave and stays zero for 14 octaves. 14.7% nucleates the cluster state after 4 octaves; 21% after 3 octaves.
- *Distributed perturbation:* mass = α·Rosen(<2²⁰) + (1−α)·smooth.

| α | 0.01 | 0.05 | 0.07 | 0.085 | 0.1 | 0.15–0.75 |
|---|---|---|---|---|---|---|
| outcome | smooth, 12 octaves | smooth, 12 octaves | nucleates after 5 oct. | after 3 oct., erratic | after 2 oct. | ≤ 1 oct. |

  The incubation grows as α ↓ α* ≈ 0.05–0.07. Individual Rosen clusters (≈ 0.1–0.4% of octave mass) are far below the single-defect threshold, yet collectively they nucleate. All supercritical runs converge to the same manifold.
- *Picture:* the continuum dynamics is bistable, with the smooth fixed point and the cluster manifold separated by a finite-amplitude threshold. Rosen, being fully granular, starts deep in the cluster basin. The upper variant then rests on the slow drift along the manifold (N_c ↑, V ↓), not on attraction to the smooth state.
- *Caveat:* the model treats all mass below X/2^{R−6} as the smooth core. Seed structure therefore stops acting through the echo channel after about R − 6 octaves, which may bias thresholds and incubation times. The drift results were R-independent (2.10).

**2.21 [N] Thresholds versus feedback strength, and a resolution artifact.**
- *Threshold shifts with feedback:* the dilution at which nucleation takes about 5 octaves is α ≈ 0.10, 0.07 and 0.05 at λ = 0.8, 1.0 and 1.2. So α* ∝ λ^{−1.6…−1.9}, and the bistability threshold and the λ-transition are linked through the feedback strength.
- *Apparent collapse:* at R = 13 and λ = 0.9 the manifold collapsed after about 15 octaves (N_c 380 → 5).
- *Artifact:* at R = 15 it does not collapse (N_c → 400–470, excess ≈ 1.5·10⁻⁵). The collapse occurs when clusters approach the bin scale. No evidence that the manifold terminates.

**2.22 [N] On the real attractor the state is effectively one-parameter.** For 2²⁰–2³⁵, among gaps > X/2¹⁰:
- *Stationary shape:* the normalized gap distribution has CV ≈ 0.5, median ≈ 0.95, p90 ≈ 1.7, p99 ≈ 2.4, and big gaps cover ≈ 96% of the octave.
- *Two drifting quantities:*
  - N_c ≈ 13.5(log₂X − 12.8);
  - the relative excess height h = median(E_max/g) falls from 0.087 to 0.039, with 1/h ≈ 0.94(log₂X − 7.8).
- *Link:* N_c·h ≈ 8–11.5, roughly constant, so h ≈ 10/N_c. Then V ∝ h/N_c ∝ N_c^{−2}, consistent with a = √V ∝ 1/log X.
- *Reconciling with 2.19:* the earlier "not low-dimensional" result came from transients after unusual seeds. On the attractor the reduction is to one number, N_c, with a constant birth rate dN_c/d(log₂X) ≈ 13.5.

**2.23 [N] Memory depth: the cluster state needs exactly two octaves of structured partners.** Partners below X/2^m are made smooth (R = 14, Rosen seed, 12 octaves):

| m | outcome | N_c |
|---|---|---|
| 1 (only [X/2,X) structured) | collapses to smooth within about 5 octaves | 212 → 1; excess 1·10⁻⁴ → 4·10⁻⁸ |
| 2 | sustained | 136 → 320–430; excess plateau ≈ 3–5·10⁻⁵ |
| 3, 4, 6 | sustained, slower drift | 113 → 361, 104 → 314, 110 → 237 |

- *Refutation:* the hypothesis "N_c ∝ number of structured partner octaves" is refuted. The drift needs no deep history, and is faster with less memory.
- *Minimal model:* the minimal self-sustaining dynamics is a two-octave map, in which octave k is built from pairs with structured partners in octaves k−1 and k−2.

**2.24 [N] One effective feedback gain, and positivity excludes coarsening.**
- *Memory and λ trade off:* with only one structured partner octave (m = 1), which collapses at λ = 1:
  - λ = 1.3 collapses at octave 8;
  - λ = 1.6 is declining by octave 10;
  - λ = 2.0 is sustained (N_c 84 → 254, about 17 per octave).

  So memory depth and λ act through a single effective gain G. As G ↓ the drift rate dN_c/dτ rises until clusters dissolve into smooth. As G ↑ the drift slows, stopping at λ* ≈ 1.3 and turning into coarsening.
- *λ > 1 is unphysical:* gaps cover ≈ 96% of each octave with partner mass 0, so H_s + λ(H − H_s) is negative there for λ > 1. The coarsening phase found at λ ≥ 1.4 is reached only through negative partner mass.
- *Positivity-respecting amplification is inert:* amplifying positive deviations by λ = 1.5, 2.5 or 4 with mass conserved per partner octave leaves the proliferation drift unchanged (N_c ≈ 100 → 200–230). In the model clusters are already single-bin atoms, so this is nearly the identity map.
- *Every positive start tested stays in the proliferation phase:* coarse, atomic, chunked, defect and diluted seeds.
- *Candidate mechanism for a proof:* the real system sits at the positivity boundary in gaps (deviation = −H_s, gaps completely empty). Coarsening needs anti-correlation beyond that. So a proof could aim at an inequality expressing "the deficit of pair density caused by empty partner regions is at most what positivity allows", and show that this caps the effective gain below the coarsening threshold.

**2.25 [N] Chunk amplitude d ≤ 1 (positivity) separates the phases; the deficit decays like 1/N_c.**
- *Continuum, λ = 1:* every fill has r_old ≥ 0, so d = 1 − r_old ≤ 1 exactly. The mean d falls 0.42 → 0.27 over 4 octaves.
- *Above λ = 1:* the fraction of fills with d > 1 ("super-chunks", impossible for a positive measure) is 1–13% at λ = 1.2, 18–20% at 1.4 and 24–34% at 1.7. The mean d rises to 0.6–0.84, and max d reaches 2.6. Coarsening coincides with frequent super-chunks and mean d ≳ 0.6.
- *Real sequence:* the median burn rate at gap ends (a deficit proxy) falls 0.18 → 0.063 over 2¹⁸–2³⁵, and the median build rate falls 0.30 → 0.115. N_c·(burn rate) ≈ 13–20, roughly constant. So the pair-density deviation inside gaps scales as δ ≈ c/N_c, consistent with h ≈ 10/N_c (2.22).
- *Two-part structure for a proof [H]:*
  - (i) Small amplitude: the transmission of δ is marginal at linear order, and decay comes from a quadratic coefficient of definite sign (κ > 0), giving δ ~ 1/log X. Positivity is irrelevant here.
  - (ii) Large amplitude: coarsening needs super-chunks (d > 1), which positivity of the pair density forbids. This is plausibly why no positive start coarsens.

**2.26 [N] The coarsening phase is unreachable for positive measures.**
- *Clipped runs:* at λ = 1.7 and 2.5, with the amplified partner density clipped at 0 and mass conserved per partner octave, the system proliferates (N_c 103 → 225, max gap/X 0.024 → 0.013). It does not coarsen as the unclipped λ = 1.7 run does (N_c 48 → 28). All fills have d ≤ 0.82 and mean d ≈ 0.25.
- *Why clipping is nearly the identity:* the real state is extremal. Gaps are completely empty, which is the positivity floor, and clusters are maximally concentrated (single-bin atoms in the model). So any positivity- and mass-respecting amplification of its structure returns essentially the same partner measure. The test confirms saturation rather than giving independent causal evidence.
- *Interpretation:* the effective feedback of a positive cluster state is already at its maximum for its geometry, and that maximum lies in the proliferation phase. Coarsening (λ* ≈ 1.3) needs "emptier than empty" gaps.
- *Proof target (ii), stated cleanly:* for positive measures built from √-chunks of amplitude d ≤ 1 with empty gaps, the effective gain is below the coarsening threshold.

**2.27 [P + correction] Errata: the spacing lemma's range, the squeeze, and the chunk identity.**
- *Range of DavidS416's lemma:* a_{k+j} − a_k ≥ j(j+1)/2 holds only for **k ≥ j**, i.e. windows containing no more terms than precede them. It fails near the origin: a_3 = 5 < 6. In the limit, ν([0,δ]) = √(8δ/π) > √(2δ).
- *Squeeze corrected:* 2.6 applied the window bound everywhere and dropped the atom at 0 in the quadrature. Corrected (`starB/squeezeV.py`):
  - the envelope F(1) − √(2(1−u)) is used only where F_low > √(2(1−u)), which excludes the alternative branch;
  - this gives R̄ ≤ 1.2532, i.e. limsup A(x)/√x ≤ 2.000 in the limit framework, with R_ pinned at the trivial √π/2;
  - the value 2 is just A(x/2)²/2 ≤ R(x) = x at a contact, so the squeeze adds nothing beyond the trivial bound;
  - adding superadditivity (F subadditive) changes nothing.
- *Chunk inequality is an identity:* for terms t₀ < t < 2t₀, Σ_{c∈A∩(t₀,t]} A(t−c) = (t − t₀) − P_old(t₀,t], where P_old counts pairs of terms ≤ t₀ with sum in (t₀,t]. This is the contact-shell balance; checked on 35,400 windows. Hence d ≤ 1 is automatic.
- *Abel step doesn't follow:* the identity constrains only term positions. Counting alone permits ~w^{2/3} terms in a window via a late burst. The sharp √(2w/π) profile does **not** follow from it, so the chunk law is not a theorem.

**2.28 [N] The renormalized octave map has no non-smooth attractor (log-periodic test of Theorem Star at t* = 0).**
- *Why this is the right test:* complementarity solutions are essentially greedy, since chunk starts and ends are forced. So a log-periodic solution (period p octaves) is a fixed point of the renormalized map T_p: rebuild the entire past as the self-similar extension of the last p octaves, then greedy-fill the next octave (`cont/cont_ss.py`, SS = p).
- *Flip instability:* undamped, T₁ has a flip instability at the smooth fixed point. A mass deficit is copied into the whole past, so swings grow (mass/F₀ 0.96 ↔ 1.00 → 3.2 ↔ 7.4, alternate octaves empty). This is an artifact of renormalization. Damping (unit cell ← 0.7·old + 0.3·new) keeps the fixed points and removes it.
- *Damped T₁ from Rosen:* N_c 108 → 371 → 50 → 0. The cell fills completely by iteration 28, with density/g₀ ∈ [0.91, 1.09], i.e. converges to smooth.
- *Damped T₁, T₂, T₃ from coarse seeds:* one chunk per octave, or the 4-octave atom seed. All proliferate (N_c 19 → 270–360, max gap/X 0.35 → 0.005–0.013) within 30 iterations, the same route the real dynamics takes. T₂ from Rosen reached near-smooth at iteration 24, then re-excited (N_c 352), possibly a flip mode of period 2.
- *Single-chunk ansatz:* directly solving H = 2t on [1, 1+w] with q = 4 (`logper/lp.py`) has no atomless solution. Least squares drives the density to spikes (ρ up to 87) and zeros, i.e. toward atoms, which is consistent with jgabel27/dsquirrel.
- *Conclusion [N]:* no attracting non-smooth log-periodic solution in any test. Unstable ones are not excluded.
- *Interpretation:* the proliferation drift of the real sequence and the t* = 0 case of Theorem Star are the same phenomenon. Path (ii) of 2.25 ("positivity forbids coarsening") is therefore not a separate route. jgabel27's ν_q are positive and coarse but atomic, so the true obstruction is local √-regularity (dsquirrel's point), not positivity. In the continuum model, super-chunks (d > 1) are a local-regularity violation of exactly this kind.

**2.29 [N] Search for log-periodic solutions at general dilation q: the smooth one is the only one found.**
- *Map:* `fp/tmapq.py` is the renormalized greedy map T_q on a unit cell [1,q), with the past equal to the self-similar extension q^{−j/2}U(q^j·) at every depth. It includes pairs within the cell, which matter for q > 2. Smooth is a fixed point for every q to within discretization (residual 0.2–1.4% at NB = 2048, mass within 0.1%).
- *Root finding fails:* deflated Newton–Krylov and Anderson (deflation away from smooth) did not converge from 15 chunk seeds (30 attempts). Expected, since T has threshold discontinuities, so this is inconclusive on its own.
- *Orbit search:* damped orbits at q ∈ {2, 2.25, 2.5, 3, 3.5, 4, 5, 6}:
  - starts: single √-chunks of width 0.002–0.3 of the cell (w = 0.002 mimics jgabel27's atomic ν_q), and 48 random seeds with 1–11 chunks, random masses ±30% and damping β ∈ [0.15, 0.5];
  - every orbit converges to smooth (distance < 2%) in 12–55 iterations;
  - along every orbit, ‖T(U) − U‖ ≥ 0.75‖U − U₀‖ whenever ‖U − U₀‖ > 5%, so there are no slow regions and no sign of saddle fixed points;
  - near-atomic seeds are not reproduced: the greedy replaces an atom by a √-chunk, N_c rises 1 → 15–27, then the state fills.
- *Not a uniform contraction:* one undamped step has a median contraction of 0.3–0.6 in sup-CDF and L² norms, but the maximum exceeds 1 (up to 1.7 for q ≤ 2.5). A naive contraction proof fails in these norms.
- *Reading:* within greedy-generated measures there is numerically no non-smooth log-periodic solution for any q tested. dsquirrel's linearization (positive Mellin real part) excludes them near smooth. These runs give evidence that none exist far from smooth either.
- *Remaining gap for t* = 0:* non-periodic pasts, i.e. the real proliferation drift, where the past is not renormalized and stays rough. That is exactly why the real dynamics is ~1/log slow while T_q converges in ~30 steps.

**2.30 [N] The pair-count excess is not a Lyapunov function for T_q.** Φ(U) = ∫₁^q |H_U(t) − 2t| dt/t² (`fp/lyapf.py`, FFT pair counts) over 60 random seeds × 8 undamped steps. The one-step ratio of Φ − Φ(smooth) has median 1.04 / 0.58 / 0.51 for q = 2 / 3 / 4, and Φ increases in 53% / 30% / 30% of steps, with the ratio reaching 10–15. Orbits still converge, so the decay is not monotone in this functional: overshoot then recovery, as with the flip mode. A Lyapunov proof needs a different functional, or one that measures a multi-step or damped map.

**2.31 [N] A near-Lyapunov functional for the renormalized map: oscillation of F/F₀ in log scale.**
- *Screen of candidates* (`fp/lyap2.py`, `fp/sobolev.py`; 1,500–2,000 one-step tests each, random chunk seeds, q = 2–6). Columns: share of steps where the functional increases; worst one-step ratio.

| functional | increases | worst ratio |
|---|---|---|
| \|H − 2t\| excess | 30–53% | 10–15 |
| same, damped map | 11–20% | 1.9–7.8 |
| two-step excess | 6–46% | 2.7–37 |
| one-sided surplus / deficit | 8–28% | up to 79 |
| Mellin L², low modes only (k ≤ 6) | 2/1500 | 1.02 |

- *The Mellin spectrum shows a forward cascade* (`fp/mellinK.py`, `fp/mellinNB.py`). The one-step mode ratio |c_k(TU)|/|c_k(U)| is ≈ 0.1–0.3 for k ≤ 8 and rises with k. At NB = 4096 it is > 1 for k ≳ 40 (1.2–1.8 at k = 48–96), so this is not a grid artifact. Each step moves discrepancy from coarse to fine log-scales; this is cluster proliferation in spectral form.
- *Negative-Sobolev norms Σ_{k≥1}|c_k|²/(1+k²)^s, q = 2 / 3 / 4:*
  - s = 1/2 fails (up to 25% increases);
  - s = 1: 0/250, 1/250 and 0/250 increases, worst ratio 0.88, 1.05, 0.66;
  - s = 1.5–2 is similar;
  - including the mean mode k = 0 breaks monotonicity, since k = 0 is the flip mode.
- *Real-space form:* let R(τ) = F(q^τ)/F₀(q^τ) over one log-period. The L² oscillation ‖R − mean R‖₂ decreases in 1,997 of 2,000 steps (q = 2, 2.5, 3, 4, 6). Its median ratio is 0.20–0.36 and its worst is 0.77–0.93, except q = 2, where 3 increases reach 1.23. With the mean kept, 4–21% of steps increase.
- *Conjecture Λ [H]:* for the renormalized greedy map, there is c < 1 such that ‖osc R(TU)‖ ≤ c‖osc R(U)‖ + C·|mean R(U) − 1|, with the mean controlled separately as a damped flip mode. Then log-periodic solutions are smooth, which is the periodic subcase of Theorem Star at t* = 0.
- *Why this functional is natural:* R is exactly the counting ratio A(x)/√(8x/π) on which the upper variant hinges (2.6). An L² version of a contraction for its log-oscillation is the right shape for a Mellin/Parseval proof using dsquirrel's linearization (positive Mellin real part). The forward cascade means a proof must use the H⁻¹ (cumulative) level, not the density level.

**2.32 [N] Linear multipliers at the smooth fixed point; the cascade is nonlinear.**
- *Exact linear response* (`fp/linmult.py`): near smooth every bin stays filled, so T_q is affine. Perturb U₀ by ε·U₀cos(ξ_k ln x + φ) and read the response at Mellin mode k.
- *Mean (flip) mode:* λ₀ is real and negative, −1.26 / −0.96 / −0.78 / −0.59 / −0.40 at q = 2 / 2.5 / 3 / 4 / 6, roughly −0.57/(√q − 1). It is unstable (|λ₀| > 1) for q ≲ 2.45, which is exactly the flip instability of the undamped q = 2 map seen in 2.28 and in the three q = 2 increases of 2.31. In those, a near-smooth state (85–94% filled, osc ≈ 0.002) went to 9–12% filled in one undamped step while the mean jumped.
- *Oscillating modes:* |λ_k| ≤ 0.10 for all k ≥ 1 and every q. Values are ≈ 0.08–0.10 at k = 1, ≈ 0.04 at k = 2, decaying like 1/k to < 0.005 for k ≥ 24.
- *Linear Conjecture Λ holds numerically,* with contraction factor 0.1. This matches dsquirrel's positive-Mellin-real-part linearization.
- *The cascade is nonlinear:* linearly the high modes are the most damped, so the forward cascade of 2.31 is a nonlinear effect. Gaps (unfilled bins) create sharp √-chunk edges with broadband Mellin content. The proof difficulty therefore sits entirely in the nonlinear, gap-forming regime. A proof of Λ would need the H⁻¹ (cumulative) level to absorb that broadband content.

**2.33 [N] Gap-edge injection: single gaps are harmless; large ratios come from the mean mode.**
- *Single gap* (`fp/gap1.py`): smooth cell, mass on [a, a+g] moved into a √-chunk at the gap end, one step of T_q, the discretization floor osc(TU₀ − U₀) ≈ 2–6·10⁻⁵ removed, q = 2, 3, 4. The ratio B/A of the oscillation of F/F₀:
  - ≈ 0.00–0.05 for g ≤ 0.03 (linear regime);
  - grows roughly ∝ g up to g ≈ 0.3;
  - **saturates at 0.3–0.48 for g = 0.3–0.75** (gaps covering most of the cell), at all positions tested.
- *Two equal gaps* (g = 0.05–0.2, separation 0.02–0.4, q = 3 and 4): B/A ≤ 0.34. That is mildly superadditive, up to ≈ 2× the larger single-gap ratio, but far below 1.
- *Random seeds* (800 steps, q = 3 and 4), sorted by |mean(R) − R₀|/osc:

| \|mean\|/osc | max B/A, q = 3 | max B/A, q = 4 |
|---|---|---|
| < 1 | 0.71 | 0.45 |
| 1–5 | 0.81 | 0.77 |
| > 5 | 0.94 | 0.69 |

  Every ratio above 0.6 has a dominant mean deviation (median |mean|/osc ≈ 5.4, versus 1.7 overall).
- *Refined Conjecture Λ [H]:* osc R(TU) ≤ c·osc R(U) + C·|mean R(U) − 1|, with c ≈ 0.5 (gap geometry alone) and the mean handled as a separate damped scalar (λ₀ ≈ −0.57/(√q − 1) linearly).
- *Plan for a proof:*
  - (a) the linear part: Mellin multiplier ≤ 0.1, as in 2.32;
  - (b) a single-gap estimate: the injection from one gap of relative size g is ≤ ½ of the H⁻¹ discrepancy it represents;
  - (c) near-additivity over gaps;
  - (d) the scalar mean recursion.

**2.34 [N] The nonlinearity is the quadratic self-pair term crossing the margin 1 − r₀.**
- *Not clipping:* clipping the linear response does not reproduce the greedy (`fp/clipt.py`). At q = 3, g = 0.2 the linear response is positive everywhere (≥ 0.28·U₀), yet the greedy leaves 54% of the next cell empty. Clipped-linear ratios stay ≤ 0.10, while the greedy gives 0.16–0.39.
- *Split of the old-pair density* r_old in the next period (`fp/quad.py`), with σ the perturbation of the past:
  - r₀: smooth–smooth pairs; max ≈ 0.78 (q = 3) and 0.73 (q = 4);
  - cross: 2ν₀*σ, always ≥ 0 here, ≤ 0.33 for g ≤ 0.45;
  - quad: σ*σ, signed: the chunk–chunk surplus minus the gap deficit.
- *Threshold:* gaps form, and the ratio jumps from ≈ 0.01–0.02 to 0.16–0.39, exactly when max(r₀ + cross + quad) > 1.
  - q = 3: g = 0.2 → 1.03 → B/A 0.16, while g = 0.1 → 0.78 → 0.01;
  - q = 4: g = 0.2 → 0.74 → 0.02, while g = 0.3 → 1.18 → 0.23.
- *Which term trips it:* r₀ + cross alone stays below 1 for g ≤ 0.45. The trigger is the quadratic term, the chunk law's d₁d₂/2 pair surplus from 2.7.
- *Picture:* the smooth state has a finite nonlinear stability margin 1 − max r₀ ≈ 0.22–0.27. Perturbations whose self-pair surplus stays inside it behave linearly (contraction ≤ 0.1). Larger ones open gaps, and the injection then saturates at B/A ≈ 0.3–0.4. This is the mechanism behind the single-defect nucleation threshold of 2.20, and it is dsquirrel's cubic term ∫(δ*σ)dσ seen dynamically.
- *Piece (b), restated:* bound the contraction loss caused by the region where r₀ + cross + quad > 1 in terms of the size of the surplus. A natural route: the extra gap set has measure ≤ ∫(r_old − 1)₊ / (min density deficit), and each unit of gap costs a bounded amount of H⁻¹ discrepancy by the chunk law.

**2.35 [N] The excess over linear tracks the cumulative quadratic term, which scales as A^{2.4}.**
- *The S₊ route fails:* the threshold-surplus route of 2.34 does not work (`fp/surplus.py`):
  - (B − B_lin)/S₊ ranges up to 10³;
  - states with no old-pair surplus (r_old ≤ 1 everywhere) still reach B/A = 0.73 at q = 3.
  - Reason: the self-pair term σ*σ enters the fill equation whether or not gaps open; gaps are a secondary effect.
- *Q tracks the excess* (`fp/qbound.py`, 199 states per q: single gaps g = 0.05–0.8 and orbits from 30 random seeds). Let Q be the log-oscillation, plus the |mean|, of the cumulative quadratic pair term ∫σ*σ normalized by √t, i.e. at the same H⁻¹ level as osc(F/F₀). Then:
  - corr(B − B_lin, Q) = 0.89 (q = 3) and 0.84 (q = 4);
  - (B − B_lin)/Q has median 1.05 / 0.84 and p90 2.6 / 2.9. The few huge outliers have Q ≈ 0, so the excess there comes from another source, probably mean-mode or gap carry-over: unresolved.
  - Q ∝ A^{2.4} by log-log fit. That is faster than quadratic, from cancellation in the cumulative oscillation of σ*σ. Q/A has median 0.15 and max 0.85–1.03.
- *Empirical inequality [H]:* osc(TU) ≲ 0.1·A + K·A^{2.4}, K ≈ 1–3. For small A this gives contraction. The large-A regime still needs the saturation observed in 2.33 (B/A ≤ 0.5 for single gaps). A proof needs:
  - (i) a bilinear H⁻¹ estimate ‖∫σ*σ‖ ≤ C‖σ‖²_{H⁻¹-ish}, which requires local √-regularity, i.e. dsquirrel's barrier;
  - (ii) a saturation mechanism for large perturbations.

**2.36 [P-sketch + N] The bilinear estimate is linear, not quadratic, for fine clusters. Conjecture Λ at s = 1 is false; s = 3/2 survives.**
- *Analysis [P-sketch]:* G(t) = σ([0,t]), and the self-pair cumulative is ∫G(t−y)dσ(y).
  - Quadratic variation: blockwise Σσ(B)² ≤ max|σ(B)|·Σ|σ|(B) ≤ C√h·mass → 0, so the integral is well-defined even at the critical Hölder-1/2 exponent.
  - The main block sum is ≤ sup|G|·TV(σ) ≲ A·t, which is linear.
  - For clusters at scale ε, TV(σ) ~ A·t/ε ≤ mass forces A ≲ ε, and the resonant term ~A²t/ε ≲ A.
  - So no quadratic bound is possible for proliferated states. The best possible form is Q ≤ κ_Q·A.
- *Numerics agree* (`fp/fine.py`): N equal √-chunks per cell give A ≈ 0.15/N and Q/A ≈ 0.10 for every N (0.047 for wide chunks).
- *Fine states break s = 1:* the one-step oscillation ratio of F/F₀ (s = 1, H⁻¹ level) grows with N, converged in resolution (`fp/fineNB*.py`, NB up to 65536). At q = 3: 0.47 (N = 16), 0.81–0.85 (64), 0.97–1.10 (128), 1.24–1.37 (256). **Conjecture Λ (2.31) is false for finely clustered states.**
- *The orbit still converges:* from N = 128, oscillation plateaus at ~5·10⁻⁴ for iterations 5–20 while gaps reorganize (128 → 247 → 64 → 0). The cell is fully filled at 25, at distance 0.003 by 40 (`fp/fineorb.py`).
- *Weaker norms rescue it* (`fp/fineS.py`, `fp/s15.py`; Σ_{k≥1}|c_k|²(1+k²)^{−s}, K up to 2048). Fine states, ratio at N = 4 / 16 / 64 / 128 / 256 (q = 3):

| s | N = 4 | 16 | 64 | 128 | 256 |
|---|---|---|---|---|---|
| 1 | 0.37 | 0.50 | 0.84 | 1.06 | 1.31 |
| 3/2 | 0.27 | 0.32 | 0.35 | 0.45 | 0.52 |
| 2 | 0.22 | 0.27 | 0.20 | 0.34 | 0.41 |

  Random ensemble (1–40 chunks, 1,600 steps over q = 2–6):

| s | increases | worst ratio |
|---|---|---|
| 1 | 0 | 0.99 |
| 3/2 | 3 | 1.24 |
| 2 | 9 | 1.48 |

- *Revised Conjecture Λ_{3/2} [H]:* ‖osc‖_{H^{−3/2}}(TU) ≤ c‖osc‖_{H^{−3/2}}(U) + C|mean − 1|. No single s gives strict monotonicity on everything tested. Fine clusters need s > 1; the few coarse-state violations at s = 3/2 still need checking against the mean term.
- *Meaning:* the right Lyapunov level is half a derivative below the counting function. Fine-scale cluster structure is "invisible enough" there to contract, consistent with Hölder-1/2 being exactly critical at s = 1.

**2.37 [N] At fine scales the one-step contraction is not robust in any H^{−s}: low-mode output is resolution-sensitive.**
- *The three s = 3/2 increases are mean-mode cases* (`fp/s15viol.py`): |mean|/norm = 2.0–4.4 against an ensemble median of 0.5–0.8, the states are nearly filled (gap fraction 0.01–0.05), and the deviation is almost a uniform shift. So Λ_{3/2} with the C|mean − 1| term covers every random-ensemble case.
- *Fine-chunk family N = 256 (q = 3)* (`fp/bigN.py`, `fp/bigNconv.py`; FFT Mellin transform on a log grid):

| NB | s = 1 | s = 3/2 | s = 2 | output \|c₁\| |
|---|---|---|---|---|
| 16384 | 1.63 | 1.56 | 1.53 | 2.6·10⁻³ |
| 32768 | 1.32 | 0.52 | 0.41 | 6.3·10⁻⁴ |
| 65536 | 1.45 | 0.91 | 0.83 | 1.35·10⁻³ |
| 131072 | 1.33 | 0.54 | 0.41 | 6.5·10⁻⁴ |

  - Input |c₁| = 1.64·10⁻³ at every NB; the discretization floor is (0.4–1.3)·10⁻⁴.
  - The s ≥ 3/2 ratios are dominated by the k = 1 output, which changes by a factor of 4 between resolutions with no trend.
  - N = 1024 (NB = 262144): 2.33 / 1.09 / 0.98 / 0.95 for s = 1 / 1.5 / 2 / 3.
- *Interpretation:* for a finely clustered state the greedy's discontinuous fill decisions turn fine-scale structure into a low-mode output of the same order as the input's tiny low-mode content (~A ~ 1/N), with an erratic O(1) factor. So:
  - s = 1 is robustly > 1 for N ≳ 128;
  - for s ≥ 3/2 the one-step ratio is O(1) and not resolution-converged, so a uniform one-step contraction in any H^{−s} is not supported numerically at fine scales.
  - Multi-step convergence still holds: from N = 128 the cell is fully filled in 25 steps (2.36).
- *Conclusion:* the Lyapunov program (2.30–2.37) meets dsquirrel's barrier again, now as non-uniformity of one-step contraction at fine cluster scales. Remaining candidates are multi-step or time-averaged functionals, or a functional of the gap structure itself (e.g. filled fraction under the undamped map, which is not monotone either: N = 128 goes from 30% to 5% filled in one step).

**2.38 [N] Multi-step damped contraction at s = 1 is resolution-robust, but its rate degrades like 1/log N.**
- *Setup* (`fp/multistep.py`): damped orbits (β = 0.3) from N equal √-chunks per cell (cw = 0.3, q = 3), with ratio ‖U_m − U₀‖_{H^{−s}}/‖U − U₀‖_{H^{−s}}, k ≥ 1.
- *s = 1 is stable* to within ±0.05–0.1 across a factor 2–8 in NB. The s ≥ 3/2 values at m = 20 are unreliable, because they are dominated by the low-mode floor once the state is near smooth.

| N | m = 1 | m = 5 | m = 10 | per-step rate r = (m=5)^{1/5} |
|---|---|---|---|---|
| 16 | 0.73–0.74 | 0.23–0.24 | 0.05–0.06 | 0.745 |
| 32 | 0.75 | 0.27 | 0.08–0.10 | 0.77 |
| 64 | 0.73–0.78 | 0.31–0.34 | 0.10–0.20 | 0.80 |
| 128 | 0.74–0.83 | 0.36–0.40 | 0.18–0.24 | 0.82 |
| 256 | 0.78–0.88 | 0.47–0.50 | 0.23–0.33 | 0.86 |

- *Rate law:* the per-step margin 1 − r ≈ 1.1/log₂N, giving 0.255, 0.23, 0.20, 0.18 and 0.14 against 1.1/log₂N = 0.28, 0.22, 0.18, 0.16 and 0.14.
- *Interpretation:* contraction exists at every N but is log-degenerate. The marginality of the real dynamics (amplitude ~1/N_c, per-octave gain 1 − κa → 1, 2.12) reappears exactly in the renormalized map as a contraction margin ~1/log N_c.
- *Proof target in this language:* an m-step estimate ‖T_β^m U − U₀‖_{H^{−1}} ≤ (1 − c/log N(U))^m‖U − U₀‖_{H^{−1}} + C|mean|, where N(U) is the number of clusters. That suffices for convergence, since N(U) is finite at every finite resolution and the orbit fills. Being log-degenerate, it cannot come from a soft compactness argument: it needs a quantitative estimate of how many steps fine clusters take to merge or fill.

**2.39 [N] The contraction is the forward cascade, so the Lyapunov route reduces to proliferation (Conjecture C).**
- *N = 1024* (NB = 262144, one resolution only): m-step s = 1 ratios are 1.02 (m = 1), 0.91 (2), 0.70 (5) and 0.82 (10).
  - Per-step r = 0.70^{1/5} = 0.93, i.e. 1 − r ≈ 0.07, below the 1/log prediction of 0.11. The margin falls faster than 1/log N: from 16 to 1024, 1 − r ∝ N^{−0.22…−0.31}.
  - The rise at m = 10 is suspect: the structure has reached bin scale.
- *Fill time is set by the grid, not by N* (`fp/filltime.py`, damped β = 0.3): steps to 99% filled are 23–30 at NB = 8192–32768 and 30–58 at twice the resolution, for every N = 8–256.
  - The number of empty runs first grows to ~NB/10 (e.g. N = 256: 256 → 9439 at NB = 65536), then collapses.
  - So the renormalized orbit "reaches smooth" by cascading its structure down to the grid scale. In the continuum this would never terminate; convergence is only weak.
- *Unification:* H^{−1} norm ≈ A ≈ c/N(U), where N(U) is the cluster count at the active scale (2.36). A contraction in H^{−1} is therefore equivalent to growth of N, and the m-step rate is the cascade rate N(t)/N(t+m).
- *So the routes coincide.* The following are three formulations of one statement:
  - Conjecture Λ in its multi-step form;
  - Conjecture C, the proliferation of clusters in the real dynamics, N_c ≈ 13.5(log₂X − 12.8) (2.8);
  - the t* = 0 case of Theorem Star.

  The real sequence cascades at a constant birth rate per octave. The renormalized map cascades faster, because the whole past is refined each step.
- *What a proof needs:* a lower bound on the birth rate of clusters, i.e. a mechanism forcing each large gap to split or be followed by more numerous smaller gaps. This is the "comparable-pair feedback" of 2.14: pairs of comparable clusters produce d₁d₂/2 surplus steps that cut new gaps.

**2.40 [N] Gap births versus cluster-pair steps on the real sequence: an association with a lead, no one-to-one parentage.**
- *Data:* real sequence to 2³⁶ (`birth*.py`). Big gaps (> s/2¹⁰) at s in octaves 2²⁸, 2³², 2³⁵; cluster starts are ends of big gaps.
- *Unrestricted nearest sum:* gap starts sit 3–7× closer to the most recent sum than random points. This is trivial: the nearest sum pairs a tiny early cluster start with the current cluster's start, so it just measures cluster length.
- *Comparable parents* (≥ s/8): the most recent sum before a gap start is 2–4× *farther* than for random points.
- *Signed offset histograms* of sums around s, real/null:
  - Window ±X/2⁹, unweighted (all three sum types: start+start, start+end, end+end): 0.79–0.96 just before s, 1.12–1.29 just after.
  - Window ±X/2¹², weighted by the product of cluster term counts (a proxy for step height d₁d₂):

| octave | 3 bins before s | 4 bins after s |
|---|---|---|
| 2²⁸ | 0.95 / 0.67 / 0.61 | 1.85 / 0.99 / 1.15 / 1.63 |
| 2³² | 0.45 / 0.53 / 0.74 | 1.38 / 1.68 / 1.75 / 1.29 |
| 2³⁵ | 0.65 / 0.62 / 0.85 | 1.29 / 1.45 / 1.33 / 1.12 |

  The depletion window lies within ~X/2¹² before s, about 10× the in-cluster term spacing.
- *Reading:* strong comparable-pair steps arrive in the ~X/2¹² *after* a cluster ends, and are rare just before. So cluster ends anticipate the big steps rather than being cut exactly at them. Consistent with:
  - (i) old-pair density reaching 1 gradually, via many weaker steps, so the greedy stops slightly early;
  - (ii) the big step then sustaining the gap, so the deficit cannot reopen.

  Sums of comparable clusters are dense (many per window), so position cannot assign a unique parent pair. The comparable-pair mechanism is supported as a statistical association (enrichment 1.3–1.85×), not as a deterministic one-to-one rule.
- *Consequence:* a birth-rate lemma cannot simply say "each gap is cut by one parent step". It must be a density statement: the expected number of strong pair steps per unit log-scale is ≥ c·N_c², and a positive fraction of them open or sustain new gaps. Since the step count grows like N_c² while N_c grows only linearly in log X, the step supply is far from the bottleneck. The bottleneck is how many steps succeed in creating new gaps, a fraction that must decay like 1/N_c for the measured constant birth rate.

**2.41 [N] Success fraction of comparable-pair steps: small and roughly flat; too noisy to fix its N_c-scaling.**
- *Definitions* (`success.py`), octaves 2²⁴–2³⁵:
  - steps: sums c_i + c_j ∈ [X, 2X) of cluster starts ≥ X/8; 51k → 224k per octave, ∝ N_c²;
  - success: the step is preceded by a big-gap start within X/2¹²;
  - null: the same count with birth positions placed at random.
- *Success fraction:* real 0.049–0.083 against null 0.032–0.064. The excess is +0.007…+0.029 with no clear trend; the top-10% strongest steps give +0.007…+0.047.
- *Two derived quantities:*
  - excess·N_c ≈ 1.7–6.6, median ≈ 3.5, with no clear trend while N_c doubles 137 → 268;
  - excess successful steps per birth ≈ 6–21, noisy and perhaps slowly rising.
- *Verdict:* the data are consistent with success ~ c/N_c (c ≈ 3.5), as needed for a constant birth rate given steps ∝ N_c². But a factor of 2 in N_c with this scatter cannot distinguish c/N_c from a constant.
- *Structural point:* each birth is accompanied by ~10 excess strong steps, not one. So gap birth is a collective effect of many comparable pairs, which explains why no unique parent can be assigned (2.40). A birth lemma would have to bound collective pair-density fluctuations, i.e. a variance or large-deviation statement for the old-pair density at scale X/2¹², rather than a single-step mechanism.

## 3. The error is carried by phase-locked periodic states

**3.1 [N] Growth.**

| N | max_{x≤N} E(x) | ÷ N^{3/4} |
|---|---|---|
| 2²⁸ | 82,234 | ≈0.04 |
| 2³² | 1,046,458 | ≈0.06 |
| 2³⁶ | 9,745,243 | ≈0.07 |

This agrees with public data: max E ≈ 7.4·10⁹ ≈ x^{0.7} at 10¹⁴.

**3.2 [N] Quasi-periodicity.**
- *Concentration:* in [2³⁴, 2³⁶] the terms concentrate in about one third of the residues mod Q = 1,974,244. The coherence |mean e(a/Q)| is 0.81, against a median of 0.03 for generic Q in [1.5·10⁶, 2.5·10⁶].
- *Window detail:* in the window [2³³, 2³³ + 2²⁵], the 187 terms lie in a single 1/6-arc (coherence 0.96).
- *Pair-sum modulation:* the density of positive pair sums, taken by phase mod Q, swings between 0.44 and 1.64 per integer.
- *Placement:* terms sit at the end of the deficit trough, where W reaches a new minimum.
- *Not sum-freeness mod Q:* this is not naive middle-third sum-freeness mod Q. Pair sums are denser, not sparser, in the arc around the terms' mean phase computed over a wide band.

**3.3 [N] Hierarchy of periods.** Coherence·√n against random level (≈ 1):

| scale | Q = 21,271 | 207,446 | 1,974,244 | 17,145,578 |
|---|---|---|---|---|
| 2²⁰ | 5.6 | 0.4 | – | – |
| 2²³ | 31 | 3.3 | 2.7 | – |
| 2²⁶ | 57 | 23 | 1.7 | – |
| 2²⁹ | 11 | **102** | 35 | 2.4 |
| 2³² | 10 | 123 | **166** | 37 |
| 2³⁵ | 7 | 12 | 149 | **199** |

Earlier there is Q = 2,792 (2¹⁶–2²⁴).

- *Fixed for life:* each period stays within 0.3% of its value.
- *Rise and collapse:* coherence·√n roughly doubles per octave for about 8 octaves, peaks near X ≈ Q², then collapses within 2–3 octaves, once fewer than about one term falls in a period's active arc.
- *Births:* new periods become detectable about every 3.25 octaves, at Q ≈ 0.023·X_birth. Hence Q_{j+1}/Q_j ≈ 2^{3.25} ≈ 9.5. The observed ratios are 7.6, 9.75, 9.52, 8.68; none is a harmonic.
- *Handover:* late in a period's life, clusters sit 8–10 old periods apart.
- *Error size:* max E ≈ 4–5·Q_j for the dominant period, consistent with E ≈ (pair modulation)·Q/2π.

**3.4 [N] Instability of the lattice state.**
- *Setup:* we ran the greedy rule from the prefix a_k = round(πk²/8), for all terms below 3.5·10⁶.
- *Inside the seed:* the prefix is about 20× more Fourier-uniform than random (coherence 0.005 at Q = 9,091).
- *After the seed:* coherence at Q = 9,091 rises from random level to 0.87 over 5 octaves.
- *Error:* E/x^{1/4} starts near 6 after the seed, roughly doubles per octave, and joins the ≈0.04·x^{3/4} regime.

So small-error seeds do not persist. This bounds how far any propagation estimate (DavidS416, worker 84) can carry smallness.

**3.5 [H] Mechanism.**
1. Terms coherent mod Q at scale y give pair sums near 2y (and near y, through the small terms) a periodic modulation.
2. Integrating, W oscillates with amplitude B ≈ (modulation)·Q/2π.
3. New minima of W can only occur near the troughs, so the next terms phase-lock.

The births of ever-longer periods, at a fixed fraction of the scale, act as a scale-invariant instability. That makes the error carried by a period of size ≍ x^{2/3} at birth, far above x^{1/4}.

**3.6 [N] Linear response: the in-place echo law.** Let T(Q) = Σ e(−a/Q) over the terms in a window, and R(Q) the same transform of r⁺ minus its mean, over whole periods.

The in-place kernel (each term paired with the small terms, density √(2/(πb))) has transform K(Q) = Σ_{b small} e(−b/Q) ≈ √(Q/π)·e^{−iπ/4}. Three regimes appear (octaves 2²³–2²⁶, `transfer.py`, `phase.py`):

- **I, Q/X ≲ 2^{−8}.** |R| ≫ |K||T|: comparable-size and cluster-pair sums dominate.
- **II, 2^{−7} ≲ Q/X ≲ 2^{−4.5}.** R ≈ K·T, in amplitude and phase, with no free parameters:
  - the power ratio P_T/P_R matches (N_pairs/N_terms)·π/Q within 0.8–1.4× at every octave;
  - at Q/X ≈ 2^{−5}, |R|/|T| = 247 (√(Q/π) = 257) and arg(R/T) = −0.119 turn (prediction −0.125);
  - for Q = 1,974,244 at 2²⁶ the values are 876 (793) and −0.134.
- **III, Q/X ≳ 2^{−4}.** |R| ≈ |T|: r⁺ + 1_A carries no long-wave modulation, because E is bounded. The terms are hyperuniform there (power below random).

**3.7 [H] Birth from the echo loop.**
1. A mode T in regime II drives E with amplitude ≈ |K||T|Q/2π ∝ Q^{3/2}|T|.
2. E's trough lies 1/8 turn before the terms' peak, and new terms appear as E leaves the trough. The phase is therefore self-consistent, which matches the periods staying fixed for life.
3. The gain grows like Q^{3/2}, so the most unstable periods are the longest ones still in regime II, Q ≈ X/2⁵. This matches the birth fraction 0.023 ≈ 2^{−5.4}.

Not yet derived: the regime boundaries, the growth rate (≈ ×2 per octave), and the nonlinear concentration step.

**3.8 [H] The regime II/III boundary and the exponent 3/4.**
- *Cap:* the echo makes E oscillate with amplitude ≈ |K||T|Q/(πL). E stays near its typical size M_E, so the term power is capped at P_cap = π³L²M_E²/(Q³n_T). Regime II ends at Q* = (π³L²M_E²/(n_T·P_free))^{1/3}.
- *Measured:* with the data, log₂(Q*/X) ≈ −3.0 ± 0.4 at every octave from 2²³ to 2³⁰; observed ≈ −4.5 to −4. The constant is off by a factor of about 2.5, but the fraction is scale-invariant.
- *Consistency:* since L ∝ X and n_T ∝ √X, Q*/X is constant iff M_E ∝ X^{3/4}. So, within this picture, scale-invariant births and the exponent 3/4 are equivalent.
- *Why x^{1/4} fails:* a bound E ≲ x^{1/4+ε} would put Q* ∝ X^{1/2+ε}, inside the cluster-noise regime, where no self-generated echo band exists.
- *Failure:* the size of E is not recovered by a single smooth mode (about 250× too small). E is intermittent, concentrated in a few periods.

## 4. Rigorous pieces aimed at a disproof

**4.1 [P] Fourier certificate.** For z = ρe(θ) with ρ = 1 − 1/X:

  |Q(z)|² ≤ 2/|1−z| + Q(ρ²) + 2|1−z|·Σ E(n)ρⁿ.

So |Q(ρe(1/Q))| ≥ c√X with Q ≥ X^{1/4+δ}, infinitely often, forces the X-weighted average of E above X^{1/4+δ}, contradicting the conjecture. Numerically:
- the certified lower bound on (1−ρ)·ΣE(n)ρⁿ grows from X^{0.19} (2¹⁴) to X^{0.42} (2²⁹);
- it is rigorous where the computed range covers the tail (X ≤ 2³¹).

**4.2 [P] Locking identity.** Over a window W of K periods:

  Σ_{a∈A∩W} e(a/Q) = Σ_W ΔE(n) e(n/Q) − Σ_W (r⁺(n) − 1) e(n/Q),

so |terms' coefficient| ≥ |pair modulation| − 2M(1 + πK) with M = max_W E. The identity checks to 1e-10 numerically. The inequality is **vacuous on real data**, though: pair modulations of about 10⁶ are absorbed by E's oscillation of about 10⁷, while the terms' coefficients are only about 10². The coherence of the terms comes from the zero set of E, not from linear transfer.

**4.3 [P] Phase-locking lemma for a clean drive.** Suppose that on at least two periods

  W(n) = −μn + B·sin(2πn/Q + φ) + N(n),  with |N| ≤ η.

Then every strict running minimum after the first period lies within phase distance about (1/π)·√((μQ + 2η)/B) of a trough.

On real windows the non-periodic part is as large as the periodic profile (ratios 1.1–2.1), so the lemma predicts nothing there, yet the terms lock tightly (spread 0.03–0.07 of a period). The noise is slowly varying rather than adversarial within a period.

**4.4 [P] What the exponent hypothesis gives, and why it cannot be enough.** Write F = Q − 1, the sum over positive terms. The identity of 1.2 becomes

  F(z)(2 + F(z)) = 2z/(1−z) + 2(1−z)E(z) − F(z²).

- *Consequence of H:* suppose E(n) ≤ C·n^α (H_α). Take ρ = 1 − 1/X and z = ρe(θ). Then

  |F(z)|² − 2|F(z)| ≤ 2/|1−z| + F(ρ²) + 2|1−z|·CΓ(1+α)X^{1+α}(1+o(1)).

  At θ = 1/Q with Q ≪ X, H_{1/4+ε} therefore forces |F| ≲ √(Q/π) + X^{1/4} + X^{5/8+ε}Q^{−1/2}. This is the certificate of 4.1 in explicit form.
- *Same bound per block:* the dyadic-block version, with comparable pairs giving the square of the block coefficient, gives the same order of bound.
- *No-go:* this identity, together with 0 ≤ E ≤ Cx^α, cannot by itself refute α = 1/4 + ε. Ruzsa (J. Number Theory 1997) constructed a set whose ordered pair count is (π/4)N + O(N^{1/4} log N); a 2026 preprint claims O(N^{1/4}√log N). That error is two-sided, but it shows that Fourier and mean-square constraints on the pair count are consistent with an error of about N^{1/4}. Erdős–Fuchs-type arguments cannot pass N^{1/4}.
- *What a disproof needs:* the greedy minimality — n is a term whenever E(n−1) = 0 and r⁺(n) = 0, i.e. the zero set of E — not just the size of E.
- *Supercritical threshold [H]:* comparable pairs map a block coefficient τ_k to a modulation of order τ_k². The in-place echo absorbs this via |K|·τ_{k+1} ≈ √Q·τ_{k+1}. So a mode is self-amplifying once |τ| ≳ √Q. The dominant modes in the data sit far above this; for example Q = 1,974,244 at 2³⁵ has |τ| ≈ 5·10⁴ against √Q ≈ 1.4·10³. H_{1/4+ε} keeps every mode at or below that threshold for Q ≳ X^{3/4}.

## 5. Open problems, stated precisely

1. **Upper variant.** Show that (1−z)Q(z)² converges as z → 1⁻. Equivalently, show that V is eventually monotone, i.e. Σ E(n)(n/X − 2)e^{−n/X} ≤ 0 for all large X.
2. **Disproof of the x^{1/4} bound.** Show that for some δ > 0 there are infinitely many X and Q ≥ X^{1/4+δ} with |Σ_{a≤X} e^{−a/X} e(a/Q)| ≥ c√X. By 4.1 this suffices.
3. **Persistence (the core of a disproof).** Show that a mode with |τ_k(1/Q)| ≥ C√Q, or the birth of a new one at Q ≍ X, recurs at all later scales. By 4.4 this must use the greedy minimality, i.e. the zero set of E.
4. **Phase locking under slowly varying noise.** Find a version of 4.3 whose hypotheses hold on the real drive W, so that coherence at one scale forces coherence at the next.
5. **Birth.** Derive the birth fraction Q ≈ 0.023·X and the growth rate (about ×2 per octave) from the greedy rule.

## 6. Reproduction (all in ~/erdos954)

- **Generators:**
  - `gen.c`: direct, O(N) memory.
  - `gen2.c`: windowed, to 2³⁶.
  - `seed.c` / `seed2.c`: continuation from a given prefix.
  - `blocks.c`: block sums of E.
- **Data:** `t36.bin` (terms, uint64 LE), `g36.txt` (per gap: start, length, max E, its position).
- **Analysis:** `spec.py`, `birth.py`, `coh.py`, `feed2.py`, `lockcheck.py`, `locklemma2.py`; the band sweep in `sweep/`; agent scripts in `agentA/` and `agentB/`.
