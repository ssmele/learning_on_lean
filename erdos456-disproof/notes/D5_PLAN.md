# D5 plan (Erdős 456 disproof route) — weighted sum M_w = Σ_{d≥2} w^Ω(d)/m(d) < ∞, 0<w≤1/2

f(d) := w^Ω(d)/m(d).  S(N) := Σ_{d∈Icc 2 N} f(d).  Scales t_j = 2^(2^j); N=t_{j+1}, T=t_j=√N.
Recursion target: S(N) − S(T) ≤ a_j + c_j (1 + S(N)),  Σa_j<∞, Σc_j<∞  ⇒ S bounded (Grönwall).

Decompose d∈(T,N], Q=P(d) (largest prime), y = N^(1/K), K=K_j=O(j):
 1. smooth  P(d) ≤ y        : m(d)≥d (le_m) + Rankin via weighted_euler_le, c_p=1, r_p=w p^(σ−1),
                              σ=1/log y ⇒ ≤ T^{-σ}∏ = e^{-K/2}·(log y)^{O(1)}.            [a_j]
 2. square  Q>y, Q²|d       : m(d)≥d, Σ_{Q>y} Σ_{a≥2}(w/Q)^a Σ_{e≤N} w^Ω e/e ≲ (log N)^w / y. [a_j]
 3. Case II Q>y, Q‖d        : 1/m(d) ≤ 1/(Q² m(d')), d'=e/gcd(e,Q−1), g | Q−1, τ(Q−1)≤2√Q.   [c_j]
 4. Case I  Q>y, Q‖d        : caseI_term (DONE) ⇒ f(d) ≤ w (w^Ωg/g) f(d') /(umin(g,Q) Q).
      Σ via sum_le_of_exists_inj (DONE) over (Q,g,d'), then u_split (DONE) with V=2^j:
      Σ_Q 1/(umin Q) ≤ Σ_{v≤V}(1/v)·TailPair(gv,y,N) + (1/V)Σ_{Q∈(y,N]}1/Q.
      TailPair(c) ≤ tail_bound (DONE, E=6c) ≲ F(6c)²·256/(a−1) + C·2^{-a/4}, a=log2 y.
      F ≤ U (F_le_U), U(6gv) ≤ U6 U g U v (U_mul_le).
      L1: Σ_{g≤N} w^Ω(g) U(g)²/g ≤ e^{34}·exp(w·Σ_{p≤N}1/p) via weighted_euler_le,
          u_p ≤ 1+4/p, term ≤ w/p + 34/p².  (w=1 gives Σ_{v≤V} U(v)²/v.)          [c_j ≲ j² 2^{j(w−1)}]
Done so far: x_form_bound, tail_bound, dyadic_split, weighted_euler_le, card_divisors_le_two_sqrt,
  m_recursion (D1), caseI_term, u_split, sum_le_of_exists_inj, le_m, umin/umin_spec.
Files: SieveD5.lean (sieves+tail), Mertens433b.lean (Mertens/Chernoff/Rankin engine, 4.33),
  C1.lean + D52a.lean (D1 + transfer), Tau.lean.

## Progress (cont.)
DONE: weighted_sum_le (L1), rankin (L3), scale_bound (D5.3), tail_simple, Rk_le, lin_le_two_pow.
Merged build: DAll2.lean (= SieveD5 + Mertens433d + Tau + C1 + D52a + D53 + D54a), compiles clean.
Note: sieve body leaks `open Nat` → in D files use `_root_.add_le_add`, avoid `φ` as a name.
Scales: N_i=2^(2^(4i+4)), T_i=2^(2^(4i))=N_{i-1}, y=2^a, a=2^(3i+4), V=2^(4i), w≤1/2.
Next: term lemmas (smooth: 2^{-t/a}e^{2S(y)}; square: e^{34+S N}/y; caseII: 2S'/√y;
  caseI: e^{34+wS N}[10^4 U6² e^{34+S V}/a + S'/V]) then Grönwall Z_i ≤ Z_{i-1}+a_i+c_i Z_i.

## D COMPLETE (2026-11-30)
weighted_sum_bounded (w ∈ (0,1/2]) : ∃ B, ∀ N, Σ_{d≤N} w^Ω(d)/m(d) ≤ B.  File: D_Full.lean (6920 lines,
clean, imports FormalConjectures.ErdosProblems.«456»). Next milestone: E (tightness) = combine with R3/Chernoff.

## E COMPLETE (2026-11-30)
Phi_tight: for all eta>0 there is M with, for all Y>=2, sum over s<=Y with Phi(s)>M of 1/s <= eta log Y.
File DE_Full.lean. Route: Omega-Chernoff (omega_chernoff, irregular_mass_Om), tilt z=2 with D at w=1/2,
per-block decay from scale_step (block_mass), C=1.06, z_ch=1.05. Next: C5 (population + assembly), port step A.
