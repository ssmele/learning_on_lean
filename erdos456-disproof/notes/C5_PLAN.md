# C5 plan — population + assembly (Erdős 456(i) disproof)

## Math (paper)
For b ≤ ε log X, x = bX.  G_b = {n < X : bn+1 prime, n has a prime P > √x}.  Then n = sP with
P² > x > bn = bsP ⇒ P > bs (the hypothesis of witness_divisor/C1).

G2 (Goldfeld, with modulus b): Σ_{q≤x, q≡1(b)} log((q-1)/b) = Σ_q Σ_{d | (q-1)/b} Λ(d).
  * d ≤ D = √x/L^B : BV (θ form) + 1/φ(bd) ≤ 1/(φ(b)φ(d)) ⇒ ≤ (li x/φ(b))(½ log x − B log L + C)
  * D < d ≤ √x     : Brun–Titchmarsh-lite (1-form Selberg sieve, any constant) ⇒ o(x/φ(b))
  * d > √x, d = P^k: k ≥ 2 negligible (square-full), k = 1 at most one P per q
  LHS ≥ θ(x;b,1)(1−o(1)) ≥ (1−δ) x/φ(b) by Siegel–Walfisz.  ⇒ |G_b| ≥ (½ − 2δ) x/(φ(b) log x).
G3 deletions (all upper-bound sieves we already have):
  * earlier prime in+1, i<b   : loss_bound (step 2)              ≲ ε² X
  * witness, s with Φ_F(s) ≤ M: three_form_bound + witness_divisor ≲ ε² M X
  * s with Φ_F(s) > M         : x_form/two_form + Phi_tight + U-moments ≲ ε η X
  population ≳ ε c X  ⇒ choose η, then M(η), then ε.  Disjoint over b (n ↦ p_n).
  Then m_n = p_n on ≫ X of n < X ⇒ disproof_of_density.

## Environment
BV/Siegel–Walfisz exist only in goldbach-lean (Lean 4.35-rc3, ~36k lines, module system).
Plan: finish the disproof in the 4.35 environment (port DE_Full, C1, structure, 3-form there;
inline FC's `m`, `p` and the 456(i) statement).  A Left-to-Solve (4.33) submission would later
need BV ported down — a separate, large job.

## Pieces
P0 port DE_Full (+C1, Sieve3) to 4.35            P1 BT-lite (1-form sieve)
P2 Goldfeld lower bound (BV + SW + P1)           P3 deletions + assembly + density

## Progress (2026-11-30)
P0 DONE: v435/DE435.lean = DE_Full on Lean 4.35 (FC defs p, m inlined), clean.
P1 DONE: Erdos456BT.bt_lite (v435/BT.lean): #{k<K : mk+1 prime} ≤ F(E)K/log W + W²(1+log W²)³ + W + 1.
P2a DONE: Erdos456Goldfeld.log_sum_identity, card_dvd_eq_piN (v435/G1.lean).
Build: v435/C5b.lean (imports Mathlib + LeanLab BVMax.PiPi + PsiChi.SiegelWalfisz), compile in
  ~/gbl/entries/bombierivinogradov1965 with `lake env lean`. ~2.5 min.
Notes: on 4.35 use `ArithmeticFunction.vonMangoldt` (Λ notation ambiguous), `_root_.neg_neg`.
Next P2b: small range via BVPi; P2c gap via bt_lite (+ F(n) ≤ e·n/φ(n), Chebyshev dyadic);
  P2d large range (prime part ≤ log x·|G_b|, prime-power tail); P2e LHS via SW; P2f eventual assembly.
P2b DONE: sum_vM_div_le, sum_vM_div_phi_le (Λ/φ Mertens, coefficient 1) — G2.lean, G3.lean.
P2c DONE: small_range (G4.lean). Build file now v435/C5e.lean.
NOTE 2026-11-30: /mnt/c became inaccessible (WSL I/O error); heartbeat loop died; lease may lapse.
P2d DONE: large_range, Gset (G5.lean).  P2e DONE: pp_tail, sum_vM_div_ge (G6.lean).
P2f DONE: U_le_e (U(n) ≤ e·n/φ(n)), card_dvd_le_bt, gap_range (G7.lean).  Build file: v435/C5h.lean (clean).
Remaining P2: (g) LHS lower bound Σ_{n∈Q} log n ≥ θ(bX;b,1) − |Q| log(2b), θ via Siegel–Walfisz
  (reuse StepA's count_mul_log_ge pattern: psi − theta ≤ 2√x log x), |Q| via bt_lite(m=b);
  (h) assembly: x=bX, Q0=⌊√x/L^B⌋, D=Q0/b, S=Nat.sqrt x, W≈X^{1/8}; all error terms ≤ δ·bX/φ(b)
  eventually, uniformly in b ≤ log X; conclude |G_b| ≥ (3/8)·X/log(bX).
Then P3: deletions (loss_bound, three_form_bound + witness_divisor + Phi_tight), port master
  theorems / disproof_of_density to 4.35, final density theorem.
P2g DONE: goldfeld_core (G8.lean).  P2h tools DONE: liN_le, ev_polylog, ev_loglog (GA), ev_li_main (GB).
Build file: v435/C5k.lean.  NEXT: goldfeld_ev assembly (parameters Q0=⌊√x/L^B⌋, D=Q0/b, S=sqrt x,
  W=⌊X^{1/8}⌋), then P3.  Mount recovered; lease OK; heartbeat loop restarted (tolerant).
P2 COMPLETE: Erdos456Goldfeld.goldfeld_ev — ∃ X0, ∀ X ≥ X0, ∀ b, 1 ≤ b ≤ log X →
  X/(4 log(bX)) ≤ #Gset b X  (Gset: n<X, n≥1, bn+1 prime, ∃ prime P | n with P² > bX).
  File v435/GoldfeldFull.lean (compile ~6 min in ~/gbl/entries/bombierivinogradov1965).
NEXT P3: deletions + final density.

## P3 design (final count) — all on 4.35, in one file with GoldfeldFull
Good_b(X) = {n ∈ Gset b X : no i∈[1,b) with in+1 prime, and no witness}.  b ∈ [1, ⌊ε log X⌋].
 * For n ∈ Good_b: p n = bn+1 (port p_eq_of_first_prime), n = P s, P prime, P² > bX ≥ b(n+1) > bPs
   ⇒ P > bs; witness_divisor (in DE435 via C1) contrapositive ⇒ ¬(m n < p n); with m ≤ p
   (port erdos_456.variants.mn_leq_pn proof) ⇒ m n = p n.  Distinct b give disjoint Good_b (p n = bn+1).
 * Population: Σ_b goldfeld_ev ≥ (ε log X − 1)·X/(4·2 log X) ≈ εX/8 (log(bX) ≤ 2 log X).
 * E_b (earlier prime): Σ_{i<b} two_form_bound(i,b; E=6ib, W=X^{1/40}); F(6ib)² ≤ C U(b)²U(i)²;
   Σ_{i<b}U(i)² ≤ C b (sum_U_pow_le) ⇒ Σ_b E_b ≲ C_E ε² X.
 * Witness (regular s: Φ(s) ≤ M0, U(s) ≤ M1): witness ⇒ d=s/g ≥2, u < b d/m(d) ≤ b (so #u ≤ b d/m d);
   count P < X/s with P, (gu)P+1, (bs)P+1 prime: three_form_bound (a=gu < c=bs, E=6·gu·bs).
   Σ_u F³ ≤ C U(b)³U(s)^6 · b d/m(d) ⇒ per (b,s): C U(b)³ U(s)^6 b Φ(s) X/(s log³W).
   Σ_{s≤√X regular} U^6Φ/s ≤ M1^6 M0 (1+log X) ⇒ Σ_b ≲ C_W M0 M1^6 ε² X.
   Remainders: tuples (b,s,d,u) ≲ log²X·√X·log X, each ≤ X^{0.15}polylog ⇒ o(X).
 * Irregular s: delete all n=Ps: x_form_bound(c=bs, X/s) ≤ C U(b)²U(s)² X/(s log²W);
   Σ_{s irregular} U²/s ≤ Σ U³/s / M1 + M1² Σ_{Φ>M0} 1/s ≤ C log X/M1 + M1² η log X
   (Σ_{s≤Y} U^k/s ≤ C_k(1+log Y) via weighted_harmonic_le, u_p^k ≤ 1 + C_k/p; Phi_tight for η).
   ⇒ Σ_b ≲ C_irr ε X (1/M1 + M1² η).
 * Choose M1, then η (→ M0 via Phi_tight), then ε.  |Good| ≥ εX/16 for large X ⇒ positive
   upper density ⇒ disproof_of_density (port Reduction.lean) ⇒ ¬ erdos_456.parts.i (FC statement
   copied verbatim into the 4.35 file).

## P3 CORRECTION (gap found 2026-11-30)
three_form_bound needs E ⊇ a·c·(c−a); with a=gu, c=bs: c−a = g(bd−u), so F(E)³ carries U(bd−u)³ —
a genuine singular-series factor (resultant), unbounded pointwise; u-range can be {1}.
FIX: sum over b innermost. AP-mean lemma (new):
  Σ_{b≤B} U(bd−u)^k ≤ e^{4k}[C_k U(d)^{C_k} B + C_k (log log(Bd))^{C_k}]
  proof: smooth at y = log(Bd): ∏_{p|v,p>y} u_p^k ≤ e^{4k} (ω_{>y}(v) ≤ log v/log y);
  ∏_{p|v,p≤y} u_p^k = Σ_{e|v, e|P(y)} h(e), h(p)=u_p^k−1 ≤ C_k/p;
  #{b≤B : e | bd−u} ≤ B(e,d)/e + 1;  Σ_e h(e)(e,d)/e ≤ C·U(d)^{C_k};  Σ_{e|P(y)} h(e) ≤ C(log y)^{C_k}.
Then W ≤ Σ_{s reg} Σ_{d|s} Σ_{u<Bd/m(d)} Σ_{b>u m(d)/d} [C M1^9 U(u)^3 U(b)^3 U(bd−u)^3 X/(s log³W) + Rem3],
  U(b)^3U(bd−u)^3 ≤ (U(b)^6+U(bd−u)^6)/2 ⇒ ≲ C M1^C M0 B² X log X/log³W ≈ C ε² X.  Also need U(g) ≤ U(s) for g|s.
P3a DONE (F1.lean): Statement_i (FC verbatim), disproof_of_density, mn_le_pn, p_eq_of_first_prime,
  m_eq_p_of_good (per-n criterion from witness_divisor).
P3b DONE (H1–H3.lean): card_congr_le, ap_count, u_pow_sub_le, large_part_le, U_pow_le_smooth,
  ap_mean: Σ_{b≤B, bd>t} U(bd−t)^k ≤ e^{4k}(B·U(d)^k e^{C_k} + e^{C_k S(⌊y⌋)}), C_k=4k3^{k−1}, log(Bd) ≤ y, y ≥ 3.
Build file: v435/P3d.lean (clean). NEXT: U monotone under divisibility; Σ_{s≤N} U^k/s ≤ C log N;
  deletion counts (E_b, irregular, witness with b innermost); final density.

## BUILD WORKFLOW (from 2026-11-30)
Lake lib `Erdos456Work` added to ~/gbl/entries/bombierivinogradov1965/lakefile.toml:
  Erdos456Work/Sieve.lean   (= DE435: D/E, sieves, C1, D1; FC defs p, m inlined)   built 49 s
  Erdos456Work/Goldfeld.lean (BT, G1–G8, GA–GE, GC → goldfeld_ev)                  built 350 s
  Erdos456Work/Final.lean   (F1, H1–H4 → P3 so far)                                 built 7 s
Build: `cd ~/gbl/entries/bombierivinogradov1965 && lake build Erdos456Work.Final`.
Goldfeld/Final start with a header re-opening the namespaces that leaked from the PNT sieve
  sections in the concatenated file (incl. `open scoped Classical`, `noncomputable section`).
Add new P3 code to Final.lean (or a new Final2.lean importing it). Concatenate at the end if needed.
H4 DONE: U_mono_dvd, sum_U_pow_div_le, sum_tau_le, G_structure.
NEXT: deletion counts E_b, Irr_b, Wit (b innermost via ap_mean), then final density theorem.
P3 progress (modules Final2..Final8, each builds in ~5–15 s):
 Final2: Pn, sn, Reg, Eset, Iset, Wset, Good, good_spec, good_disjoint, count_ge.
 Final3: E_bound.  Final4: I_bound.  Final5: U_thirty_le, cnt3, bsum_bound (ap_mean inside).
 Final6: W_card_le, sum_div_m_eq_Phi.  Final7: W_total.  Final8: E_total, I_total.
NEXT Final9: main_density (∃ c>0, ∀ᶠ X, cX ≤ count(m=p) X) and ¬Statement_i.
 params: M1 = max 1 (100·54·6400·e^{230+C2}), η = 1/(100·54·6400·e^{12}·M1²+1), M0 = max 0 (Phi_tight η),
 ε = min 1 (1/(100·(54·6400 e^{228} + K e^{54} M1^9 Cb (M0+1)·1024000)+1)), B=⌊ε log X⌋, W=⌊X^{1/40}⌋,
 y = log X + 3; Cb = e^{2916}+e^{5856}M1^6+e^{24}; remainders ≤ Cr(1+log X)^12 X^{3/4}.

## DISPROOF COMPLETE (2026-11-30)
Erdos456Work/Check.lean: `erdos_456_parts_i_disproved : ¬ FCStatement` with FCStatement the FC statement
(fully qualified; `FC_eq : FCStatement = Statement_i := rfl`). Axioms: propext, Classical.choice, Quot.sound.
Chain: goldfeld_ev (BV+SW from LeanLab) → deletions (E/I/W, ap_mean) → density_at → main_density
  (count{n<X : m n = p n} ≥ (ε/64) X eventually) → disproof_of_density.
Environment: Lean 4.35.0-rc3 + goldbach-lean BV entry (LeanLab). Snapshot: ~/oma456/final/Erdos456Work.
Not submitted. LtS (4.33) submission would need LeanLab BV/SW ported down.
