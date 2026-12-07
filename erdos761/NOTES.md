# Erdős 761: notes (1 Dec 2026)

## 1. Reduction (done, accepted by `tools/oma.sh check`)

`Erdos761.erdos_761.parts.ii.R1.lean`: (ii) follows from the Erdős–Neumann-Lara (ENL) question for
`K_w`-free graphs (H1: δ ≥ 3, H2: δ ≥ k for k ≥ 4), the same steps as the merged `parts.i.R1`
(rickmanelius). Tight: for `K_w`-free graphs χ ≤ (w-1)ζ.

## 2. New: line graphs of oriented graphs, and shift graphs

Notation. D' an oriented graph (no loops, no 2-cycles) with m arcs. L(D') is the graph on the arcs,
with (u→v) ~ (v→w). For a vertex v of D', In(v) / Out(v) are the arcs into / out of v.

Structure. Every edge of L(D') lies in exactly one biclique B_v = In(v) × Out(v): the edge
{(u→v),(v→w)} could also lie in B_u only if w = u, a 2-cycle. In(v) ∩ Out(v) = ∅ (no loops).
So L(D') is the edge-disjoint union of the complete bipartite graphs B_v.

### Lemma A (random bipartite tournaments)
There is t = O(log m) and, for every v, an orientation of B_v such that for all S ⊆ In(v),
T ⊆ Out(v) with |S|, |T| ≥ t, the arcs between S and T contain a directed cycle.

Proof. Orient every edge uniformly at random. An acyclic orientation of K_{t,t} is induced by a
linear order of its 2t vertices, so at most (2t)! of the 2^{t²} orientations are acyclic. A union
bound over v (≤ 2m choices) and over S, T of size exactly t (≤ m^{2t}) gives failure probability
≤ 2m · m^{2t} · (2t)^{2t} · 2^{-t²} < 1 for t = C log₂ m and m large. ∎

### Theorem B
Let t be as in Lemma A. If χ(D') > (3^k + 2)(4k(t-1) + 1), then δ(L(D')) ≥ k + 1.

Proof. Orient L(D') by Lemma A on each B_v (the B_v are edge-disjoint, so this is an
orientation). Let c : arcs → [k] be a colouring with no monochromatic directed cycle. Call colour α
*in-large at v* if at least t arcs of In(v) have colour α, *out-large* likewise.

1. No colour is both in-large and out-large at v (Lemma A gives a directed cycle of colour α in B_v).
2. If |In(v)| > k(t-1), some colour is in-large at v; same for Out. Let M be the vertices where
   both hold, A the vertices with |In(v)| ≤ k(t-1), B those with |Out(v)| ≤ k(t-1). V = M ∪ A ∪ B.
3. For v ∈ M let τ(v) = (L_in(v), L_out(v)): disjoint nonempty sets of colours, at most 3^k types.
4. Exceptions: at most k(t-1) out-arcs of u have a colour that is not out-large at u, and at most
   k(t-1) in-arcs of v have a colour that is not in-large at v.
5. Let P be one type class and Q ⊆ P. An arc u→v inside Q with colour α: if α ∉ L_out(u) it is an
   out-exception at u; otherwise α ∈ L_out(u) = L_out(v), so α ∉ L_in(v) by 1 and it is an
   in-exception at v. So D'[Q] has at most 2k(t-1)|Q| arcs, every subgraph of D'[P] has average
   degree ≤ 4k(t-1), and χ(D'[P]) ≤ 4k(t-1) + 1.
6. In D'[A] every arc is counted at its head: at most k(t-1)|Q| arcs on any Q ⊆ A, so
   χ(D'[A]) ≤ 2k(t-1) + 1. Same for B.
7. So χ(D') ≤ 3^k (4k(t-1)+1) + 2(2k(t-1)+1) ≤ (3^k + 2)(4k(t-1)+1), contradicting the hypothesis. ∎

### Corollary C (shift graphs)
The shift graph S_n (pairs i < j, (i,j) ~ (j,l)) is L(TT_n), with χ(TT_n) = n and m < n². So
δ(S_n) ≥ k + 1 as soon as n > (3^k + 2)(4kC log₂ n² + 1), hence

    δ(S_n) ≥ log₃ n − O(log log n),   while χ(S_n) = ⌈log₂ n⌉.

So δ(S_n) ≥ (log 2 / log 3 − o(1)) χ(S_n) ≈ 0.63 χ(S_n): ENL holds for shift graphs with a linear
bound.

Why it matters: χ_f(S_n) ≤ 4 (take a random X ⊆ [n] and the independent set {(i,j) : i ∈ X, j ∉ X},
which contains each vertex with probability 1/4). So Mohar–Wu (large fractional χ) says nothing
about shift graphs, and they are the textbook triangle-free family with large χ. Literature check:
Soukup (arXiv 1608.06981) proves the infinite analogue (orientations of shift graphs on large
cardinals with uncountable dichromatic number, via directed C4 arrow relations); no finite bound
found. The natural orientation of S_n is acyclic, so a non-natural orientation is needed.

Limit of the method: Lemma A needs t ~ log m (bipartite Ramsey gives an acyclic K_{t,t} with
t ~ log of the side), so Theorem B needs χ(D') ≫ 3^k k log m. It does not iterate to higher shift
graphs.

### Lean status (1 Dec 2026)
`ShiftGraphs.lean` (≈400 lines, compiles on Lean/Mathlib 4.33.1 with formal-conjectures 9097e2f9,
axioms propext, Classical.choice, Quot.sound only, no sorry/native_decide/double quotes):
`E761Shift.shift_dichromatic : ∀ k, ∃ n, (k + 1 : ℕ∞) ≤ Erdos761.dichromaticNumber (shiftGraph n)`.
Formal route: one orientation `o` of all bicliques (union bound over injective t×t grids split into
2×2 blocks, each avoiding the directed C4 pattern with probability 15/16; n = 2^L, t = 96 L),
then the type/exception count with 4^k types (no middle-vertex case needed): n ≤ 4^k (4kt + 1).

## 2b. All generalized shift graphs S^(r) (r-tuples), by a counting lift

S^(r)_n: increasing r-tuples of [n], (x1..xr) ~ (x2..x_{r+1}). Natural orientation x → shifted x.
S^(1) = TT_n, and S^(r) = L(S^(r-1) with its natural orientation), which is oriented (acyclic).
χ(S^(r)_n) ≈ log^{(r-1)} n, and χ_f(S^(r)) ≤ 4 (random X: tuples with x1 ∈ X, x2 ∉ X).

Property (*)_{K,s} of a vertex colouring of an oriented graph D with K colours: every arc of D whose
two ends have the same colour can be charged to one of its ends so that every vertex carries at
most s charges.

Base (as in Theorem B). Orient each biclique of L(D') by Lemma A (threshold t). A k-colouring of
L(D') with no monochromatic directed cycle yields a colouring of D' with property
(*)_{3^k+2, 2kt}: classes small-in, small-out, and the 3^k types (charges: ≤ k(t-1) as tail,
≤ k(t-1) as head).

Lift (no randomness). If L(D') has a colouring with (*)_{K,s}, then D' has one with
(*)_{3^K+2, 4Ks}. For a vertex v of D' and a colour τ, let A = in-arcs of v of colour τ and
C = out-arcs of v of colour τ. All |A||C| pairs are arcs of L(D') inside class τ, each charged to a
vertex of A ∪ C, so |A||C| ≤ s(|A| + |C|) and min(|A|, |C|) ≤ 2s. Call τ in-large at v if
|A| > 2s; no colour is in-large and out-large. Then repeat steps 2-5 of Theorem B with K colours and
threshold 2s: at most 2Ks non-large in-arcs and 2Ks non-large out-arcs at each vertex.

End. On TT_n a colouring with (*)_{K,s} has classes of size ≤ 2s+1 (all C(q,2) pairs of a class
are arcs), so n ≤ K(2s+1).

Theorem D. Let K_1 = 3^k + 2, K_{i+1} = 3^{K_i} + 2, s_1 = 2kt, s_{i+1} = 4K_i s_i, with
t = O(r log n). If n > K_{r-1}(2 s_{r-1} + 1), then δ(S^(r)_n) ≥ k + 1. So δ(S^(r)_n) → ∞ for
every fixed r, at rate about log₃^{(r-1)} n, against χ ≈ log₂^{(r-1)} n.

### Lean status of Theorem D (1 Dec 2026)
`GenShift.lean` (≈610 lines, same toolchain, axioms propext, Classical.choice, Quot.sound only):
`E761GenShift.genShift_dichromatic : ∀ j k, ∃ n, (k + 1 : ℕ∞) ≤ dichromaticNumber (shiftDig n (j + 1)).graph`.
`shiftDig n 0` = transitive tournament on Fin n, `shiftDig n (j+1)` = line digraph of `shiftDig n j`
(vertices = increasing (j+2)-tuples; `.graph` = the shift graph on (j+2)-tuples).
Structure: `base_nb` (random orientation, cycles) → `typesStar` (colour by pairs of frequent-colour
sets, charges ≤ 2|C|θ) → `lift_nb` (counting |A||B| ≤ s(|A|+|B|)) → … → `star_TT` (n ≤ |C|(4s+1));
`star_bound` is the induction over levels with F 0 c s = c(4s+1), F (j+1) c s = F j 4^c (2c(2s+1)).
Tuple form (also proved): `tupleShift n d` on `{x : Fin (d+2) → Fin n // StrictMono x}`, x ~ y iff
x (i+1) = y i for all i (or the reverse), and
`E761GenShift.tupleShift_dichromatic : ∀ d k, ∃ n, (k + 1 : ℕ∞) ≤ dichromaticNumber (tupleShift n d)`.
Proof: `emb` builds, by recursion on the level, `(shiftDig n d).V ≃ Tup n d` taking arcs to shifts
(`glue` joins overlapping tuples), and `dichromatic_of_comap` transfers the bound. File ≈ 790 lines.

## 3. The open core can be triangle-free

Rödl (Proc. AMS 64 (1977) 370-371, confirmed from the first page): for all m, n there is φ(m, n)
such that χ(G) > φ(m, n) gives K_m ⊆ G or a triangle-free subgraph with χ > n; quoted as: χ(G) ≥ f(k)
implies a triangle-free subgraph with χ = k. δ is subgraph-monotone, so ENL ⇔ ENL for
triangle-free graphs. With Mohar-Wu: a counterexample family must be triangle-free with χ → ∞ and
bounded χ_f. Kneser graphs (Mohar-Wu), shift graphs S^(r) (2/2b above) and Burling graphs (χ_f
unbounded, announced by Rigaud-Walczak, so Mohar-Wu applies) are excluded. Schrijver graphs remain
untested.

## 4. Old remark (superseded by 3)

δ is monotone under subgraphs. Rödl (Proc. AMS 64 (1977), "On the chromatic number of subgraphs of
a given graph") proved, as I recall it, that every graph with large enough χ contains a
triangle-free subgraph with χ ≥ k. If so, ENL ⇔ ENL for triangle-free graphs, sharper than the
K_w-free core of the reductions. Formalizing it needs Rödl's proof.

## 5. Schrijver graphs (paper only, uses Schrijver's theorem)

SG(N,K): K-subsets of the N-cycle with no two neighbours, adjacent when disjoint; χ = N - 2K + 2 =: z
(Schrijver), χ_f ≤ N/K. Claim: δ(SG(N,K)) ≥ Ω(z / log² z), uniformly in K.

Tool (Mohar-Wu Lemmas 3.1-3.2): if G ⊇ H^(m) (m-blow-up) with χ(H) > c and m/c ≥ 2 + 2 log m, then
δ(G) > c (random orientation of each K_{m,m} without acyclic r×r, r = ⌈m/c⌉; majority colours
colour H).

Residue projection: split ℤ_{nt} into classes y ≡ i (mod n). For B stable in C_n, U_B (union of B's
classes) is stable in C_{nt}. K-subsets of U_B meeting every class of B (K = kt - x, 1 ≤ x ≤ t)
give SG(nt, K) ⊇ SG(n,k)^(m), m = C(kt, x) (minus k when x = t). SG(N-1,K) ⊆ SG(N,K).

Parameters: t ≈ 2 log₂ z. K > t: H = SG(⌊N/t⌋, ⌈K/t⌉ (+1 if t | K)), χ(H) ≈ z/t - 3, m ≥ 2^t ≥ z²
so m/c ≥ √m ≫ log m: δ ≳ z/(2 log₂ z). K ≤ t: clique ⌊N/2K⌋ ≥ z/(4 log₂ z) (even elements of
disjoint length-2K intervals), δ(K_m) ≥ m/(2 log m).

Status: adaptation of Mohar-Wu's Kneser proof (their Thm 3.3 uses consecutive blocks; residue
classes are what preserve stability). Lean would need Schrijver's theorem (topological).

## 6. Meta-observation: where the open core is

Every settled family (cliques, Kneser, Schrijver, shift graphs of all orders) is handled through
complete bipartite pieces with sides ≫ log(size), oriented randomly; directed cycles stay inside one
piece. Graphs of large girth have no K_{2,2}, so this fails there. If the Erdős-Hajnal girth
conjecture holds, ENL reduces to large-girth graphs, where any proof needs long directed cycles that
use the global structure. Random-like high-girth graphs (Erdős) are believed fine; structured
high-girth, high-χ, bounded-χ_f families are the natural place to look for counterexamples.

## 7. Theorem E: δ(G) ≥ χ(G) / (4 log₂(Δ+1) + 13) for every graph (paper, LLL)

Random orientation. Bad events E_B for B in 𝓑 = {B : G[B] connected, min degree ≥ m-1}: "G[B] has no
directed cycle". P(E_B) ≤ #acyclic orientations · 2^{-e(B)} ≤ (Δ+1)^b 2^{-(m-1)b/2} (b = |B|,
#acyc ≤ ∏(d(v)+1)). E_B is independent of all E_{B'} with B' ∩ B = ∅; at most b (eΔ)^{b'} sets B'
of size b' meet B (connected sets through a vertex ≤ (eΔ)^{b'-1}). Asymmetric LLL with
x_B = (2eΔ)^{-|B|}: ∏(1 - x_{B'}) ≥ e^{-2b}, so it suffices that (Δ+1) 2^{-(m-1)/2} ≤ 1/(2e³Δ),
true for m ≥ 4 log₂(Δ+1) + 13. Then no acyclic set A has χ(G[A]) ≥ m (the (m-1)-core of G[A] has a
component in 𝓑), so a k-dicolouring gives χ(G) ≤ k(m-1).

Consequence (δ is subgraph-monotone): ENL ⇔ ENL restricted to graphs in which EVERY subgraph H has
χ(H) ≤ C_k log Δ(H). Counterexamples need max degree exponential in χ, hereditarily. Random
high-girth graphs (χ ≈ Δ/log Δ) are excluded; shift graphs (χ ≈ log Δ) sit exactly on the boundary,
which is why they needed the structural proof. Literature check (1 Dec 2026): not found (Mohar-Wu
fractional, Harutyunyan-Mohar degree results, Johansson are different statements); may be folklore.
Mathlib has no Lovász Local Lemma, so a Lean proof needs LLL first (union-bound version gives only
δ ≥ χ / O(log n)).

Open question this suggests: do graphs with χ → ∞ and hereditary χ(H) ≤ C log Δ(H) always contain
"fat" structure (bicliques with sides ≫ log, as in shift / Kneser / Schrijver graphs)?

## 8. Fat bicliques are not needed: sparse line graphs (paper)

Theorem B'. D' oriented, m arcs; G ⊆ L(D') keeping E_v ⊆ In(v) × Out(v) at each v. If every t × t
grid S × T in every E_v spans ≥ 2t log₂(2tm) + 1 edges ("t-dense"), and χ(D') > 4^k (4kt + 1), then
δ(G) > k. Proof: as Theorem B, but Lemma A becomes a union bound with P(S×T acyclic) ≤
(2t)! 2^{-e(S,T)}; the type / exception count and the r-tuple lift never use the missing edges.

Corollary. H = random subgraph of S_n with p = n^{-1/2}: whp no K_{5,5} (E ≤ n^{10} p^{25} → 0),
χ(H) ≤ log₂ n, Δ(H) ≈ √n (so χ ≤ 2 log Δ: boundary class of §7), t-dense with t ≈ C √n log n
(Chernoff + union over n^{2t+1} grids). Hence δ(H) ≥ ½ log₄ n − O(log log n). Not covered by fat
bicliques, by χ_f (≤ 4), or by Theorem E. Same for random subgraphs of S^(r) (sparsify top level).

Large girth (TODO): p ≈ n^{-1+1/(g-1)} still gives δ → ∞ (rate log₄ n /(g-1)); need the alteration
step (delete short-cycle edges) to keep every t×t grid dense. Expected short cycles n^{1+ℓ/(g-1)} ≪
edges n^{2+1/(g-1)}, but robustness for all grids needs a careful argument.

Refined picture: all proofs = random orientation + short cycles inside locally (pseudo-)dense pieces
+ a type argument putting two equal colours in one piece. A counterexample must avoid local
density at every scale, hereditarily, with χ = O(log Δ) in every subgraph.

## 9. Theorem F: large girth in the boundary class still has δ → ∞ (paper)

For all g, k: subgraphs H' of S_n with girth > g, Δ ≈ n^θ (θ < 1/(g+1)), χ ≤ (g+1) log Δ, χ_f ≤ 4 and
δ(H') ≥ θ log₄ n − O(log log n).
Construction: H_p (p = n^{-1+θ}); bad vertex = on a cycle of length ≤ g in H_p; H' = H_p minus all
edges at bad vertices (girth > g). t = C n^{1-θ} log n.
(1) Z = #bad vertices in I_j (or O_j): E[C(Z,s)] ≤ Σ over s witness cycles; union F has 2-edge-
connected components (e ≥ v), each with a root in I_j (≤ n choices; others ≤ Δ(S_n) ≤ n), so
E[C(Z,s)] ≤ K_{s,g} n^{θ s g}; Markov: P(Z ≥ t/2) ≤ K' n^{-s(1-θ(g+1))} ≤ n^{-3} for
s = 3/(1-θ(g+1)). Union over j and sides.
(2) Chernoff: every (t/2)×(t/2) grid of every B_j has ≥ p t²/8 edges in H_p (union over ≤ n^{t+1}).
(3) Any t×t grid of H' contains a (t/2)×(t/2) grid of good vertices, all its H_p edges survive, so
H' is t-dense (≥ 2t log₂(2tm) + 1 edges for C large) and Theorem B' gives the bound.
Meaning: large girth + bounded χ_f + χ = O(log Δ) do not by themselves give counterexamples; the
method needs only pseudo-random pieces at one scale. Remaining candidates must defeat pseudo-
randomness at every scale (e.g. hypergraph amalgamation constructions).

### §8 Lean status (1 Dec 2026)
SparseShift.lean (namespace E761Sparse, 469 lines, axioms propext / Classical.choice / Quot.sound):
- card_acyclic: an acyclic relation is determined by its reachability ranks, so at most
  (|X|+1)^|X| bit vectors give acyclic orientations (rank r(v) = #vertices reachable from v).
- card_badS, exists_good_sparse: union bound over middle vertex j and grids f × g.
- sparse_not_dicolorable (Theorem B′, subgraphs of S_n): K i j l = keep (i,j)~(j,l). If every
  t×t grid at every j keeps ≥ E edges and n · n^{2t} · (2t+1)^{2t} < 2^E, and n > 4^k(4kt+1),
  then sparseShift n K is not k-dicolourable.
- full_not_dicolorable: K ≡ True instance (checks the hypotheses are satisfiable).
Theorem F (random + alteration) is NOT formalized: needs probability (Chernoff, factorial moments).

## 10. Explicit 4-cycle-free example, Lean-verified (1 Dec 2026)
SparseShift.lean, theorem affine_dichromatic: for every k there are n and K such that sparseShift n K
has no 4-cycle (no K_{2,2}) and δ ≥ k + 1. Construction: n = p² (p prime, 4^a < p ≤ 2·4^a by
Bertrand), Fin (p²) ≃ 𝔽_p², keep (i,j)~(j,l) iff point i = (a,b) is on line l = (c,e): b + e = ac
(independent of j). Proof:
- aff_deg / aff_co: row degree p, two rows share ≤ 1 column.
- cover_bound (Cauchy–Schwarz): s distinct rows cover ≥ s d²/(s+d) columns; miss_lt: with s² ≥ p³,
  fewer than s columns are uncovered.
- aff_dense: split the t = m s grid rows into m blocks; each block meets ≥ t − s grid columns, so
  every t×t grid keeps ≥ m(t − s) edges. Parameters s = 2p·2^a, m = 16a + 14, a = 60·4^k(4k+1) + 5.
- sparseShift_noC4: every 4-cycle of a shift graph lies in one piece In(j) × Out(j) (16-case
  check), so codegree ≤ 1 kills all 4-cycles.
Deterministic, no probability. Rate is poor (a exponential in k) but δ → ∞.
Affine.lean is the scratch copy of the incidence lemmas (merged into SparseShift.lean).

## 11. Sparse tower and girth (1 Dec 2026)

### Lean (SparseGen.lean, namespace E761SparseGen; contains GenShift + SparseShift; axioms standard)
- sparseGen_not_dicolorable: Theorem B′ for the top level of the shift tower on (j+2)-tuples (any j),
  via exists_goodW (union bound over any Fintype W), sline / soriL, base_nb_sparse, then the
  unchanged typesStar + star_bound descent.
- sline_noC4: in a sparse line graph of an acyclic oriented graph every 4-cycle lies in one piece
  (16 cases; mixed ones by grind with a potential φ).
- affineGen_dichromatic j k: explicit 4-cycle-free subgraph of the shift graph on (j+2)-tuples with
  δ ≥ k+1 (rule: first coordinate of u on the line given by last coordinate of w).

### Girth numerics (python, tmp scripts)
- affine rule: pairs girth 5 (p = 5, 7); triples girth 6; 4-tuples girth 6 (p = 5).
- Girth lemma (paper): for acyclic D and D' ⊆ L(D) with pieces of girth ≥ g_p,
  girth(D') ≥ min(g_p, girth(D) + 2) (a cross-piece cycle visits r ≥ girth(D) pieces along a closed
  trail and turns at least twice, each turn costing ≥ 2).

### Obstruction: sparse LOWER levels do not work with this method
Lift at a sparse level needs every θ×θ grid to have > 2sθ edges, so θ ≳ s n/d (piece density d/n),
while s from the level above is ≳ t ≈ n/√d and a charge bound is informative only for s ≪ d.
Needs d ≫ n^{2/3}; girth-6 pieces have d ≤ √n, girth-8 pieces d ≤ n^{1/3}. So the high-girth route
must sparsify only the top level and kill cross-piece cycles there.

### Graph rule K(i,j,l) = H(i,l) on pairs (H a graph on Fin n)
Numerics (greedy H): girth(H) = 6, 7, 8 → girth of sparse S_n = 6, 7, 8; girth(H) = 9 → 8.
Cap 8 explained: an 8-cycle using 4 H-edges each with two middles (e.g. {0,92} with middles 1, 72).
Any rule depending only on the outer pair (i, l) has this cap.
Paper consequence: with H = non-bipartite Ramanujan graphs (LPS, degree d → ∞, girth ≥ 8),
expander mixing gives t-dense grids for t ≈ 4n/√d, so δ → ∞ with girth 7 or 8 (explicit, modulo LPS
and a proof of girth ≥ min(girth H, 8), currently numerical only).
Beyond 8 deterministically: the rule must depend on the middle j, i.e. a 3-uniform ordered triple
system with ~n^{2+θ} triples avoiding small configurations (e.g. 6 vertices / 8 triples) with
pseudo-random pieces: Brown–Erdős–Sós flavour. Random (Theorem F) does it; explicit is open here.

## 12. Girth of the H-rule: proved (computer-assisted); prior work for Theorem E

PRIOR WORK (must cite): Aboulker, Havet, Pirot, Schabanel (arXiv 2403.02298, Minimum acyclic number and maximum dichromatic number [CORRECTED 2026-12-06; was misattributed to 2008.09888, which is Gishboliner–Steiner–Szabó])
prove χ(G) ≤ 2 δ(G)(1 + log₂ n) via a random orientation in which every acyclic
set is (2 log₂ n + 1)-sparse. Theorem E (§7) is the log Δ refinement via LLL; present it as such.

H-rule girth theorem: for any graph H on [n], the sparse shift graph keeping (i,j)~(j,l) iff
{i,l} ∈ H has girth ≥ min(girth(H), 8), and 8 is sharp.
Proof: a cycle of length L in S_n uses ≤ L+1 numbers, so it is order-isomorphic to a cycle in
S_{L+1}. Exhaustive check (cyc_enum.py): for L = 3..7 every such cycle (1, 6, 20, 568 cycles for
L = 4..7) has outer-pair graph containing a cycle (length ≤ L), so H has a cycle of length ≤ L.
For L = 8, 84 cycles in S_9 have forest outer-pair graphs (each outer pair used with two middles).
With H = non-bipartite LPS Ramanujan graphs (girth ≥ 8, d → ∞, λ ≤ 2√d): explicit girth-8
subgraphs of S_n with Δ ≤ 2d, χ ≤ log₂ n, δ → ∞ (paper; uses LPS + expander mixing + Theorem B′).

Failed: colouring rule (i,j,l) kept iff point(l) on line L(c(i,j)) (c a proper edge colouring of
K_n): girth 5 (q = 5, 7). Density n^{-1/2} pieces generically have many 5-cycles; beyond girth 8
explicitly needs density n^{-1+θ} pseudo-random middle-dependent triple systems.

## 13. Generalized Mycielskians (candidate family, started)
Iterated generalized Mycielskians with growing r: χ → ∞ (topological), χ_f bounded (Tardif's formula
χ_f(M_r(G)) = χ_f(G) + 1/Σ_{i<r}(χ_f(G)−1)^i, increments summable when r grows), odd girth large.
log n ≈ k log k for χ = k, so Theorem E and Aboulker et al give nothing. Literature search: no
result on their dichromatic number found. Exhaustive CEGAR with z3 (dicol.py):
- Grötzsch: δ = 2 (splits into two induced forests).
- M_2(M_2(C5)) (23 vertices, χ = 5): δ = 2, every orientation 2-dicolourable (86 CEGAR rounds).
- M_2(M_3(C5)) (33 vertices, χ = 5): δ = 2 (528 rounds, 13 min).
- Upper bound (easy, paper): δ(M_r(G)) ≤ δ(G) + 1 (level 0 with a δ(G)-dicolouring, odd levels one new
  colour, even levels ≥ 2 reuse a level-0 colour, apex the colour not on the top level). Orientations
  whose shadow arcs follow G's orientation project homomorphically, so forcing +1 needs disagreeing arcs.
- Dense bases: M_2(K7) (15 v, χ 8) and M_3(K7) (22 v): δ = 3 = δ(K7) (no +1; consistent since K8..K10
  also have δ = 3). Running: M_2(K10) (χ 11, same as K11 which has δ = 4), M_2(M_2(K7)).
- Solver dicol2.py: incremental z3, linear cycle encoding (set W, every w ∈ W has an out-arc into W in
  its colour class); validated on K6 (no), K7 (yes), M_2(M_2(C5)) (no).
- Ordinary Mycielski M^4(C5) (95 v, 755 e, χ = 7): δ ≥ 3, certified (a random orientation; two z3
  encodings agree: integer ranks and global precedence order). Ordinary M^3(C5) (47 v, χ = 6): heuristic
  found nothing in 3 × 15 min (no conclusion). Consistent with Mohar–Wu (χ_f grows in this tower).
- Random orientations (one z3 check each): M_3^3(C5) (148 v, χ 6): 0/3 reach δ ≥ 3;
  M_3^4(C5) (445 v, 4543 e, χ 7): 3/3 reach δ ≥ 3 (integer-rank encoding only). Same picture as the
  ordinary tower: δ = 3 appears by χ = 7 and random orientations suffice. Fixed r still has slowly
  growing χ_f; the bounded-χ_f regime needs r growing per step (next).
- M_4^3(C5) (341 v, χ 6): 0/3 random orientations reach δ ≥ 3. M_4^4(C5) (~1700 v, χ 7): z3 timed out
  at 600 s (unresolved; timeouts crash the parser, so no earlier result was a misread timeout).
- Random orientations cannot detect δ ≥ 4 at these sizes: 0/20 even for K11 (true δ = 4).
- New solver re-proves δ(K11) ≥ 4 in 709 rounds (92 s). Exact M_2(K10) δ ≥ 4 search running.

## 14. Mycielskians via shift-graph embeddings (2026-12-01)

Context. Mohar–Wu (Forum Math. Sigma 2016) prove the fractional ENL: δ bounded ⇒ χ_f bounded. Tardif:
χ_f(M_r G) = χ_f(G) + 1/Σ_{i<r}(χ_f(G)−1)^i, so fixed-r Mycielski towers have χ_f → ∞ and are already
covered by Mohar–Wu. Only towers with r growing fast (bounded χ_f) are open.

Shift graphs are in the open regime. χ_f(S(n,s)) ≤ 4 for all n, s (random A ⊆ [n]: tuples with first entry
in A, second not, are independent; each tuple is caught with probability 1/4). Odd girth of S(n,s) is
2s+1 (computed s = 2, 3, 4). Computed χ_f: S(9,2) 2.85, S(9,3) 2.4. So the Lean results (δ → ∞ for S(n,s))
prove ENL for a bounded-χ_f family with arbitrarily large odd girth, which Mohar–Wu does not reach.

Lemma (proved by hand). S(n+1,2) ⊆ M(S(n,2)) (ordinary Mycielski), elements 1..n+1:
(i,j), j ≤ n−1 → level 0 (i,j); (n−1,n+1) → level 0 (n−1,n); (h,n) → shadow of (h,n);
(i,n+1), i ≤ n−2 → shadow of (i,i+1); (n,n+1) → apex. Each edge type (a,b)~(b,c) checks directly.
With S(5,2) ⊆ M(C5) and monotonicity of M under subgraphs: S(t+4,2) ⊆ M^t(C5), so δ(M^t C5) → ∞
(new elementary proof; the result itself follows from Mohar–Wu).

General half-lemma (any r). Tuples ending in n+1 form an independent set; (p,n+1) has neighbourhood
{(c,p)} = in-neighbours of (p,n). So S(n+1,r) minus J := {tuples ending (n,n+1)} ⊆ M_r(S(n,r)), with
S(n,r) on level 0 and (p,n+1) at the level-1 shadow of (p,n).

SAT data. S(n+1,r) ⊆ M_r(S(n,r)) for r = 3 (n ≤ 8) and r = 4 (n ≤ 9). Fails for tuple length s < r:
S(n+1,2) ⊄ M_3(S(n,2)), M_3(M_3(·)), M_3^3(·); S(7,3) ⊄ M_4(S(6,3)), M_4(M_4(S(6,3))).

Obstruction (proof sketch). Every odd cycle through the apex of M_r(G) has length ≥ 2r+1. If every vertex
of H lies on an odd cycle of length ≤ 2s+1 < 2r+1, then H ⊆ M_r(G) avoids the apex, and (v,i) ↦ v is a
homomorphism H → G. So in towers whose r eventually exceeds s, the shift graphs S(·,s) inside have
bounded χ. Fixed-length shift graphs cannot witness δ → ∞ in bounded-χ_f Mycielski towers. A different
witness family (growing odd girth, e.g. s growing with the tower) or a different argument is needed.
(Check needed: every vertex of S(n,s), n ≥ 2s+1, lies on a (2s+1)-cycle.)

## 15. Novelty check for finite shift graphs (2026-12-01)
- Soukup, arXiv 1608.06981, Thm 4.5: Sh_n(exp_n(κ)) → (C⃗4)^1_κ for 2 ≤ n < ω, so χ⃗(Sh_n(exp_n κ)) > κ.
  Proof is cardinal-indexed (stationary sets S^λ_{κ+}); stated for cardinals κ, not obviously finite κ.
  Witness: monochromatic directed 4-cycle αR → Rβ → ... (same shape as ours). Cor 4.6: digraphs with
  arbitrarily large dichromatic number and large odd girth. Our finite theorem is the finite analogue;
  credit Soukup prominently as the source of the idea/statement in the infinite setting.
- Sadhukhan, arXiv 2308.14010 (shift graphs, AOP orientations): no dichromatic results.
- erdosproblemaday.com report 761 (AI-written, 2026-07-27): no shift graphs, no Mycielski graphs.
  Lists AKS 1997, Mohar–Wu 2016, Harutyunyan–Puig i Surroca 2025 (Kneser δ ≥ χ/16),
  Harutyunyan–Picasarri-Arrieta–Puig i Surroca arXiv 2603.01020 (list version).
- Not found: any statement that finite shift graphs have δ → ∞, or that this gives ENL for a
  bounded-χ_f family. Novelty: likely new as a finite theorem, but close to Soukup; an expert should judge.

## 16. Option 2: witnesses inside growing-r towers (2026-12-02)
Obstruction (rigorous). Give vertices of M_r(G) their level (apex = r). Every edge changes level by 1
except level-0 edges, so an odd closed walk uses a level-0 edge, and one through the apex has length
≥ 2r+1. Hence if every vertex of H lies on an odd cycle of length ≤ 2s+1 < 2r+1, every homomorphism
H → M_r(G) misses the apex, and (v,i) ↦ v gives H → G. For fixed s, in a tower whose r_i exceed s from
step i* on, S(·,s) ⊆ T_t implies χ(S(·,s)) ≤ χ(T_{i*}).

One-step embeddings S(n+1,s) ⊆ M_r(S(n,s)) (SAT): true for (s,r) = (3,3), (4,3), (4,4), (5,4), (6,4)
at moderate n; false for (3,2), (4,2), (5,2), (5,3) and for r > s. So a fixed s gains elements only at
steps with r in a window just below s. Bounded-χ_f towers need r_t ≳ 2 log₂ t, so each r value appears
~2^{r/2} times; S(·,s) then reaches only n ≈ 2^{s/2}, where χ(S(n,s)) ≈ log^{(s−1)} n is tiny.
Conclusion (heuristic beyond fixed s): shift graphs are the wrong witnesses for bounded-χ_f towers.

Data, growing-r towers from C5 (random orientations, exact CaDiCaL check with lazy cycle cuts):
  r = [2,3,4] (137 v, χ 6): 0/6 need 3 colours;  r = [3,4,5] (326 v, χ 6): 0/6
  r = [2,3,4,5] (686 v, χ 7): 6/6 need 3 colours, so δ ≥ 3
  r = [3,4,5,6] (1957 v, 23415 e, χ 7): 3/3 need 3 colours, so δ ≥ 3
  r = [3,3,3] (148 v, χ 6): 0/6;  r = [3,3,3,3] (445 v, χ 7): 6/6
Every tower shape tested: no random orientation reached δ ≥ 3 at χ ≤ 6; all did at χ 7, independent of r.
- Novelty check, round 2 (2026-12-02):
  * Soukup Thm 4.5 does not finitize as written: the orientation diagonalizes over all colourings
    (stage β handles colouring g_β; finitely many vertices cannot list all colourings), and the proof uses
    κ-closed elementary submodels, stationary S^λ_{κ+}, and cf(exp_{n−1}κ) > exp_{n−2}κ. Our proof is a
    counting/union-bound argument, a different mechanism.
  * All 8 papers citing Soukup (Semantic Scholar): none treats finite shift graphs (checked text of
    Joó 1908.07264, Joó 1905.00782, Ellis–Joó–Soukup 1909.00873, Sadhukhan 2401.00829; titles of the rest).
  * arXiv full searches ("shift graph(s)", "Neumann-Lara", dichromatic, dicolo(u)ring): only Soukup and
    Sadhukhan 2308.14010 connect shift graphs to orientations; neither has finite dichromatic results.
  * No general theorem covers it: Mohar–Wu needs χ_f → ∞ (shift graphs have χ_f ≤ 4); AHPS-type bounds
    δ ≥ χ/O(log n) are vacuous since χ(S_n) ≈ log n; ENL results for Kneser/tournaments do not apply.
  * Palomar registry: no entries for Erdos 761, shift graph, dichromatic shift, Neumann-Lara shift.
  * Residual risk: folklore, Erdős–Neumann-Lara 1979 paper itself (not checked), non-arXiv literature.
- Re-check (2026-12-06):
  * arXiv newest-first sweeps (dichromatic, Neumann-Lara, shift graph, dicolo(u)ring) back to mid-2025, plus
    full-text grep of 10 recent papers: no finite shift-graph dichromatic result, nothing on Mycielski δ.
    Nearest: 2607.22044 (random orientations of pseudorandom triangle-free graphs; those have large χ_f),
    2601.16342 Kaiser–Stehlík–Škrekovski–Toft (critical subgraphs of shift graphs, undirected),
    2607.23754 (set-defined classes, shift graphs, χ-boundedness, no orientations), 2603.01020 (list version).
  * formal-conjectures PR #7477 (merged 2026-10-22) added ErdosProblems/761.lean: parts i, ii open,
    variants.parts_ii_imp_i; no shift/Kneser/Mycielski/fractional variants.
  * Lean re-verified in ~/fc (Lean v4.33.1): ShiftGraphs, GenShift, SparseShift, SparseGen all exit 0;
    shift_dichromatic, tupleShift_dichromatic, genShift_dichromatic, affine_dichromatic,
    affineGen_dichromatic, sparse_not_dicolorable, sparseGen_not_dicolorable use only
    propext, Classical.choice, Quot.sound. No sorry/native_decide/axiom/double quotes in the files.

## 17. Correction to §14/§16 (2026-12-06)
FALSE: "every vertex of S(n,s) lies on a (2s+1)-cycle". Many do not (S(8,3): 36 of 56).
What the obstruction needs is odd closed WALKS (homomorphisms map walks to walks):
- vertices in bipartite components (e.g. isolated (1,x,n)) lie on no odd walk; harmless (χ ≤ 2);
- numerically (s ≤ 5, n ≤ 12) every other vertex lies on an odd closed walk of length ≤ s² + s + 1
  (max values 7, 13, 21, 31 for s = 2..5, stable in n). UNPROVED in general.
Rigorous statement: if every vertex of H lies on an odd closed walk of length < 2r+1 (or in a bipartite
component), then every hom H → M_r(G) avoids the apex modulo bipartite parts, and χ(H) ≤ max(χ(G), 2).
So the shift-graph obstruction is rigorous only for r > (s²+s)/2 GIVEN the walk bound; SAT shows failure
already for r > s.

## 18. Paper: Section 6 added (2026-12-06)
Theorem E re-proved for the paper with constant +10 (was +13): acyclic orientations are determined by
in-degree sequences (≤ ∏(d+1)), connected b-sets through a vertex ≤ (4Δ)^{b-1} (DFS encoding),
x_B = (8Δ)^{-|B|}; needs m − 1 ≥ 2 log₂(8e) + 4 log₂(Δ+1) (2 log₂(8e) ≈ 8.885).
Theorem F re-proved with 3^k types: δ ≥ θ log₃ n − O(log log n); factorial moment with first-visit
vertex encoding (each new vertex ≤ n choices, e(F) ≥ v(F) since min degree 2).
Girth-8: cyc_enum.py re-run (0,1,6,20,568 cycles for L = 3..7, none with forest outer pairs; 84/4545
at L = 8). LPS X^{p,q} with p⁴ ≤ q ≤ 2^{√p} (Siegel–Walfisz), condition 3^k ≤ d/(10k(λ+7 log₂ n)),
δ ≥ ½ log₃ d − O(log log d).

## 19. Erdős 1979 (Manitoba, Congr. Numer. 27) read (2026-12-06)
Source: users.renyi.hu/~p_erdos/1980-30.pdf (image scan), §III, pp. 17–21, all pages read.
- Defines d_k(G) = dichromatic number (max over orientations); asks: is h(ℓ) = min{d_k(G): k(G)=ℓ}
  unbounded? "We could not even prove that h(ℓ) > 2 for ℓ > ℓ_0."
- Results announced (with Neumann-Lara): d_k(K_n) = Θ(n/log n); d_k(K_n(n)) = n (complete n-partite);
  composition G[\bar K_m] has d_k = k(G) for large m; d_k(G(n)) = Θ(n/log n) for almost all G(n);
  for every r, ℓ a graph with girth > r and d_k ≥ ℓ; f_d(n,k) = n²/(2(k−1)) + O(n^{2−1/k}).
- Asks: does max degree ≤ n force d_k(G) = o(n), perhaps < cn/log n?
- NO mention of shift graphs, line digraphs, Kneser graphs or any bounded-χ_f family.
Consequences: main theorem novelty unaffected. Large girth + large δ is theirs (1979); our Thm F's
content is girth inside shift graphs with χ_f ≤ 4. Paper §6 now credits both points.

## 20. Neumann-Lara 1982 (JCTB 33, 265–270) read in full (2026-12-06)
Digraph paper only. Defines acyclic colourings and d_k(D); d_k(G*) = χ(G) for the symmetric digraph.
Results: minimal n-dichromatic digraphs are strong with no cutpoints; d_k = max over strong components;
no odd cycles implies d_k ≤ 2; recolouring lemma via p-stable sets; minimal (k+1)-dichromatic digraphs
have many arc-disjoint cycles of prescribed residues mod m, every arc on an odd cycle of length ≥ k
(extends Erdős–Hajnal), strongly k-arc-connected (extends Dirac); d_k(D) ≤ min(Δ⁺, Δ⁻) + 1;
d_k(D[H]) ≥ d_k(D) + d_k(H) − 1. Last paragraph: Erdős and Neumann-Lara "introduce and investigate"
the undirected dichromatic number in a forthcoming paper ("On the dichromatic number of a graph, in
preparation", ref [4]); cites the 1979 Manitoba paper as ref [2].
NO mention of shift graphs, line digraphs, Kneser graphs, fractional χ, or the large-χ question.
Novelty unaffected; no paper change needed. Ref [4] appears never to have been published (the problem
literature cites the 1979 Manitoba paper as the source).

## 21. Expert-style review (Fable 5.2 referee, 2026-12-06) and revision
Verdict major revision, core correct. Main finding: Step 4 of Theorem B only uses out-heavy sets, so
2^k types suffice and every class is k(t−1)-charged: χ(D) ≤ 2^k(2k(t−1)+1). Hence
δ(S^(2)_n) ≥ log₂ n − 2 log₂ log₂ n − O(1) = χ − O(log χ). Checked by hand and in Lean:
E761Shift.count_core2 and E761Shift.shift_dichromatic_of_lt (2^k(384kL+1) < 2^L ⇒ δ(S_{2^L}) ≥ k+1),
E761Sparse.count_core2 and sparse_not_dicolorable2. Lift lemma becomes 2^K colours, 2Ks-charged
(paper only; GenShift.lean keeps 4^K, enough for unboundedness).
Other fixes: Lemma 2.2/Theorem 5.1 count N Δ^{2t} (matches Lean), AHPS reference, Lean scope stated
exactly, Rödl/Mohar–Wu logic, Kneser positioning, Soukup 4-cycle remark, Harner–Entringer and
Harutyunyan–Mohar cited, notation clashes (β, b, ρ), Siegel–Walfisz ineffectivity noted.
Second review (same day): no mathematical errors. Key point, checked against Soukup's text: his
Theorem 4.5 has no restriction on κ (κ = ω is explicitly in view) and his Theorem 3.10 is compactness
for dichromatic number, so qualitative unboundedness for every r follows from Soukup. Paper reframed:
title now "The dichromatic number of shift graphs"; novelty = quantitative near-tight bounds
(log₂ n − 2log₂log₂ n − O(1) for pairs; log^{(r−1)} n − o(1) for r ≥ 3, written out), elementary proof,
sparse versions, formalisation. Also fixed: "every subgraph" claim, Section 7 accuracy (4kt+1 constant,
outer-pair orientation, existential C4 statements), open question 1 (small n differ), refs (HE72 vol,
Soukup JGT 88 (2018), Bokal et al. 2004).
