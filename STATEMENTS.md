# Statements, check levels, and suitability for formalization

## Check levels

Check levels are written "same-family k / cross-family m". They count the independent checks as recorded in the project's checking notes:
- same-family means checkers built on the same model family as the derivers;
- cross-family means one checker built on a different model family.

Where a confirmation pass reconciled a cross-family report, it is counted in the same-family number and marked "+confirm".

Provenance: the derivations were developed with AI assistance and checked by AI models of two different families.

Model for every statement: XOR–AND circuits over F_2, with fan-in-2 AND gates, XOR gates and constants free, unrestricted depth and degree, and exact computation on all inputs. L is the least number of AND gates. MM_n is n×n matrix multiplication over F_2, and N = n².

## Part I. Results that passed both a same-family and a cross-family check

| # | Statement | Hypotheses | Check level | Lean suitability |
|---|---|---|---|---|
| T1 | L(MM_n) > (257/128)·n² | all integers n ≥ 10^6 | same 1 / cross 1. The added parameters and certificate were checked once in each family. All lemmas it uses (rows L-moves, L-chain, L-agr, L-dens, L-count, L-seq, L-block, L-proj, L-tab, P-Z) passed both families separately. | Lemmas: yes. Certificate: about 10^9 integer operations, so feasible only with a verified external checker or native evaluation (see below). |
| T2 | L(MM_n) ≥ 2n² + ⌊n/100⌋ + 1 | all integers n ≥ 400 | same 1 (derivation) + same 2 (floor-chain lemma) / cross 1 (+confirm) | Good candidate: one closed-form inequality, no large certificate. |
| T2′ | the same bound | n ≥ 316 (closed form); n ≥ 125 (exact integer sum of the density bound); with Δ = 0, 2n² + 1 for n = 40, 43, 44, 45 and n ≥ 47 | same 1 / cross 1 (+confirm) | The n ≥ 316 case is the same proof. The other cases need a per-n exact computation with big integers; omitted from PROOF.md. |
| T3 | L(MM_n) > (2 + 1/1400)n² for n ≥ 1200; > (2 + 1/400)n² for n ≥ 2500; > (2 + 1/300)n² for n ≥ 10^4; > (2 + 1/280)n² for n ≥ 2·10^4; > (2 + 1/270)n² for n ≥ 2·10^5 | as stated | same 1 / cross 1 (+confirm), row by row | Good candidate: certificate of about 80 rational points, checkable with `norm_num` or `decide` on ℚ. |
| T3′ | L(MM_n) > (2 + 1/320)n² for n ≥ 2·10^5, without bound (C) | as stated | same 1 / cross 1 (+confirm) | Superseded by T3; not stated in PROOF.md. |
| T0 | L(MM_n) > (2 + 1/1400)n² for n ≥ 10^6, and n ≥ 138,843 with the same certificate | as stated | same 1 / cross 1 (+confirm) | Superseded by T3 and T1. |
| T0′ | L(MM_n) > (2 + 1/130)n² | n ≥ 10^6 | same 1 / cross 1 (+confirm); certificate at scale 10^8 | Superseded by T1. Its certificate is a superseded control and is not part of this note. |
| T4 | L(MM_n) ≥ 2n² + 1 | n ≥ 38 | same 1 / cross 1 (+confirm) | Not proved in PROOF.md: it uses a separate path-wise certificate. It is recorded here only for completeness. |
| L-chain | Lemma 2.1 (floor-chain lemma), both orientations, and the symmetric form | all a, c ≥ 1, W ≠ 0 | same 2 / cross 1. The two written proofs are counted as one construction, not as two independent proofs. | Very suitable: pure finite linear algebra over F_2. Needs a definition of valid moves and chains. |
| L-moves | Lemmas 1.1–1.4 (restriction, last gate, substitution, soundness of P) | n ≥ 1, K ≠ 0 for 1.2 | same 2 / cross 1 | Suitable. Needs a circuit model; see below. |
| L-agr | Lemma 3.1 ((3/4)^s) and Lemma 3.2 (bilinear agreement at the zero map) | any F; bilinear F_K | same 2 (+confirm) / cross 1 | Suitable: finite probability over F_2^m; the Fourier step can be done by counting. |
| L-dens | Lemma 3.3 (density identity), Lemma 3.4 (Gaussian bounds, rank probability), agr(MM_n) ≤ 4(n+1)2^{−3N/4} | all n ≥ 1 | same 2 / cross 1 | Suitable. Gaussian binomials partly exist in Mathlib (counting of subspaces); some work is needed. |
| L-count | Lemma 3.5 (D), (E) | any subspace D_0; 0 ≤ r ≤ s ≤ n | same 2 / cross 1 | Suitable. |
| L-seq | Lemma 4.1: G_t and its three lower bounds; transposition | the descending chain built by Lemma 1.2 | same 2 / cross 1 | Suitable once the moves are formalized. |
| L-block | Lemma 5.1, 5.2, 5.3 (A1), (A2), (B) and transposes | budget L(MM_n) ≤ 2N + σ; K = K_t of the fixed chain; u > 0 | same 2 / cross 1 | Suitable; real-number inequalities over ℚ. |
| L-proj | Lemma 5.4 (projection lemma, with the second term and any J) | any subspace K | same 2 / cross 1 | Very suitable: short linear-algebra proof. |
| L-rank | Lemma 5.5 (nj ≤ sb + d′_{J_0}) | setting of Lemma 5.3 | same 1 / cross 1 (+confirm) | Suitable. |
| L-tab | Lemma 6.1 (validity of iterated tables, rows and columns simultaneously) and Lemma 6.2 (several times) | budget; fixed chain; covers with 0 ≤ l_k < r_k ≤ 1; h ≥ e + 3/n | same 2 / cross 1 | Suitable: induction on i, given L-block and L-proj. |
| L-A | Lemma 10.1 (Lemma A) | n ≥ 2; t = qn + r with 1 ≤ r ≤ n − 1; chain(K) ≤ 2n − q − 1; all columns alive; for the conclusion d_M ≤ r also all rows alive and s ≤ n − q − r − 1 | same 1 / cross 1 (+confirm) | Suitable: finite linear algebra plus Lemma 2.1. |
| L-B | Lemma 10.2 (Lemma B) | loaded chain at all times; full support at t_q; the four inequalities listed | same 1 / cross 1 (+confirm) | Suitable. |
| P-Z | Proposition 11.1 (limit of the certificate type), with the explicit premises 0 ≤ τ, τ_v ≤ 1, e ≥ 0, h ≥ e, covers of [0, B_1(z)] when U(z) > 0, shifts δ_v ≥ 0 (final time shift 0), and the finite-n_0 remark | as stated | same 1 / cross 1. The cross-family check required the implicit premises to be written out; this is done. | Suitable: real analysis on [0, 1] with a few rational facts. |

## Part II. Further results (single-family check only). Not used in PROOF.md.

- Lower thresholds for the T3 certificates. The same certificates were reported to work for:
  - 1/1400 from n ≥ 1,004; 1/400 from n ≥ 2,469; 1/300 from n ≥ 7,742; 1/280 from n ≥ 19,871; 1/270 from n ≥ 153,432;
  - without bound (C): 1/320 from n ≥ 82,528, 1/1400 from n ≥ 1,233, 1/400 from n ≥ 4,562, 1/350 from n ≥ 9,913, 1/330 from n ≥ 22,989.

  Check level: one checker.
- A weaker leading-constant theorem by a different route: L(MM_n) ≥ 2n² + ⌊n²/131072⌋ + 1 for n ≥ 63,765, stated for a game value that lower-bounds L. Check level: one same-family checker, no cross-family check. Superseded numerically by T1 for n ≥ 10^6.
- A ceiling for the game-value method used in T2: the game value is at most n(a + c − 1) + c − 1 for the moves D, P, F alone, which gives 2n² − 1 in the square case. Check level: one same-family checker; not re-checked cross-family. It is relevant to "Scope", but it is not stated in PROOF.md.
- Restatements of T1–T3 as lower bounds on a game value rather than on L. Only the L-forms passed the cross-family check.

Excluded entirely:
- the claim that 2 + 1/127 fails for the type (only specific parameters were tried);
- decimal margins;
- small-size exhaustive checks as evidence for general statements.

## Formalization notes

Definitions needed:

1. Circuit. A list of AND gates. Gate i is a pair of affine forms over F_2 in the inputs and gates 0..i−1. Outputs are affine forms. Semantics is evaluation on Fin m → ZMod 2. L(F) := the least number of gates (Nat.find over existence). Inputs: X : Fin n × Fin n → ZMod 2 and Y likewise.
2. Matrices and subspaces. Matrix (Fin n) (Fin n) (ZMod 2). Submodules K. The pairing ⟨A, B⟩ = ∑ A i j * B i j. K^⊥ via `LinearMap.BilinForm` or by hand. F_K given by a basis; better, state L(K) through "some circuit computes, for every C in K, a gate-affine form equal to f_C". This avoids choosing a basis.
3. Dead and alive functionals, K[M], K⟨Q⟩, moves P(M, Q) with validity, and chain(K). The chain is cleanest as an inductive predicate `Reach K K' g`, read "from K, valid moves reach K′ dropping g directions". Then chain(K) ≥ g means ∃ K′, Reach K K′ g.
4. Agreement. agr(F) := max over affine A of #{x : F x = A x}/2^m, kept as natural-number counts to avoid reals.
5. Densities. Every probability can be written as a count over the finite sets Fin n → Fin n → ZMod 2. Logarithms appear only in Lemma 3.1 → L ≥ log_{4/3}; keep the exponential form 4^L · agr_count ≥ 3^L · 2^m.

Recommended scope, in order:
- (a) Lemma 2.1 (floor-chain lemma) and Lemma 5.4. These are self-contained linear algebra.
- (b) The circuit lemmas 1.2–1.4 and 3.1–3.2.
- (c) Theorem 2 (n ≥ 400). It uses only (a), (b), Lemmas 3.3–3.4 and 4.1, Lemma A and Lemma B, plus one closed-form inequality.
- (d) Theorem 3 at n ≥ 1200 with the small rational certificate.
- (e) Theorem 1. The proof part is the same as (d) plus Lemma 6.1/6.2. The certificate needs about 11 tables × 10^4 grid points × up to 10^4 cover intervals × 3 iterations of integer arithmetic. That is too large for kernel evaluation. Use `native_decide`, a verified checker, or a coarser certificate for a weaker constant (none has been computed).
