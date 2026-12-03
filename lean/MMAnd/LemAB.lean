import MMAnd.Dual

/-!
# Lemma A (PROOF.md Lemma 10.1) and Lemma B (Lemma 10.2), square case `n × n`

* `lemmaA` : the part of Lemma 10.1 used in Theorem 2 (full support, `s ≤ s₀ = n - q - r - 1`):
  `d_M ≤ r` and `K[M]` has no dead column.
* `lemmaB_rows` / `lemmaB` : propagation of full support from time `t_q = qn + r` to
  `t_{q+1}`, for a loaded chain.
-/

namespace MMAnd

open Module Submodule Matrix

/-! ### Small helpers -/

section Helpers

variable {V W' : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [AddCommGroup W'] [Module F2 W'] [FiniteDimensional F2 W']

/-- Passing to a subspace of codimension `c` lowers the dimension of an image by at most `c`. -/
lemma image_drop (f : V →ₗ[F2] W') {K K' : Submodule F2 V} (h : K' ≤ K) :
    finrank F2 (K.map f) + finrank F2 K' ≤ finrank F2 (K'.map f) + finrank F2 K ∧
      finrank F2 (K'.map f) ≤ finrank F2 (K.map f) := by
  have h1 := finrank_map_add_inf_ker f K
  have h2 := finrank_map_add_inf_ker f K'
  have h3 : finrank F2 (K' ⊓ LinearMap.ker f : Submodule F2 V) ≤
      finrank F2 (K ⊓ LinearMap.ker f : Submodule F2 V) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  have h4 := Submodule.finrank_mono h
  exact ⟨by omega, Submodule.finrank_mono (Submodule.map_mono h)⟩

lemma finrank_sup_le' (A B : Submodule F2 V) :
    finrank F2 (A ⊔ B : Submodule F2 V) ≤ finrank F2 A + finrank F2 B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

end Helpers

variable {n : ℕ}

lemma rowAnn_span_eq (m : Fin n → F2) :
    (rowAnn (F2 ∙ m) : Submodule F2 (Matrix (Fin n) (Fin n) F2)) = LinearMap.ker (rowL m) := by
  ext C
  rw [mem_rowAnn, LinearMap.mem_ker, rowL_apply]
  constructor
  · intro h; exact h m (Submodule.mem_span_singleton_self m)
  · intro h x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_vecMul, h, smul_zero]

lemma colAnn_bot :
    (colAnn ⊥ : Submodule F2 (Matrix (Fin n) (Fin n) F2)) = ⊤ := by
  ext C
  simp only [Submodule.mem_top, iff_true]
  intro ν hν
  rw [(Submodule.mem_bot F2).1 hν, mulVec_zero]

lemma dest_bot_right (K : Submodule F2 (Matrix (Fin n) (Fin n) F2)) (M : Submodule F2 (Fin n → F2)) :
    dest K M ⊥ = K ⊓ rowAnn M := by
  unfold dest; rw [colAnn_bot, inf_top_eq]

lemma exists_of_map_ne_bot {f : Matrix (Fin n) (Fin n) F2 →ₗ[F2] (Fin n → F2)}
    {K : Submodule F2 (Matrix (Fin n) (Fin n) F2)} (h : 0 < finrank F2 (K.map f)) :
    ∃ C ∈ K, f C ≠ 0 := by
  have hne : K.map f ≠ ⊥ := fun h' => by rw [h', finrank_bot] at h; omega
  obtain ⟨y, ⟨C, hC, rfl⟩, hy⟩ := (Submodule.ne_bot_iff _).1 hne
  exact ⟨C, hC, hy⟩

lemma vec_eq_zero_of_dot (x : Fin n → F2) (h : ∀ w : Fin n → F2, w ⬝ᵥ x = 0) : x = 0 := by
  funext i
  have := h (Pi.single i 1)
  simpa [single_dotProduct] using this

/-- Iterating Lemma 1.2 `k` times. -/
lemma iterate_last_gate (hn : 0 < n) : ∀ (k : ℕ) (K : Submodule F2 (Matrix (Fin n) (Fin n) F2)),
    k ≤ finrank F2 K → ∃ W ≤ K, finrank F2 W + k = finrank F2 K ∧ LK n W + k ≤ LK n K := by
  intro k
  induction k with
  | zero => intro K _; exact ⟨K, le_rfl, rfl, le_rfl⟩
  | succ k ih =>
    intro K hk
    have hK : K ≠ ⊥ := fun h => by rw [h, finrank_bot] at hk; omega
    obtain ⟨H, hH, hHd, hHL⟩ := last_gate n hn K hK
    obtain ⟨W, hW, hWd, hWL⟩ := ih H (by omega)
    exact ⟨W, hW.trans hH, by omega, by omega⟩

/-! ### Lemma A -/

/-- Lemma 10.1, the part used for Theorem 2. Let `K ⊆ F_2^{n×n}` have codimension
`t = qn + r`, satisfy `chain(K) ≤ 2n - q - 1`, and have all row and column functionals alive.
Then every row space `M` of dimension `s ≤ n - q - r - 1` has `d_M ≤ r`, and `K[M]` has no dead
column functional. -/
theorem lemmaA (q r : ℕ) (K : Submodule F2 (Matrix (Fin n) (Fin n) F2))
    (hdim : finrank F2 K + (q * n + r) = n * n)
    (hchain : ∀ g, CG K g → g + q + 1 ≤ 2 * n)
    (hcol : ∀ ν : Fin n → F2, ν ≠ 0 → ∃ C ∈ K, C *ᵥ ν ≠ 0)
    (hrow : ∀ m : Fin n → F2, m ≠ 0 → ∃ C ∈ K, m ᵥ* C ≠ 0)
    (M : Submodule F2 (Fin n → F2)) (hs : finrank F2 M + q + r + 1 ≤ n) :
    dM K M ≤ r ∧ colKer (K ⊓ rowAnn M : Submodule F2 (Matrix (Fin n) (Fin n) F2)) = ⊥ := by
  set W : Submodule F2 (Matrix (Fin n) (Fin n) F2) := K ⊓ rowAnn M with hWdef
  set J := colKer W with hJdef
  set Z : Submodule F2 (Matrix (Fin n) (Fin n) F2) := K ⊓ bilAnn M J with hZdef
  set M0 := M ⊓ rowKer Z with hM0def
  set J0 := J ⊓ colKer Z with hJ0def
  have hid := finrank_rowAnn_add K M
  rw [← hWdef, Fintype.card_fin] at hid
  have h51 := eval_count K M
  rw [← hWdef, ← hJdef, ← hZdef, ← hM0def, Fintype.card_fin] at h51
  have hbn : finrank F2 J ≤ n := by have := finrank_le_card J; rwa [Fintype.card_fin] at this
  -- `A = n - q - s ≥ r + 1`
  obtain ⟨A, hA⟩ : ∃ A, n = A + q + finrank F2 M := ⟨n - q - finrank F2 M, by omega⟩
  have hAr : r + 1 ≤ A := by omega
  have hWdimEq : finrank F2 W + r = n * A + dM K M := by
    have e : n * n = n * A + q * n + n * finrank F2 M := by
      calc n * n = n * (A + q + finrank F2 M) := by rw [← hA]
        _ = _ := by ring
    nlinarith
  have hn1 : 1 ≤ n := by omega
  have hWpos : 0 < finrank F2 W := by
    have : n * (r + 1) ≤ n * A := Nat.mul_le_mul_left n hAr
    nlinarith
  have hWne : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hWpos; omega
  -- complements
  obtain ⟨M1, hM1M, hM01, hM01sup⟩ := exists_compl_within (inf_le_left : M0 ≤ M)
  rw [← hM0def] at hM01 hM01sup
  obtain ⟨J1, hJ1J, hJ01, hJ01sup⟩ := exists_compl_within (inf_le_left : J0 ≤ J)
  rw [← hJ0def] at hJ01 hJ01sup
  have hM1d : finrank F2 M0 + finrank F2 M1 = finrank F2 M := by
    rw [← finrank_sup_of_inf_bot hM01, hM01sup]
  have hJ1d : finrank F2 J0 + finrank F2 J1 = finrank F2 J := by
    rw [← finrank_sup_of_inf_bot hJ01, hJ01sup]
  -- the two moves
  have hmove1 := Reach.move (K := K) ⊥ J0 (validP_col fun ν _ h0 => hcol ν h0)
  set K1 := dest K ⊥ J0 with hK1def
  have hZK1 : Z ≤ K1 := by
    intro C hC
    refine ⟨⟨hC.1, fun x hx => ?_⟩, fun ν hν => hν.2 C hC⟩
    rw [(Submodule.mem_bot F2).1 hx, zero_vecMul]
  have hZbil : Z ≤ bilAnn M1 J1 := fun C hC m hm ν hν => hC.2 m (hM1M hm) ν (hJ1J hν)
  have hvalid2 : validP K1 M1 J1 := by
    refine ⟨fun m hm hm0 => ?_, fun ν hν hν0 => ?_⟩
    · have hmM0 : m ∉ rowKer Z := by
        intro h
        have : m ∈ M0 ⊓ M1 := ⟨⟨hM1M hm, h⟩, hm⟩
        rw [hM01, Submodule.mem_bot] at this
        exact hm0 this
      rw [mem_rowKer] at hmM0
      push Not at hmM0
      obtain ⟨C, hC, hCm⟩ := hmM0
      exact ⟨C, ⟨hZK1 hC, hZbil hC⟩, hCm⟩
    · have hνJ0 : ν ∉ colKer Z := by
        intro h
        have : ν ∈ J0 ⊓ J1 := ⟨⟨hJ1J hν, h⟩, hν⟩
        rw [hJ01, Submodule.mem_bot] at this
        exact hν0 this
      rw [mem_colKer] at hνJ0
      push Not at hνJ0
      obtain ⟨C, hC, hCν⟩ := hνJ0
      exact ⟨C, ⟨hZK1 hC, hZbil hC⟩, hCν⟩
  have hmove2 := Reach.move M1 J1 hvalid2
  have hWdest : W ≤ dest K1 M1 J1 := by
    intro C hC
    refine ⟨⟨⟨⟨hC.1, fun x hx => ?_⟩, fun ν hν => hν.1 C hC⟩, fun m hm => hC.2 m (hM1M hm)⟩,
      fun ν hν => hJ1J hν C hC⟩
    rw [(Submodule.mem_bot F2).1 hx, zero_vecMul]
  -- the floor-chain lemma on `W`
  have hgam : gam W = n - finrank F2 J := by unfold gam; rw [Fintype.card_fin]
  have hbound : finrank F2 W ≤ (A + finrank F2 M0) * (n - finrank F2 J) := by
    by_contra hcon
    push Not at hcon
    have hfc := floor_chain_col' hWne (k := A + finrank F2 M0 + 1) (by omega)
      (by rw [hgam]; simpa using hcon)
    have hcg := CG.of_reach (hmove1.trans hmove2) hWdest hfc
    have := hchain _ hcg
    rw [finrank_bot, hgam] at this
    omega
  -- conclude `b = 0`
  have hv51 : finrank F2 M0 * (n - finrank F2 J) ≤ dM K M := h51
  have hAb : A * finrank F2 J ≤ r := by
    have e1 : (A + finrank F2 M0) * (n - finrank F2 J) =
        A * (n - finrank F2 J) + finrank F2 M0 * (n - finrank F2 J) := by ring
    have e2 : A * (n - finrank F2 J) + A * finrank F2 J = n * A := by
      rw [← mul_add, Nat.sub_add_cancel hbn, mul_comm]
    omega
  have hb0 : finrank F2 J = 0 := by
    by_contra hb
    have : A * 1 ≤ A * finrank F2 J := Nat.mul_le_mul_left A (by omega)
    omega
  have hJbot : J = ⊥ := Submodule.finrank_eq_zero.1 hb0
  refine ⟨?_, hJbot⟩
  -- with `b = 0`: `Z = K`, `M₀ = 0`
  have hZK : Z = K := by
    rw [hZdef, hJbot]
    ext C
    simp only [Submodule.mem_inf, and_iff_left_iff_imp]
    intro _ m _ ν hν
    rw [(Submodule.mem_bot F2).1 hν, mulVec_zero, dotProduct_zero]
  have hM0 : finrank F2 M0 = 0 := by
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro m hm
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨C, hC, hCm⟩ := hrow m h0
    have hm' : m ∈ M ⊓ rowKer Z := hm
    rw [hZK] at hm'
    exact hCm (hm'.2 C hC)
  rw [hM0, hb0, add_zero, Nat.sub_zero] at hbound
  have : finrank F2 W ≤ A * n := hbound
  nlinarith

/-- Chain bound from loadedness: `n · chain(K) ≤ L(K) ≤ n(2n - q) - 1` gives
`chain(K) ≤ 2n - q - 1`. -/
lemma chain_bound_of_load (q : ℕ) (K : Submodule F2 (Matrix (Fin n) (Fin n) F2))
    (hL : LK n K + 1 ≤ n * (2 * n - q)) (hq : q ≤ 2 * n) :
    ∀ g, CG K g → g + q + 1 ≤ 2 * n := by
  intro g hg
  have h := hg.sound n
  by_contra hcon
  push Not at hcon
  have : 2 * n - q ≤ g := by omega
  have := Nat.mul_le_mul_left n this
  omega

/-! ### Lemma B -/

lemma arith_B (n q : ℕ) (h : q + 2 ≤ n) : n * (2 * n - q - 2) + (q + 2) * n = 2 * (n * n) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = q + 2 + e := ⟨n - (q + 2), by omega⟩
  rw [show 2 * (q + 2 + e) - q - 2 = q + 2 + 2 * e by omega]
  ring

lemma arith_load (n q : ℕ) (hq : q ≤ 2 * n) : n * (2 * n - q) + q * n = 2 * (n * n) := by
  obtain ⟨e, he⟩ : ∃ e, 2 * n = q + e := ⟨2 * n - q, by omega⟩
  rw [he, Nat.add_sub_cancel_left]
  nlinarith

/-- Lemma 10.2 (Lemma B), rows. Let `K_{t_q} ⊇ K_{t_mid} ⊇ K_{t_{q+1}}` have codimensions
`t_q = qn + r`, `t_mid = (q+1)n - 1`, `t_{q+1} = (q+1)n + r`, let the chain be loaded at `t_q` and
`t_mid` (`t + L(K_t) ≤ 2N + r - 1`), and let `K_{t_q}` have full support. Under the numerical
conditions of Lemma 10.2, every nonzero row functional is alive in `K_{t_{q+1}}`. -/
theorem lemmaB_rows (hn : 0 < n) (q r : ℕ) (Kq Kmid Kq1 : Submodule F2 (Matrix (Fin n) (Fin n) F2))
    (h1 : Kmid ≤ Kq) (h2 : Kq1 ≤ Kmid)
    (dq : finrank F2 Kq + (q * n + r) = n * n)
    (dmid : finrank F2 Kmid + ((q + 1) * n - 1) = n * n)
    (dq1 : finrank F2 Kq1 + ((q + 1) * n + r) = n * n)
    (Lq : q * n + r + LK n Kq ≤ 2 * (n * n) + r - 1)
    (Lmid : (q + 1) * n - 1 + LK n Kmid ≤ 2 * (n * n) + r - 1)
    (hcol : ∀ ν : Fin n → F2, ν ≠ 0 → ∃ C ∈ Kq, C *ᵥ ν ≠ 0)
    (hrow : ∀ m : Fin n → F2, m ≠ 0 → ∃ C ∈ Kq, m ᵥ* C ≠ 0)
    (hr1 : 1 ≤ r) (hs0 : q + r + 3 ≤ n) (hc1 : 2 * r + 2 ≤ n) (hc2 : q + 3 * r + 3 ≤ n) :
    ∀ m : Fin n → F2, m ≠ 0 → ∃ C ∈ Kq1, m ᵥ* C ≠ 0 := by
  intro m hm0
  by_contra hdead
  push Not at hdead
  have hqn : q ≤ 2 * n := by omega
  have hchain := chain_bound_of_load q Kq (by have := arith_load n q hqn; omega) hqn
  have hA := lemmaA q r Kq dq hchain hcol hrow
  -- (a) the weight of `m`
  have hspan : finrank F2 (F2 ∙ m) = 1 := finrank_span_singleton hm0
  set W0 : Submodule F2 (Matrix (Fin n) (Fin n) F2) := Kq ⊓ rowAnn (F2 ∙ m) with hW0def
  have hdm : dM Kq (F2 ∙ m) ≤ r := (hA (F2 ∙ m) (by omega)).1
  have hid0 := finrank_rowAnn_add Kq (F2 ∙ m)
  rw [← hW0def, Fintype.card_fin, hspan] at hid0
  have hu0 : finrank F2 (Kq.map (rowL (κ := Fin n) m)) + finrank F2 W0 = finrank F2 Kq := by
    have := finrank_map_add_inf_ker (rowL (κ := Fin n) m) Kq
    rw [← rowAnn_span_eq] at this
    exact this
  -- (c) column weights in `W0`
  have hcolW0 : ∀ ν : Fin n → F2, ν ≠ 0 →
      n ≤ finrank F2 (W0.map (colL (ι := Fin n) ν)) + q + r + 1 := by
    intro ν hν
    by_contra hlt
    push Not at hlt
    set V := W0.map (colL (ι := Fin n) ν) with hVdef
    obtain ⟨M', hM'⟩ := Submodule.exists_isCompl (dotPerp V)
    have hM'd : finrank F2 M' = finrank F2 V := by
      have e1 := Submodule.finrank_add_eq_of_isCompl hM'
      have e2 := finrank_dotPerp V
      have e3 := finrank_le_card V
      rw [Module.finrank_fintype_fun_eq_card] at e1
      rw [Fintype.card_fin] at e1 e2 e3
      omega
    have hMd : finrank F2 ((F2 ∙ m) ⊔ M' : Submodule F2 (Fin n → F2)) + q + r + 1 ≤ n := by
      have := finrank_sup_le' (F2 ∙ m) M'
      omega
    have hker := (hA _ hMd).2
    apply hν
    have hνmem : ν ∈ colKer (Kq ⊓ rowAnn ((F2 ∙ m) ⊔ M') : Submodule F2 (Matrix (Fin n) (Fin n) F2)) := by
      intro C hC
      have hxV : C *ᵥ ν ∈ V :=
        ⟨C, ⟨hC.1, fun y hy => hC.2 y (Submodule.mem_sup_left hy)⟩, rfl⟩
      have hxP : C *ᵥ ν ∈ dotPerp (dotPerp V) := by rw [dotPerp_dotPerp]; exact hxV
      have hxM' : ∀ ℓ ∈ M', ℓ ⬝ᵥ (C *ᵥ ν) = 0 := fun ℓ hℓ => by
        rw [dotProduct_mulVec, hC.2 ℓ (Submodule.mem_sup_right hℓ), zero_dotProduct]
      apply vec_eq_zero_of_dot
      intro w
      have hw : w ∈ dotPerp V ⊔ M' := by rw [hM'.sup_eq_top]; trivial
      obtain ⟨p, hp, m', hm', rfl⟩ := Submodule.mem_sup.1 hw
      rw [add_dotProduct, (mem_dotPerp.1 hxP) p hp, hxM' m' hm', add_zero]
    rw [hker] at hνmem
    exact (Submodule.mem_bot F2).1 hνmem
  -- steps 1-2: the weight of `m` at `t_mid`
  have hq1 : finrank F2 (Kq1.map (rowL (κ := Fin n) m)) = 0 := by
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    rintro _ ⟨C, hC, rfl⟩
    rw [Submodule.mem_bot]; exact hdead C hC
  have hd1 : finrank F2 (Kq.map (rowL (κ := Fin n) m)) + finrank F2 Kmid ≤
      finrank F2 (Kmid.map (rowL (κ := Fin n) m)) + finrank F2 Kq :=
    (image_drop (rowL (κ := Fin n) m) h1).1
  have hd2 : finrank F2 (Kmid.map (rowL (κ := Fin n) m)) + finrank F2 Kq1 ≤
      finrank F2 (Kq1.map (rowL (κ := Fin n) m)) + finrank F2 Kmid :=
    (image_drop (rowL (κ := Fin n) m) h2).1
  rw [hq1] at hd2
  set W1 : Submodule F2 (Matrix (Fin n) (Fin n) F2) := Kmid ⊓ rowAnn (F2 ∙ m) with hW1def
  have hu1 : finrank F2 (Kmid.map (rowL (κ := Fin n) m)) + finrank F2 W1 = finrank F2 Kmid := by
    have := finrank_map_add_inf_ker (rowL (κ := Fin n) m) Kmid
    rw [← rowAnn_span_eq] at this
    exact this
  have hW1W0 : W1 ≤ W0 := inf_le_inf_right _ h1
  have hn2 : (q + 1) * n = q * n + n := by ring
  have hdimK : finrank F2 Kq = finrank F2 Kmid + (n - 1 - r) := by omega
  have hdimK1 : finrank F2 Kmid = finrank F2 Kq1 + (r + 1) := by omega
  -- `1 ≤ u_mid ≤ r + 1`
  set umid := finrank F2 (Kmid.map (rowL (κ := Fin n) m)) with humid
  have humid1 : 1 ≤ umid := by omega
  have humid2 : umid ≤ r + 1 := by omega
  -- step 3: column weights in `W1`
  have hcolW1 : ∀ ν : Fin n → F2, ν ≠ 0 →
      n ≤ finrank F2 (W1.map (colL (ι := Fin n) ν)) + q + r + 1 + r := by
    intro ν hν
    have : finrank F2 (W0.map (colL (ι := Fin n) ν)) + finrank F2 W1 ≤
        finrank F2 (W1.map (colL (ι := Fin n) ν)) + finrank F2 W0 :=
      (image_drop (colL (ι := Fin n) ν) hW1W0).1
    have := hcolW0 ν hν
    have : finrank F2 W1 ≤ finrank F2 W0 := Submodule.finrank_mono hW1W0
    omega
  -- step 4: the move `P(⟨m⟩, 0)` at `t_mid`
  have hmalive : ∃ C ∈ Kmid, m ᵥ* C ≠ 0 := exists_of_map_ne_bot humid1
  have hvalid : validP Kmid (F2 ∙ m) ⊥ := validP_row fun x hx hx0 => by
    rw [eq_of_mem_span_singleton hx hx0]; exact hmalive
  have hsound := sound_move n hvalid
  rw [dest_bot_right, ← hW1def, hspan, finrank_bot] at hsound
  -- step 5: `k0` further gates
  set k0 := min (n - umid) (n - q - 2 * r - 2) with hk0
  have hk0W1 : k0 ≤ finrank F2 W1 := by
    have : n - umid ≤ finrank F2 W1 := by
      have e1 : (q + 2) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have e2 : (q + 1) * n + n = (q + 2) * n := by ring
      omega
    exact (min_le_left _ _).trans this
  obtain ⟨W', hW', hW'd, hW'L⟩ := iterate_last_gate hn k0 W1 hk0W1
  -- step 6: all columns alive in `W'`
  have hcolW' : colKer W' = ⊥ := by
    rw [eq_bot_iff]
    intro ν hν
    rw [Submodule.mem_bot]
    by_contra hν0
    have h3 : finrank F2 (W1.map (colL (ι := Fin n) ν)) + finrank F2 W' ≤
        finrank F2 (W'.map (colL (ι := Fin n) ν)) + finrank F2 W1 :=
      (image_drop (colL (ι := Fin n) ν) hW').1
    have h4 := hcolW1 ν hν0
    have h5 : finrank F2 (W'.map (colL (ι := Fin n) ν)) = 0 := by
      rw [Submodule.finrank_eq_zero, eq_bot_iff]
      rintro _ ⟨C, hC, rfl⟩
      rw [Submodule.mem_bot]; exact hν C hC
    have : k0 ≤ n - q - 2 * r - 2 := min_le_right _ _
    omega
  have hgam' : gam W' = n := by
    unfold gam; rw [hcolW', finrank_bot, Fintype.card_fin]; rfl
  have hW'big : (n - q - 2) * n < finrank F2 W' := by
    have e1 : (n - q - 2) * n + (q + 2) * n = n * n := by
      rw [← Nat.add_mul, show n - q - 2 + (q + 2) = n by omega]
    have e2 : (q + 1) * n + n = (q + 2) * n := by ring
    have : k0 ≤ n - umid := min_le_left _ _
    omega
  have hW'ne : W' ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW'big; omega
  have hfc := floor_chain_col' hW'ne (k := n - q - 1) (by omega)
    (by rw [hgam']; rw [show n - q - 1 - 1 = n - q - 2 by omega]; exact hW'big)
  have hLW' := hfc.sound n
  rw [hgam'] at hLW'
  -- step 7: contradiction with loadedness at `t_mid`
  have hk0ge : r + 1 ≤ k0 := by
    rw [hk0]; exact le_min (by omega) (by omega)
  have e := arith_B n q (by omega)
  have e2 : n + (n - q - 1) - 1 = 2 * n - q - 2 := by omega
  rw [e2] at hLW'
  have e3 : (q + 1) * n + n = (q + 2) * n := by ring
  have e4 : n ≤ (q + 1) * n := Nat.le_mul_of_pos_left n (by omega)
  omega

/-- Lemma 10.2 (Lemma B), rows and columns. -/
theorem lemmaB (hn : 0 < n) (q r : ℕ) (Kq Kmid Kq1 : Submodule F2 (Matrix (Fin n) (Fin n) F2))
    (h1 : Kmid ≤ Kq) (h2 : Kq1 ≤ Kmid)
    (dq : finrank F2 Kq + (q * n + r) = n * n)
    (dmid : finrank F2 Kmid + ((q + 1) * n - 1) = n * n)
    (dq1 : finrank F2 Kq1 + ((q + 1) * n + r) = n * n)
    (Lq : q * n + r + LK n Kq ≤ 2 * (n * n) + r - 1)
    (Lmid : (q + 1) * n - 1 + LK n Kmid ≤ 2 * (n * n) + r - 1)
    (hcol : ∀ ν : Fin n → F2, ν ≠ 0 → ∃ C ∈ Kq, C *ᵥ ν ≠ 0)
    (hrow : ∀ m : Fin n → F2, m ≠ 0 → ∃ C ∈ Kq, m ᵥ* C ≠ 0)
    (hr1 : 1 ≤ r) (hs0 : q + r + 3 ≤ n) (hc1 : 2 * r + 2 ≤ n) (hc2 : q + 3 * r + 3 ≤ n) :
    (∀ m : Fin n → F2, m ≠ 0 → ∃ C ∈ Kq1, m ᵥ* C ≠ 0) ∧
      (∀ ν : Fin n → F2, ν ≠ 0 → ∃ C ∈ Kq1, C *ᵥ ν ≠ 0) := by
  refine ⟨lemmaB_rows hn q r Kq Kmid Kq1 h1 h2 dq dmid dq1 Lq Lmid hcol hrow hr1 hs0 hc1 hc2, ?_⟩
  have key := lemmaB_rows hn q r (trS Kq) (trS Kmid) (trS Kq1) (trS_mono h1) (trS_mono h2)
    (by rwa [finrank_trS]) (by rwa [finrank_trS]) (by rwa [finrank_trS])
    (by rwa [LK_trS]) (by rwa [LK_trS])
    (fun ν hν => by
      obtain ⟨C, hC, hCν⟩ := hrow ν hν
      exact ⟨Cᵀ, by simpa [mem_trS] using hC, by rwa [mulVec_transpose]⟩)
    (fun m hm => by
      obtain ⟨C, hC, hCm⟩ := hcol m hm
      exact ⟨Cᵀ, by simpa [mem_trS] using hC, by rwa [vecMul_transpose]⟩)
    hr1 hs0 hc1 hc2
  intro ν hν
  obtain ⟨C, hC, hCν⟩ := key ν hν
  exact ⟨Cᵀ, hC, by rwa [mulVec_transpose]⟩

end MMAnd
