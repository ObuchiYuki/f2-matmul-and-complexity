import MMAnd.Count

/-!
# Theorem 2 (PROOF.md Section 10): `L(MM_n) ≥ 2n² + ⌊n/100⌋ + 1` for every `n ≥ 400`
-/

namespace MMAnd

open Module Submodule Matrix Finset
open scoped Classical

variable {n : ℕ}

/-- A subspace of codimension `< n` has every row functional alive. -/
lemma rows_alive_small (K : Submodule F2 (Matrix (Fin n) (Fin n) F2)) {c : ℕ}
    (hK : finrank F2 K + c = n * n) (hc : c < n) :
    ∀ m : Fin n → F2, m ≠ 0 → ∃ C ∈ K, m ᵥ* C ≠ 0 := by
  intro m hm
  by_contra h
  push Not at h
  have hle : K ≤ ⊤ ⊓ rowAnn (F2 ∙ m) := by
    intro C hC
    refine ⟨trivial, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_vecMul, h C hC, smul_zero]
  have h1 := finrank_rowAnn_add (⊤ : Submodule F2 (Matrix (Fin n) (Fin n) F2)) (F2 ∙ m)
  rw [finrank_span_singleton hm, Fintype.card_fin, finrank_top, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one] at h1
  have h2 := dM_le_finrank_mperp (⊤ : Submodule F2 (Matrix (Fin n) (Fin n) F2)) (F2 ∙ m)
  rw [finrank_mperp, finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    mul_one, Nat.sub_self] at h2
  have h3 := Submodule.finrank_mono hle
  omega

lemma cols_alive_small (K : Submodule F2 (Matrix (Fin n) (Fin n) F2)) {c : ℕ}
    (hK : finrank F2 K + c = n * n) (hc : c < n) :
    ∀ ν : Fin n → F2, ν ≠ 0 → ∃ C ∈ K, C *ᵥ ν ≠ 0 := by
  intro ν hν
  obtain ⟨C, hC, hCν⟩ := rows_alive_small (trS K) (by rwa [finrank_trS]) hc ν hν
  exact ⟨Cᵀ, hC, by rwa [mulVec_transpose]⟩

/-- The density sum at the final time is at most `2^{n + n² + r + n(q₀ + r + 1)}`. -/
theorem sum_bound (q0 r : ℕ) (K : Submodule F2 (Matrix (Fin n) (Fin n) F2))
    (hA : ∀ R : Submodule F2 (Fin n → F2), finrank F2 R + q0 + r + 1 ≤ n → dM K R ≤ r)
    (hs0 : q0 + r + 1 ≤ n) (hq : n ≤ 4 * (q0 + 1)) (hr : 1 ≤ r) :
    ∑ X : Matrix (Fin n) (Fin n) F2, 2 ^ finrank F2 ((mperp K).comap (mulL (κ := Fin n) X)) ≤
      2 ^ (n + (n * n + r + n * (q0 + r + 1))) := by
  set s0 := n - q0 - r - 1 with hs0def
  have hns0 : n * s0 + n * (q0 + r + 1) = n * n := by
    rw [← Nat.mul_add, show s0 + (q0 + r + 1) = n by omega]
  set E0 := n * n + r + n * (q0 + r + 1) with hE0
  -- the per-`X` exponent bound
  have hX : ∀ X : Matrix (Fin n) (Fin n) F2,
      finrank F2 ((mperp K).comap (mulL (κ := Fin n) X)) + n * min (finrank F2 (colSp X)) s0 ≤
        n * n + r := by
    intro X
    have hp := finrank_preimage (κ := Fin n) K X
    rw [Fintype.card_fin] at hp
    by_cases h : finrank F2 (colSp X) ≤ s0
    · rw [min_eq_left h]
      have := hA (colSp X) (by omega)
      omega
    · rw [min_eq_right (by omega)]
      obtain ⟨R0, hR0, hR0d⟩ := exists_le_finrank_eq (colSp X) (k := s0) (by omega)
      have h1 := dM_le_add K hR0
      rw [Fintype.card_fin, hR0d] at h1
      have h2 := hA R0 (by omega)
      omega
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun X : Matrix (Fin n) (Fin n) F2 =>
    s0 ≤ finrank F2 (colSp X))]
  -- large rank
  have hbig : ∑ X ∈ univ.filter (fun X : Matrix (Fin n) (Fin n) F2 => s0 ≤ finrank F2 (colSp X)),
      2 ^ finrank F2 ((mperp K).comap (mulL (κ := Fin n) X)) ≤ 2 ^ E0 := by
    calc _ ≤ ∑ X ∈ univ.filter (fun X : Matrix (Fin n) (Fin n) F2 => s0 ≤ finrank F2 (colSp X)),
          2 ^ (r + n * (q0 + r + 1)) := by
          refine sum_le_sum fun X hX' => Nat.pow_le_pow_right (by norm_num) ?_
          have := hX X
          rw [min_eq_right (mem_filter.1 hX').2] at this
          omega
      _ ≤ ∑ _X : Matrix (Fin n) (Fin n) F2, 2 ^ (r + n * (q0 + r + 1)) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = 2 ^ E0 := by
          have hcm : Fintype.card (Matrix (Fin n) (Fin n) F2) = 2 ^ (n * n) := by
            rw [show Fintype.card (Matrix (Fin n) (Fin n) F2) = Fintype.card (Fin n → Fin n → F2)
              from rfl, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
          rw [sum_const, card_univ, hcm, smul_eq_mul, ← pow_add, hE0]
          ring_nf
  -- small rank, fiberwise
  have hsmall : ∑ X ∈ univ.filter (fun X : Matrix (Fin n) (Fin n) F2 => ¬ s0 ≤ finrank F2 (colSp X)),
      2 ^ finrank F2 ((mperp K).comap (mulL (κ := Fin n) X)) ≤ s0 * 2 ^ E0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun X => finrank F2 (colSp X)) (t := range s0)
      (fun X hX' => by simpa using (mem_filter.1 hX').2)]
    calc _ ≤ ∑ s ∈ range s0, 2 ^ E0 := by
          refine sum_le_sum fun s hs => ?_
          have hs' : s < s0 := mem_range.1 hs
          calc _ ≤ ∑ X ∈ univ.filter (fun X : Matrix (Fin n) (Fin n) F2 => finrank F2 (colSp X) = s),
                2 ^ (n * n + r - n * s) := by
                refine (sum_le_sum fun X hX' => Nat.pow_le_pow_right (by norm_num) ?_).trans
                  (sum_le_sum_of_subset ?_)
                · have hXs := (mem_filter.1 hX').2
                  have := hX X
                  rw [hXs, min_eq_left hs'.le] at this
                  omega
                · intro X hX'
                  simp only [mem_filter, mem_univ, true_and] at hX' ⊢
                  exact hX'.2
            _ = (univ.filter (fun X : Matrix (Fin n) (Fin n) F2 =>
                  finrank F2 (colSp X) = s)).card * 2 ^ (n * n + r - n * s) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ 2 ^ n * (2 ^ (n * s) * 2 ^ (s * (n - s))) * 2 ^ (n * n + r - n * s) :=
                Nat.mul_le_mul_right _ (card_rank_le s)
            _ = 2 ^ (n + s * (n - s) + (n * n + r)) := by
                rw [← pow_add, ← pow_add, ← pow_add]
                congr 1
                have : n * s ≤ n * n + r := by
                  have := Nat.mul_le_mul_left n (show s ≤ n by omega); omega
                omega
            _ ≤ 2 ^ E0 := by
                refine Nat.pow_le_pow_right (by norm_num) ?_
                have h4 : 4 * (s * (n - s)) ≤ n * n := by
                  obtain ⟨e, he⟩ : ∃ e, n = s + e := ⟨n - s, by omega⟩
                  rw [he, Nat.add_sub_cancel_left]
                  nlinarith [sq_nonneg ((s : ℤ) - e)]
                have h5 : n * n ≤ 4 * (n * (q0 + 1)) := by
                  have := Nat.mul_le_mul_left n hq; nlinarith
                have h6 : n ≤ n * r := Nat.le_mul_of_pos_right n hr
                rw [hE0]
                nlinarith
      _ = s0 * 2 ^ E0 := by rw [sum_const, card_range, smul_eq_mul]
  calc _ ≤ 2 ^ E0 + s0 * 2 ^ E0 := Nat.add_le_add hbig hsmall
    _ = (s0 + 1) * 2 ^ E0 := by ring
    _ ≤ 2 ^ n * 2 ^ E0 := by
        refine Nat.mul_le_mul_right _ ?_
        have := Nat.lt_two_pow_self (n := n)
        omega
    _ = 2 ^ (n + E0) := (pow_add 2 n E0).symm

lemma two_pow_le_three_pow (k : ℕ) : 2 ^ (19 * k) ≤ 3 ^ (12 * k) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) k

lemma final_arith (q r l : ℕ) (hn : 400 ≤ n) (hq : 4 * q ≤ n) (hr : 100 * r ≤ n + 100)
    (hr1 : 1 ≤ r) (hl : l + q * n + 1 = 2 * (n * n)) :
    12 * (2 * l + n + (n * n + r + n * (q + r + 1))) < 19 * l + 12 * (2 * (n * n)) := by
  have h1 : 4 * (q * n) ≤ n * n := by nlinarith
  have h2 : 100 * (r * n) ≤ n * n + 100 * n := by nlinarith
  have h3 : 400 * n ≤ n * n := by nlinarith
  nlinarith

/-- **Theorem 2.** For every integer `n ≥ 400`, `L(MM_n) ≥ 2n² + ⌊n/100⌋ + 1`. -/
theorem theorem2 (n : ℕ) (hn : 400 ≤ n) : 2 * n ^ 2 + n / 100 + 1 ≤ L (MM n) := by
  by_contra hcon
  push Not at hcon
  have hn0 : 0 < n := by omega
  set r := n / 100 + 1 with hrdef
  set q0 := n / 4 with hq0def
  have hLMM : L (MM n) = LK n (⊤ : Submodule F2 (Matrix (Fin n) (Fin n) F2)) := L_MM_eq n
  -- the descending sequence and loadedness
  obtain ⟨Kc, hKc⟩ : ∃ Kc, Kc = chainK (ι := Fin n) (κ := Fin n) n hn0 := ⟨_, rfl⟩
  have hload : ∀ i, i ≤ n * n → finrank F2 (Kc i) + i = n * n ∧
      i + LK n (Kc i) ≤ 2 * (n * n) + r - 1 := by
    intro i hi
    have := chainK_finrank (ι := Fin n) (κ := Fin n) n hn0 i (by simpa using hi)
    simp only [Fintype.card_fin] at this
    rw [← hKc] at this
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    rw [← hLMM] at h2
    have : n ^ 2 = n * n := sq n
    omega
  have hanti : ∀ {i j}, i ≤ j → Kc j ≤ Kc i := fun h => by rw [hKc]; exact chainK_anti n hn0 h
  -- numerical facts
  have hr1 : 1 ≤ r := by omega
  have hq4 : 4 * q0 ≤ n := by omega
  have hq4' : n ≤ 4 * (q0 + 1) := by omega
  have hr100 : 100 * r ≤ n + 100 := by omega
  have hqn : (q0 + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  -- full support at the times `t_q = qn + r`, `q ≤ q0`
  have hfull : ∀ q, q ≤ q0 →
      (∀ m : Fin n → F2, m ≠ 0 → ∃ C ∈ Kc (q * n + r), m ᵥ* C ≠ 0) ∧
      (∀ ν : Fin n → F2, ν ≠ 0 → ∃ C ∈ Kc (q * n + r), C *ᵥ ν ≠ 0) := by
    intro q
    induction q with
    | zero =>
      intro _
      have h0 := (hload r (by nlinarith)).1
      simp only [zero_mul, zero_add]
      exact ⟨rows_alive_small _ h0 (by omega), cols_alive_small _ h0 (by omega)⟩
    | succ q ih =>
      intro hq
      obtain ⟨hrow, hcol⟩ := ih (by omega)
      have hq1n : (q + 1) * n ≤ q0 * n := Nat.mul_le_mul_right n hq
      have hq0n : q0 * n + n ≤ n * n := by nlinarith
      have hqn' : q * n + n = (q + 1) * n := by ring
      have hti : q * n + r ≤ (q + 1) * n - 1 := by omega
      have htm : (q + 1) * n - 1 ≤ (q + 1) * n + r := by omega
      have l1 := hload (q * n + r) (by omega)
      have l2 := hload ((q + 1) * n - 1) (by omega)
      have l3 := hload ((q + 1) * n + r) (by omega)
      exact lemmaB hn0 q r (Kc (q * n + r)) (Kc ((q + 1) * n - 1)) (Kc ((q + 1) * n + r))
        (hanti hti) (hanti htm) l1.1 l2.1 l3.1 l1.2 l2.2 hcol hrow hr1 (by omega) (by omega)
        (by omega)
  -- Lemma A at the final time `T = q0 n + r`
  set T := q0 * n + r with hT
  have hq0n : q0 * n + n ≤ n * n := by nlinarith
  have lT := hload T (by omega)
  obtain ⟨hrowT, hcolT⟩ := hfull q0 le_rfl
  have hchainT := chain_bound_of_load q0 (Kc T)
    (by have := arith_load n q0 (by omega); omega) (by omega)
  have hAT := fun R hR => (lemmaA q0 r (Kc T) lT.1 hchainT hcolT hrowT R hR).1
  -- the agreement bound at time `T`
  have hagree := agree_bound n (Kc T)
  have hsum := sum_bound q0 r (Kc T) hAT (by omega) hq4' hr1
  have hcard : Fintype.card (BIn (Fin n) (Fin n) n) = 2 * (n * n) := by
    simp [Fintype.card_sum, Fintype.card_prod]; ring
  rw [hcard] at hagree
  obtain ⟨l, hl⟩ : ∃ l, l = LK n (Kc T) := ⟨_, rfl⟩
  rw [← hl] at hagree
  have hlT : T + l ≤ 2 * (n * n) + r - 1 := by rw [hl]; exact lT.2
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = 2 * (n * n) - q0 * n - 1 := ⟨_, rfl⟩
  have hll0 : l ≤ l0 := by omega
  have hl0eq : l0 + q0 * n + 1 = 2 * (n * n) := by omega
  -- `3^l 2^{2N} ≤ 4^l 2^{n + E0}`, then pass to `l0`
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = n * n + r + n * (q0 + r + 1) := ⟨_, rfl⟩
  rw [← hE0] at hsum
  have h1 : 3 ^ l * 2 ^ (2 * (n * n)) ≤ 4 ^ l * 2 ^ (n + E0) :=
    hagree.trans (Nat.mul_le_mul_left _ hsum)
  have h2 : 3 ^ l0 * 2 ^ (2 * (n * n)) ≤ 2 ^ (2 * l0 + (n + E0)) := by
    obtain ⟨d, hd⟩ : ∃ d, l0 = l + d := ⟨l0 - l, by omega⟩
    have h3d : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
    calc 3 ^ l0 * 2 ^ (2 * (n * n)) = 3 ^ d * (3 ^ l * 2 ^ (2 * (n * n))) := by rw [hd, pow_add]; ring
      _ ≤ 4 ^ d * (4 ^ l * 2 ^ (n + E0)) := Nat.mul_le_mul h3d h1
      _ = 2 ^ (2 * l0 + (n + E0)) := by
        rw [hd, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        ring_nf
  -- `3^{l0} > 2^{E'}` with `E' = 2 l0 + n + E0 - 2N`
  have harith := final_arith q0 r l0 hn hq4 hr100 hr1 hl0eq
  rw [← hE0] at harith
  obtain ⟨E', hE'⟩ : ∃ E', E' = 2 * l0 + (n + E0) - 2 * (n * n) := ⟨_, rfl⟩
  have hE'eq : E' + 2 * (n * n) = 2 * l0 + (n + E0) := by omega
  have h3 : 2 ^ E' < 3 ^ l0 := by
    have hlt : 2 ^ (12 * E') < 2 ^ (19 * l0) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := two_pow_le_three_pow l0
    have h12 : (2 ^ E') ^ 12 < (3 ^ l0) ^ 12 := by
      rw [← pow_mul, ← pow_mul, mul_comm E', mul_comm l0]; omega
    exact lt_of_pow_lt_pow_left₀ 12 (by positivity) h12
  have h4 : 2 ^ (2 * l0 + (n + E0)) < 3 ^ l0 * 2 ^ (2 * (n * n)) := by
    rw [← hE'eq, pow_add]
    exact Nat.mul_lt_mul_of_pos_right h3 (by positivity)
  omega

end MMAnd
