import Mathlib

/-!
# Gaussian binomial bounds (PROOF.md Lemma 3.4, first claim)

`gbinom a b = [a; b]_2 = ∏_{i<b} (2^{a-i} - 1)/(2^{b-i} - 1)`, and for `b ≤ a`:

  `2^{b(a-b)} ≤ [a; b]_2 ≤ 4 · 2^{b(a-b)}`.

The upper bound uses `∏_{j=1}^{b} (1 - 2^{-j}) ≥ 1/4 + 2^{-(b+1)} > 1/4`.
-/

namespace MMAnd

open Finset

/-- The Gaussian binomial coefficient `[a; b]_2`. -/
noncomputable def gbinom (a b : ℕ) : ℚ :=
  ∏ i ∈ range b, ((2 : ℚ) ^ (a - i) - 1) / ((2 : ℚ) ^ (b - i) - 1)

/-- `∏_{j=1}^{b} (1 - 2^{-j}) ≥ 1/4 + 2^{-(b+1)}`. -/
lemma prod_one_sub_half_pow (b : ℕ) :
    1 / 4 + (1 / 2 : ℚ) ^ (b + 1) ≤ ∏ j ∈ range b, (1 - (1 / 2 : ℚ) ^ (j + 1)) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · norm_num
    rw [prod_range_succ]
    have hx : (0 : ℚ) < (1 / 2) ^ (b + 1) := by positivity
    have hx1 : (1 / 2 : ℚ) ^ (b + 1) ≤ 1 / 4 := by
      calc (1 / 2 : ℚ) ^ (b + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hpos : (0 : ℚ) ≤ 1 - (1 / 2) ^ (b + 1) := by linarith
    calc 1 / 4 + (1 / 2 : ℚ) ^ (b + 1 + 1)
        ≤ (1 / 4 + (1 / 2) ^ (b + 1)) * (1 - (1 / 2) ^ (b + 1)) := by
          rw [pow_succ]
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hpos

lemma two_pow_sub_one_pos {k : ℕ} (hk : 0 < k) : (0 : ℚ) < 2 ^ k - 1 := by
  have : (2 : ℚ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- **Lemma 3.4 (Gaussian binomials).** For `b ≤ a`: `2^{b(a-b)} ≤ [a;b]_2 ≤ 4 · 2^{b(a-b)}`. -/
theorem gbinom_bounds {a b : ℕ} (h : b ≤ a) :
    (2 : ℚ) ^ (b * (a - b)) ≤ gbinom a b ∧ gbinom a b ≤ 4 * 2 ^ (b * (a - b)) := by
  have hfac : ∀ i ∈ range b,
      (2 : ℚ) ^ (a - b) ≤ ((2 : ℚ) ^ (a - i) - 1) / ((2 : ℚ) ^ (b - i) - 1) ∧
      ((2 : ℚ) ^ (a - i) - 1) / ((2 : ℚ) ^ (b - i) - 1) ≤
        (2 : ℚ) ^ (a - b) / (1 - (1 / 2 : ℚ) ^ (b - i)) := by
    intro i hi
    have hib : i < b := mem_range.1 hi
    have hden := two_pow_sub_one_pos (show 0 < b - i by omega)
    have hai : (2 : ℚ) ^ (a - i) = 2 ^ (a - b) * 2 ^ (b - i) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (1 : ℚ) ≤ 2 ^ (a - b) := one_le_pow₀ (by norm_num)
    have hhalf : (1 / 2 : ℚ) ^ (b - i) * 2 ^ (b - i) = 1 := by
      rw [← mul_pow]; norm_num
    have hden2 : (0 : ℚ) < 1 - (1 / 2) ^ (b - i) := by
      have : (1 / 2 : ℚ) ^ (b - i) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    constructor
    · rw [le_div_iff₀ hden, hai]
      nlinarith
    · rw [div_le_div_iff₀ hden hden2, hai]
      have : (2 : ℚ) ^ (b - i) * (1 - (1 / 2) ^ (b - i)) = 2 ^ (b - i) - 1 := by
        rw [mul_sub, mul_one, mul_comm, hhalf]
      nlinarith
  have hb : (2 : ℚ) ^ (b * (a - b)) = ∏ _i ∈ range b, (2 : ℚ) ^ (a - b) := by
    rw [prod_const, card_range, ← pow_mul, mul_comm]
  constructor
  · rw [hb]
    exact prod_le_prod₀ (fun i _ => by positivity) fun i hi => (hfac i hi).1
  · calc gbinom a b ≤ ∏ i ∈ range b, (2 : ℚ) ^ (a - b) / (1 - (1 / 2 : ℚ) ^ (b - i)) :=
          prod_le_prod₀ (fun i hi => le_trans (by positivity) (hfac i hi).1) fun i hi => (hfac i hi).2
      _ = 2 ^ (b * (a - b)) / ∏ i ∈ range b, (1 - (1 / 2 : ℚ) ^ (b - i)) := by
          rw [prod_div_distrib, hb]
      _ = 2 ^ (b * (a - b)) / ∏ j ∈ range b, (1 - (1 / 2 : ℚ) ^ (j + 1)) := by
          congr 1
          rw [← prod_range_reflect]
          refine prod_congr rfl fun j hj => ?_
          congr 2
          have := mem_range.1 hj
          omega
      _ ≤ 4 * 2 ^ (b * (a - b)) := by
          have hp := prod_one_sub_half_pow b
          have hq : (0 : ℚ) < (1 / 2) ^ (b + 1) := by positivity
          rw [div_le_iff₀ (by linarith)]
          have h2 : (0 : ℚ) ≤ 2 ^ (b * (a - b)) := by positivity
          nlinarith

end MMAnd
