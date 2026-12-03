import MMAnd.Agree
import MMAnd.Mat

/-!
# The bilinear maps `F_K` and their AND-counts `L(K)` (PROOF.md Sections 0.2 and 1)

* `BIn ι κ n` : inputs `X : ι × n` (`Sum.inl (i,k)`) and `Y : n × κ` (`Sum.inr (k,j)`).
* `fC n C` : the function `f_C(X, Y) = ⟨C, XY⟩ = ∑_{i,j} C_ij (XY)_ij`; linear in `C` (`fL`).
* `LK n K` : `L(K)`, the least number of AND gates of a circuit computing all `f_C`, `C ∈ K`.
  This is `L(F_K)` of PROOF.md (no basis is chosen; XOR is free).
* `LK_mono` (Lemma 1.1), `last_gate` (Lemma 1.2), `sound_move` / `Reach.sound` (Lemma 1.4),
  `LK_trS` (Lemma 1.5), `L_MM_eq` (`L(MM_n) = L(F_2^{n×n})`).
-/

namespace MMAnd

open Module Submodule Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Input index set: `Sum.inl (i,k)` is `X i k`, `Sum.inr (k,j)` is `Y k j`. -/
abbrev BIn (ι κ : Type) (n : ℕ) := (ι × Fin n) ⊕ (Fin n × κ)

/-- The `X` matrix of an input. -/
def Xm {n : ℕ} (z : BIn ι κ n → F2) : Matrix ι (Fin n) F2 := fun i k => z (Sum.inl (i, k))

/-- The `Y` matrix of an input. -/
def Ym {n : ℕ} (z : BIn ι κ n → F2) : Matrix (Fin n) κ F2 := fun k j => z (Sum.inr (k, j))

/-- The input with given `X` and `Y`. -/
def mkIn {n : ℕ} (X : Matrix ι (Fin n) F2) (Y : Matrix (Fin n) κ F2) : BIn ι κ n → F2 :=
  Sum.elim (fun p => X p.1 p.2) (fun p => Y p.1 p.2)

@[simp] lemma Xm_mkIn {n : ℕ} (X : Matrix ι (Fin n) F2) (Y : Matrix (Fin n) κ F2) :
    Xm (mkIn X Y) = X := rfl
@[simp] lemma Ym_mkIn {n : ℕ} (X : Matrix ι (Fin n) F2) (Y : Matrix (Fin n) κ F2) :
    Ym (mkIn X Y) = Y := rfl
@[simp] lemma Xm_add {n : ℕ} (z w : BIn ι κ n → F2) : Xm (z + w) = Xm z + Xm w := rfl
@[simp] lemma Ym_add {n : ℕ} (z w : BIn ι κ n → F2) : Ym (z + w) = Ym z + Ym w := rfl
@[simp] lemma Xm_zero {n : ℕ} : Xm (0 : BIn ι κ n → F2) = 0 := rfl
@[simp] lemma Ym_zero {n : ℕ} : Ym (0 : BIn ι κ n → F2) = 0 := rfl

lemma mkIn_Xm_Ym {n : ℕ} (z : BIn ι κ n → F2) : mkIn (Xm z) (Ym z) = z := by
  funext a; rcases a with ⟨i, k⟩ | ⟨k, j⟩ <;> rfl

/-- The trace pairing `⟨A, B⟩ = ∑_{i,j} A_ij B_ij`. -/
def pair (A B : Matrix ι κ F2) : F2 := ∑ i, ∑ j, A i j * B i j

lemma pair_add_right (A B B' : Matrix ι κ F2) : pair A (B + B') = pair A B + pair A B' := by
  simp [pair, mul_add, Finset.sum_add_distrib]

lemma pair_add_left (A A' B : Matrix ι κ F2) : pair (A + A') B = pair A B + pair A' B := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma pair_smul_left (c : F2) (A B : Matrix ι κ F2) : pair (c • A) B = c * pair A B := by
  simp [pair, Finset.mul_sum, mul_assoc]

lemma pair_comm (A B : Matrix ι κ F2) : pair A B = pair B A := by
  simp [pair, mul_comm]

/-- `⟨C, A B⟩ = ∑_k (column k of A)ᵀ C (row k of B)`. -/
lemma pair_mul {n : ℕ} (C : Matrix ι κ F2) (A : Matrix ι (Fin n) F2) (B : Matrix (Fin n) κ F2) :
    pair C (A * B) = ∑ k : Fin n, ((fun i => A i k : ι → F2) ᵥ* C) ⬝ᵥ (B k : κ → F2) := by
  simp only [pair, Matrix.mul_apply, Finset.mul_sum, vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `f_C(X, Y) = ⟨C, XY⟩`. -/
def fC (n : ℕ) (C : Matrix ι κ F2) : Fn (BIn ι κ n) := fun z => pair C (Xm z * Ym z)

/-- `C ↦ f_C` is linear. -/
def fL (n : ℕ) : Matrix ι κ F2 →ₗ[F2] Fn (BIn ι κ n) where
  toFun := fC n
  map_add' A B := by funext z; simp [fC, pair_add_left]
  map_smul' c A := by funext z; simp [fC, pair_smul_left]

@[simp] lemma fL_apply (n : ℕ) (C : Matrix ι κ F2) : fL (ι := ι) (κ := κ) n C = fC n C := rfl

/-- `L(K)`: the AND-count of `F_K`. -/
noncomputable def LK (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) : ℕ :=
  Lset ((fL (ι := ι) (κ := κ) n) '' (K : Set (Matrix ι κ F2)))

/-! ### A circuit always exists -/

/-- The gate `X i k * Y k j`. -/
def prodGate (n : ℕ) (t : ι × Fin n × κ) : Fn (BIn ι κ n) :=
  coord (Sum.inl (t.1, t.2.1)) * coord (Sum.inr (t.2.1, t.2.2))

lemma validGates_of_coord_products {α : Type} :
    ∀ l : List (Fn α), (∀ g ∈ l, ∃ a b, g = coord a * coord b) → ValidGates l
  | [], _ => trivial
  | g :: l, h => by
    refine ⟨validGates_of_coord_products l (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), ?_⟩
    obtain ⟨a, b, rfl⟩ := h g List.mem_cons_self
    exact ⟨coord a, coord_mem_affSpan _ _, coord b, coord_mem_affSpan _ _, rfl⟩

/-- The naive circuit with all `|ι| n |κ|` products. -/
noncomputable def allGates (n : ℕ) : List (Fn (BIn ι κ n)) :=
  (Finset.univ : Finset (ι × Fin n × κ)).toList.map (prodGate n)

lemma allGates_valid (n : ℕ) : ValidGates (allGates (ι := ι) (κ := κ) n) := by
  refine validGates_of_coord_products _ fun g hg => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hg
  exact ⟨_, _, rfl⟩

lemma fC_eq_sum (n : ℕ) (C : Matrix ι κ F2) :
    fC n C = ∑ t : ι × Fin n × κ, C t.1 t.2.2 • prodGate n t := by
  funext z
  simp only [fC, pair, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    prodGate, Pi.mul_apply, coord, Xm, Ym, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma fC_mem_allGates (n : ℕ) (C : Matrix ι κ F2) : fC n C ∈ affSpan (allGates (ι := ι) (κ := κ) n) := by
  rw [fC_eq_sum]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (gate_mem_affSpan ?_)
  exact List.mem_map.2 ⟨t, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩

lemma exists_computes (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) :
    ∃ gs, ComputesWith ((fL (ι := ι) (κ := κ) n) '' (K : Set (Matrix ι κ F2))) gs :=
  ⟨allGates n, allGates_valid n, by rintro _ ⟨C, _, rfl⟩; exact fC_mem_allGates n C⟩

/-- Lemma 1.1 (restriction to a subspace). -/
lemma LK_mono (n : ℕ) {K K' : Submodule F2 (Matrix ι κ F2)} (h : K' ≤ K) : LK n K' ≤ LK n K :=
  Lset_mono (fun _ ⟨C, hC, hf⟩ => Submodule.subset_span ⟨C, h hC, hf⟩) (exists_computes n K)

lemma LK_spec (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) :
    ∃ gs : List (Fn (BIn ι κ n)), gs.length = LK n K ∧
      ComputesWith ((fL (ι := ι) (κ := κ) n) '' (K : Set (Matrix ι κ F2))) gs :=
  Lset_spec (exists_computes n K)

/-! ### Lemma 1.2 (last gate) -/

lemma pair_single (C : Matrix ι κ F2) (i : ι) (j : κ) : pair C (Matrix.single i j 1) = C i j := by
  simp [pair, Matrix.single_apply, ite_and]

@[simp] lemma fC_mkIn {n : ℕ} (C : Matrix ι κ F2) (X : Matrix ι (Fin n) F2)
    (Y : Matrix (Fin n) κ F2) : fC n C (mkIn X Y) = pair C (X * Y) := rfl

lemma mkIn_add {n : ℕ} (X X' : Matrix ι (Fin n) F2) (Y Y' : Matrix (Fin n) κ F2) :
    mkIn X Y + mkIn X' Y' = mkIn (X + X') (Y + Y') := by
  funext a; rcases a with ⟨i, k⟩ | ⟨k, j⟩ <;> rfl

lemma mkIn_zero {n : ℕ} : mkIn (0 : Matrix ι (Fin n) F2) (0 : Matrix (Fin n) κ F2) = 0 := by
  funext a; rcases a with ⟨i, k⟩ | ⟨k, j⟩ <;> rfl

/-- For `C ≠ 0` (and `n ≥ 1`) the quadratic function `f_C` is not affine. -/
lemma fC_not_affine {n : ℕ} (hn : 0 < n) {C : Matrix ι κ F2} (hC : C ≠ 0) :
    fC n C ∉ affSpan ([] : List (Fn (BIn ι κ n))) := by
  intro h
  obtain ⟨φ, hφ⟩ := taffine_of_mem ⊤ [] (by simp) _ h
  obtain ⟨i, j, hij⟩ := exists_ne_entry hC
  let k : Fin n := ⟨0, hn⟩
  let t : BIn ι κ n → F2 := mkIn (Matrix.single i k 1) 0
  let s : BIn ι κ n → F2 := mkIn 0 (Matrix.single k j 1)
  have h1 := hφ t s trivial
  have h2 := hφ 0 s trivial
  have e1 : t + s = mkIn (Matrix.single i k 1) (Matrix.single k j 1) := by
    simp only [t, s, mkIn_add, add_zero, zero_add]
  have e2 : (0 : BIn ι κ n → F2) + s = mkIn 0 (Matrix.single k j 1) := by simp [s]
  have hp0 : pair C (0 : Matrix ι κ F2) = 0 := by simp [pair]
  have hf0 : fC n C 0 = 0 := by rw [← mkIn_zero, fC_mkIn, Matrix.zero_mul, hp0]
  have hft : fC n C t = 0 := by simp only [t, fC_mkIn, Matrix.mul_zero, hp0]
  rw [e1, fC_mkIn, Matrix.single_mul_single_same, mul_one, pair_single, hft, zero_add] at h1
  rw [e2, fC_mkIn, Matrix.zero_mul, hp0, hf0, zero_add] at h2
  exact hij (h1.trans h2.symm)

/-- Lemma 1.2 (last gate): for `n ≥ 1` and `K ≠ 0` there is a hyperplane `H` of `K` with
`L(K) ≥ 1 + L(H)`. -/
theorem last_gate (n : ℕ) (hn : 0 < n) (K : Submodule F2 (Matrix ι κ F2)) (hK : K ≠ ⊥) :
    ∃ H ≤ K, finrank F2 H + 1 = finrank F2 K ∧ LK n H + 1 ≤ LK n K := by
  obtain ⟨gs, hlen, hv, hc⟩ := LK_spec n K
  have hKpos := finrank_pos_of_ne_bot hK
  cases gs with
  | nil =>
    exfalso
    obtain ⟨C, hCK, hC0⟩ := (Submodule.ne_bot_iff K).1 hK
    exact fC_not_affine hn hC0 (hc ⟨C, hCK, rfl⟩)
  | cons g rest =>
    let q := (affSpan rest).mkQ
    let φ := q ∘ₗ fL (ι := ι) (κ := κ) n
    have hmap : K.map φ ≤ F2 ∙ q g := by
      rintro _ ⟨C, hC, rfl⟩
      obtain ⟨c, r, hr, he⟩ := mem_affSpan_cons (hc ⟨C, hC, rfl⟩)
      refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
      show c • q g = q (fL n C)
      have hq : q r = 0 := (Submodule.Quotient.mk_eq_zero _).2 hr
      rw [he, map_add, hq, add_zero, map_smul]
    have hle1 : finrank F2 (K.map φ) ≤ 1 :=
      (Submodule.finrank_mono hmap).trans ((finrank_span_le_card _).trans (by simp))
    have hsum := finrank_map_add_inf_ker φ K
    obtain ⟨H, hH, hHdim⟩ := exists_le_finrank_eq (K ⊓ LinearMap.ker φ)
      (k := finrank F2 K - 1) (by omega)
    refine ⟨H, hH.trans inf_le_left, by omega, ?_⟩
    have hcomp : ComputesWith ((fL (ι := ι) (κ := κ) n) '' (H : Set (Matrix ι κ F2))) rest := by
      refine ⟨hv.1, ?_⟩
      rintro _ ⟨C, hC, rfl⟩
      have := LinearMap.mem_ker.1 (hH hC).2
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    have := Lset_le hcomp
    unfold LK at hlen ⊢
    simp only [List.length_cons] at hlen
    omega

/-! ### Lemma 1.4 (soundness of the move `P`) -/

/-- `P(A, B) = ⟨C, A B⟩` is additive in both arguments. -/
lemma pmul_add_left {n : ℕ} (C : Matrix ι κ F2) (A A' : Matrix ι (Fin n) F2)
    (B : Matrix (Fin n) κ F2) : pair C ((A + A') * B) = pair C (A * B) + pair C (A' * B) := by
  rw [Matrix.add_mul, pair_add_right]

lemma pmul_add_right {n : ℕ} (C : Matrix ι κ F2) (A : Matrix ι (Fin n) F2)
    (B B' : Matrix (Fin n) κ F2) : pair C (A * (B + B')) = pair C (A * B) + pair C (A * B') := by
  rw [Matrix.mul_add, pair_add_right]

lemma z2_double (x : F2) : x + x = 0 := z2_add_self x

lemma z2_ne_add_self : ∀ x y : F2, y ≠ 0 → x ≠ y + x := by decide

/-- Second differences of `⟨C, XY⟩` in characteristic 2. -/
lemma pmul_second_diff {n : ℕ} (C : Matrix ι κ F2) (X a a' : Matrix ι (Fin n) F2)
    (Y b b' : Matrix (Fin n) κ F2) :
    pair C ((X + a + a') * (Y + b + b')) + pair C ((X + a) * (Y + b)) +
      pair C ((X + a') * (Y + b')) + pair C (X * Y) = pair C (a * b') + pair C (a' * b) := by
  simp only [pmul_add_left, pmul_add_right]
  generalize pair C (X * Y) = p1, pair C (X * b) = p2, pair C (X * b') = p3,
    pair C (a * Y) = p4, pair C (a * b) = p5, pair C (a * b') = p6, pair C (a' * Y) = p7,
    pair C (a' * b) = p8, pair C (a' * b') = p9
  have h : ∀ x : F2, x + x = 0 := z2_double
  linear_combination (h p1) + (h p1) + h p2 + h p3 + h p4 + h p5 + h p7 + h p9

/-- The directions of move `P(M,Q)`: `X`-columns in `M` and `Y`-rows in `Q`. -/
def dirL (n : ℕ) (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2)) :
    ((Fin n → M) × (Fin n → Q)) →ₗ[F2] (BIn ι κ n → F2) where
  toFun p := mkIn (fun i k => (p.1 k : ι → F2) i) (fun k j => (p.2 k : κ → F2) j)
  map_add' a b := by funext x; rcases x with ⟨i, k⟩ | ⟨k, j⟩ <;> rfl
  map_smul' c a := by funext x; rcases x with ⟨i, k⟩ | ⟨k, j⟩ <;> rfl

lemma dirL_injective (n : ℕ) (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2)) :
    Function.Injective (dirL (ι := ι) (κ := κ) n M Q) := by
  intro p p' h
  have hX : ∀ i k, (p.1 k : ι → F2) i = (p'.1 k : ι → F2) i :=
    fun i k => congrFun h (Sum.inl (i, k))
  have hY : ∀ k j, (p.2 k : κ → F2) j = (p'.2 k : κ → F2) j :=
    fun k j => congrFun h (Sum.inr (k, j))
  ext k i
  · exact hX i k
  · exact hY k i

lemma finrank_dirL_range (n : ℕ) (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2)) :
    finrank F2 (LinearMap.range (dirL (ι := ι) (κ := κ) n M Q)) =
      n * (finrank F2 M + finrank F2 Q) := by
  rw [LinearMap.finrank_range_of_inj (dirL_injective n M Q), Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp [mul_add]

/-- The matrix with columns `μ k`. -/
def Xd {n : ℕ} (μ : Fin n → ι → F2) : Matrix ι (Fin n) F2 := Matrix.of fun i k => μ k i
/-- The matrix with rows `ρ k`. -/
def Yd {n : ℕ} (ρ : Fin n → κ → F2) : Matrix (Fin n) κ F2 := Matrix.of fun k j => ρ k j

@[simp] lemma Xm_dirL {n : ℕ} (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2))
    (p : (Fin n → M) × (Fin n → Q)) :
    Xm (dirL (ι := ι) (κ := κ) n M Q p) = Xd (fun k => (p.1 k : ι → F2)) := rfl
@[simp] lemma Ym_dirL {n : ℕ} (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2))
    (p : (Fin n → M) × (Fin n → Q)) :
    Ym (dirL (ι := ι) (κ := κ) n M Q p) = Yd (fun k => (p.2 k : κ → F2)) := rfl

lemma pair_zero (C : Matrix ι κ F2) : pair C 0 = 0 := by simp [pair]

/-- `⟨C, a B⟩ = 0` when every column of `a` is a row functional killing `C`. -/
lemma pair_cols_dead {n : ℕ} (C : Matrix ι κ F2) (μ : Fin n → ι → F2)
    (hμ : ∀ k, μ k ᵥ* C = 0) (B : Matrix (Fin n) κ F2) : pair C (Xd μ * B) = 0 := by
  rw [pair_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show (fun i => Xd μ i k) = μ k from rfl, hμ k, zero_dotProduct]

/-- `⟨C, A b⟩ = 0` when every row of `b` is a column functional killing `C`. -/
lemma pair_rows_dead {n : ℕ} (C : Matrix ι κ F2) (ρ : Fin n → κ → F2)
    (hρ : ∀ k, C *ᵥ ρ k = 0) (A : Matrix ι (Fin n) F2) : pair C (A * Yd ρ) = 0 := by
  rw [pair_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← dotProduct_mulVec, show (Yd ρ k) = ρ k from rfl, hρ k, dotProduct_zero]

lemma pair_mul_single_right {n : ℕ} (C : Matrix ι κ F2) (A : Matrix ι (Fin n) F2) (k : Fin n)
    (j : κ) : pair C (A * Matrix.single k j (1 : F2)) = ((fun i => A i k) ᵥ* C) j := by
  rw [pair_mul, Finset.sum_eq_single k]
  · simp [Matrix.single_apply, dotProduct, Pi.single_apply]
  · intro k' _ hk'
    have : (Matrix.single k j (1 : F2) : Matrix (Fin n) κ F2) k' = 0 := by
      funext j'; simp [Matrix.single_apply, Ne.symm hk']
    rw [this, dotProduct_zero]
  · simp

lemma pair_single_mul_left {n : ℕ} (C : Matrix ι κ F2) (B : Matrix (Fin n) κ F2) (i : ι)
    (k : Fin n) : pair C (Matrix.single i k (1 : F2) * B) = (C *ᵥ B k) i := by
  rw [pair_mul, Finset.sum_eq_single k]
  · have : (fun i' => (Matrix.single i k (1 : F2) : Matrix ι (Fin n) F2) i' k) = Pi.single i 1 := by
      funext i'; simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    rw [this, single_one_vecMul]; rfl
  · intro k' _ hk'
    have : (fun i' => (Matrix.single i k (1 : F2) : Matrix ι (Fin n) F2) i' k') = 0 := by
      funext i'; simp [Matrix.single_apply, Ne.symm hk']
    rw [this, zero_vecMul, zero_dotProduct]
  · simp

/-- Lemma 1.4 (soundness of `P`): if `P(M, Q)` is valid on `K`, then
`L(K) ≥ n (dim M + dim Q) + L(K_{M,Q})`. -/
theorem sound_move (n : ℕ) {K : Submodule F2 (Matrix ι κ F2)} {M : Submodule F2 (ι → F2)}
    {Q : Submodule F2 (κ → F2)} (hv : validP K M Q) :
    LK n (dest K M Q) + n * (finrank F2 M + finrank F2 Q) ≤ LK n K := by
  obtain ⟨gs, hlen, hvg, hc⟩ := LK_spec n K
  rw [← hlen]
  set T := LinearMap.range (dirL (ι := ι) (κ := κ) n M Q)
  refine subst_lower ((fL n) '' (dest K M Q : Set (Matrix ι κ F2))) _ T
    ((fL n) '' ((K ⊓ bilAnn M Q : Submodule F2 _) : Set (Matrix ι κ F2))) gs
    (finrank_dirL_range n M Q) ?_ ?_ ?_ hvg ?_
  · -- functions of the destination do not move along `T`
    rintro _ ⟨C, hC, rfl⟩ z _ ⟨p, rfl⟩
    obtain ⟨⟨_, hCM⟩, hCQ⟩ := hC
    simp only [fL_apply, fC, Xm_add, Ym_add, Xm_dirL, Ym_dirL]
    rw [pmul_add_left, pmul_add_right, pmul_add_right,
      pair_cols_dead C (fun k => (p.1 k : ι → F2)) (fun k => hCM _ (p.1 k).2),
      pair_cols_dead C (fun k => (p.1 k : ι → F2)) (fun k => hCM _ (p.1 k).2),
      pair_rows_dead C (fun k => (p.2 k : κ → F2)) (fun k => hCQ _ (p.2 k).2)]
    simp
  · -- second differences of the `G` functions vanish
    rintro _ ⟨C, hC, rfl⟩ z _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    obtain ⟨_, hCb⟩ := hC
    simp only [fL_apply, fC, Xm_add, Ym_add, Xm_dirL, Ym_dirL]
    rw [pmul_second_diff]
    have e : ∀ (μ : Fin n → M) (ρ : Fin n → Q),
        pair C (Xd (fun k => (μ k : ι → F2)) * Yd (fun k => (ρ k : κ → F2))) = 0 := by
      intro μ ρ
      rw [pair_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← dotProduct_mulVec]
      exact hCb _ (μ k).2 _ (ρ k).2
    rw [e, e, add_zero]
  · -- every nonzero direction moves some `G` function non-affinely
    rintro _ ⟨p, rfl⟩ hp0
    have hp : p ≠ 0 := fun h => hp0 (by rw [h, map_zero])
    set a := Xd (fun k => (p.1 k : ι → F2)) with ha
    set b := Yd (fun k => (p.2 k : κ → F2)) with hb
    by_cases hμ : ∃ k, (p.1 k : ι → F2) ≠ 0
    · obtain ⟨k, hk⟩ := hμ
      obtain ⟨C, hCK, hCm⟩ := hv.1 _ (p.1 k).2 hk
      obtain ⟨j, hj⟩ : ∃ j, ((p.1 k : ι → F2) ᵥ* C) j ≠ 0 := by
        by_contra h; push Not at h; exact hCm (funext h)
      refine ⟨fL n C, ⟨C, hCK, rfl⟩, 0, mkIn 0 (Matrix.single k j 1), ?_⟩
      simp only [fL_apply, fC, zero_add, Xm_add, Ym_add, Xm_dirL, Ym_dirL, Xm_mkIn, Ym_mkIn,
        Xm_zero, Ym_zero, Matrix.zero_mul, pair_zero, add_zero]
      rw [pmul_add_right, pair_mul_single_right]
      exact z2_ne_add_self _ _ hj
    · push Not at hμ
      obtain ⟨k, hk⟩ : ∃ k, (p.2 k : κ → F2) ≠ 0 := by
        by_contra h
        push Not at h
        apply hp
        ext k x
        · simp [hμ k]
        · simp [h k]
      obtain ⟨C, hCK, hCm⟩ := hv.2 _ (p.2 k).2 hk
      obtain ⟨i, hi⟩ : ∃ i, (C *ᵥ (p.2 k : κ → F2)) i ≠ 0 := by
        by_contra h; push Not at h; exact hCm (funext h)
      have hX0 : a = 0 := by
        rw [ha]; ext i' k'; simp [Xd, hμ k']
      refine ⟨fL n C, ⟨C, hCK, rfl⟩, 0, mkIn (Matrix.single i k 1) 0, ?_⟩
      simp only [fL_apply, fC, zero_add, Xm_add, Ym_add, Xm_dirL, Ym_dirL, Xm_mkIn, Ym_mkIn,
        Xm_zero, Ym_zero, Matrix.zero_mul, Matrix.mul_zero, pair_zero, add_zero]
      rw [← ha, hX0, add_zero, Matrix.zero_mul, pair_zero, pair_single_mul_left]
      intro h
      exact hi h.symm
  · rintro _ (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
    · exact hc ⟨C, dest_le K M Q hC, rfl⟩
    · exact hc ⟨C, hC.1, rfl⟩

/-- Soundness of chains: if moves lead from `K` to `K'` dropping `g` directions, then
`L(K) ≥ n g + L(K')`. In particular `L(K) ≥ n · chain(K)`. -/
theorem Reach.sound (n : ℕ) {K K' : Submodule F2 (Matrix ι κ F2)} {g : ℕ} (h : Reach K K' g) :
    LK n K' + n * g ≤ LK n K := by
  induction h with
  | sub h => simpa using LK_mono n h
  | move M Q hv => exact sound_move n hv
  | trans _ _ ih1 ih2 => rw [mul_add]; omega
  | weaken _ hg ih =>
    have := Nat.mul_le_mul_left n hg
    omega

theorem CG.sound (n : ℕ) {K : Submodule F2 (Matrix ι κ F2)} {g : ℕ} (h : CG K g) :
    n * g ≤ LK n K := by
  obtain ⟨K', hK⟩ := h
  have := hK.sound n
  omega

/-! ### Renaming inputs and Lemma 1.5 (transposition) -/

section Rename

variable {α β : Type}

/-- Renaming the inputs along `e : α → β`. -/
def ren (e : α → β) (f : Fn α) : Fn β := fun z => f (z ∘ e)

/-- `ren e` as a linear map. -/
def renL (e : α → β) : Fn α →ₗ[F2] Fn β where
  toFun := ren e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ren_affSpan (e : α → β) (l : List (Fn α)) :
    ∀ f ∈ affSpan l, ren e f ∈ affSpan (l.map (ren e)) := by
  have : affSpan l ≤ (affSpan (l.map (ren e))).comap (renL e) := by
    refine affSpan_le ?_ ?_ ?_
    · exact one_mem_affSpan _
    · intro a; exact coord_mem_affSpan _ (e a)
    · intro g hg; exact gate_mem_affSpan (List.mem_map_of_mem hg)
  exact fun f hf => this hf

lemma ren_valid (e : α → β) : ∀ l : List (Fn α), ValidGates l → ValidGates (l.map (ren e))
  | [], _ => trivial
  | g :: l, ⟨hv, a, ha, b, hb, hg⟩ => by
    refine ⟨ren_valid e l hv, ren e a, ren_affSpan e l a ha, ren e b, ren_affSpan e l b hb, ?_⟩
    rw [hg]; rfl

end Rename

/-- The input renaming used for transposition. -/
def trIn (n : ℕ) : BIn ι κ n → BIn κ ι n
  | Sum.inl (i, k) => Sum.inr (k, i)
  | Sum.inr (k, j) => Sum.inl (j, k)

lemma pair_transpose (C : Matrix ι κ F2) (A : Matrix κ ι F2) : pair Cᵀ A = pair C Aᵀ := by
  simp only [pair, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma fC_transpose (n : ℕ) (C : Matrix ι κ F2) :
    fC n Cᵀ = ren (trIn (ι := ι) (κ := κ) n) (fC n C) := by
  funext z
  simp only [ren, fC]
  rw [pair_transpose, Matrix.transpose_mul]
  rfl

lemma LK_trS_le (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) : LK n (trS K) ≤ LK n K := by
  obtain ⟨gs, hlen, hv, hc⟩ := LK_spec n K
  rw [← hlen, ← List.length_map (f := ren (trIn (ι := ι) (κ := κ) n))]
  refine Lset_le ⟨ren_valid _ gs hv, ?_⟩
  rintro _ ⟨C', hC', rfl⟩
  have h1 : fC n C' = ren (trIn (ι := ι) (κ := κ) n) (fC n C'ᵀ) := by
    rw [← fC_transpose, Matrix.transpose_transpose]
  rw [fL_apply, h1]
  exact ren_affSpan _ gs _ (hc ⟨C'ᵀ, hC', rfl⟩)

/-- Lemma 1.5 (transposition): `L(Kᵀ) = L(K)`. -/
theorem LK_trS (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) : LK n (trS K) = LK n K :=
  le_antisymm (LK_trS_le n K) (by simpa [trS_trS] using LK_trS_le n (trS K))

/-! ### `L(MM_n) = L(F_2^{n×n})` -/

lemma fC_single_eq_MM (n : ℕ) (i j : Fin n) :
    fC n (Matrix.single i j (1 : F2)) = fun z => MM n z (i, j) := by
  funext z
  simp only [fC]
  rw [pair_comm, pair_single]
  simp [MM, Matrix.mul_apply, Xm, Ym]

theorem L_MM_eq (n : ℕ) :
    L (MM n) = LK n (⊤ : Submodule F2 (Matrix (Fin n) (Fin n) F2)) := by
  have hrange : (Set.range fun p : Fin n × Fin n => fun z : MMIn n → F2 => MM n z p) ⊆
      (fL (ι := Fin n) (κ := Fin n) n) '' ((⊤ : Submodule F2 (Matrix (Fin n) (Fin n) F2)) :
        Set (Matrix (Fin n) (Fin n) F2)) := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨Matrix.single i j 1, trivial, fC_single_eq_MM n i j⟩
  have hspan : (fL (ι := Fin n) (κ := Fin n) n) '' ((⊤ : Submodule F2 (Matrix (Fin n) (Fin n) F2)) :
        Set (Matrix (Fin n) (Fin n) F2)) ⊆
      span F2 (Set.range fun p : Fin n × Fin n => fun z : MMIn n → F2 => MM n z p) := by
    rintro _ ⟨C, -, rfl⟩
    rw [Matrix.matrix_eq_sum_single C]
    simp only [map_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [show Matrix.single i j (C i j) = C i j • Matrix.single i j (1 : F2) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), ?_⟩)
    rw [fL_apply, fC_single_eq_MM]
  apply le_antisymm
  · exact Lset_mono (fun f hf => Submodule.subset_span (hrange hf)) (exists_computes n ⊤)
  · refine Lset_mono hspan ⟨allGates n, allGates_valid n, ?_⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨C, _, hC⟩ := hrange ⟨p, rfl⟩
    rw [← hC]
    exact fC_mem_allGates n C

/-! ### Lemma 4.1 (descending sequence; the part `G_t ≥ t` used for Theorem 2) -/

section Chain

variable (n : ℕ) (hn : 0 < n)

/-- One step of the descending sequence: a hyperplane given by `last_gate`. -/
noncomputable def nextK (K : Submodule F2 (Matrix ι κ F2)) : Submodule F2 (Matrix ι κ F2) :=
  if h : K = ⊥ then K else Classical.choose (last_gate n hn K h)

/-- The descending sequence `K_0 = F_2^{ι×κ} ⊃ K_1 ⊃ ⋯` of Lemma 4.1. -/
noncomputable def chainK : ℕ → Submodule F2 (Matrix ι κ F2)
  | 0 => ⊤
  | i + 1 => nextK n hn (chainK i)

lemma nextK_spec (K : Submodule F2 (Matrix ι κ F2)) (hK : K ≠ ⊥) :
    nextK n hn K ≤ K ∧ finrank F2 (nextK n hn K) + 1 = finrank F2 K ∧
      LK n (nextK n hn K) + 1 ≤ LK n K := by
  unfold nextK
  rw [dif_neg hK]
  exact Classical.choose_spec (last_gate n hn K hK)

lemma chainK_succ_le (i : ℕ) : chainK (ι := ι) (κ := κ) n hn (i + 1) ≤ chainK n hn i := by
  show nextK (ι := ι) (κ := κ) n hn _ ≤ _
  by_cases h : chainK (ι := ι) (κ := κ) n hn i = ⊥
  · unfold nextK; rw [dif_pos h]
  · exact (nextK_spec n hn _ h).1

lemma chainK_anti {i j : ℕ} (h : i ≤ j) : chainK (ι := ι) (κ := κ) n hn j ≤ chainK n hn i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (chainK_succ_le n hn _).trans ih

lemma chainK_finrank (i : ℕ) (hi : i ≤ Fintype.card ι * Fintype.card κ) :
    finrank F2 (chainK (ι := ι) (κ := κ) n hn i) + i = Fintype.card ι * Fintype.card κ ∧
      i + LK n (chainK (ι := ι) (κ := κ) n hn i) ≤ LK n (⊤ : Submodule F2 (Matrix ι κ F2)) := by
  induction i with
  | zero =>
    refine ⟨?_, by simp [chainK]⟩
    show finrank F2 (⊤ : Submodule F2 (Matrix ι κ F2)) + 0 = _
    rw [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, add_zero]
  | succ i ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hne : chainK (ι := ι) (κ := κ) n hn i ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at ih1; omega
    obtain ⟨_, h2, h3⟩ := nextK_spec n hn _ hne
    exact ⟨by show finrank F2 (nextK (ι := ι) (κ := κ) n hn _) + (i + 1) = _; omega,
      by show i + 1 + LK n (nextK (ι := ι) (κ := κ) n hn _) ≤ _; omega⟩

end Chain

end MMAnd
