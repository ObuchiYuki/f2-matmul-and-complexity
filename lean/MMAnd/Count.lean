import MMAnd.LemAB

/-!
# Counting: agreement (Lemma 3.2, counting form), density (Lemma 3.3), rank counts (Lemma 3.4)

* `agree_le_zero` : for any affine assignment `A`, the number of inputs on which all `f_C`
  (`C ∈ K`) agree with `A` is at most the number of zeros of `F_K` (Lemma 3.2, counting form;
  proved by two coset/shift arguments instead of Fourier analysis).
* `zero_count_eq` : the number of zeros of `F_K` is `∑_X 2^{dim of {Y : XY ∈ K^⊥}}` (Lemma 3.3).
* `finrank_preimage` : `dim {Y : XY ∈ K^⊥} = n c - c · dim col(X) + d_{col(X)}`.
* `card_rank_le` : `#{X : rank X = s} ≤ 2^n 2^{ns} 2^{s(n-s)}` (a crude form of Lemma 3.4).
-/

namespace MMAnd

open Module Submodule Matrix Finset
open scoped Classical

/-! ### A shift argument -/

lemma card_filter_le_of_shift {U : Type} [Fintype U] [AddCommGroup U] (P P0 : U → Prop)
    [DecidablePred P] [DecidablePred P0] (h : ∀ y y0, P y → P y0 → P0 (y - y0)) :
    (univ.filter P).card ≤ (univ.filter P0).card := by
  by_cases hex : ∃ y0, P y0
  · obtain ⟨y0, hy0⟩ := hex
    refine Finset.card_le_card_of_injOn (fun y => y - y0) ?_ ?_
    · intro y hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
      exact h y y0 hy hy0
    · intro a _ b _ hab
      simpa using hab
  · push Not at hex
    have : univ.filter P = ∅ := by
      ext y; simp [hex y]
    rw [this, card_empty]
    exact Nat.zero_le _

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Counting inputs by their `X` and `Y` parts. -/
lemma card_filter_inputs {n : ℕ} (R : (BIn ι κ n → F2) → Prop) [DecidablePred R] :
    (univ.filter R).card =
      ∑ X : Matrix ι (Fin n) F2, (univ.filter (fun Y : Matrix (Fin n) κ F2 => R (mkIn X Y))).card := by
  let e : (BIn ι κ n → F2) ≃ Matrix ι (Fin n) F2 × Matrix (Fin n) κ F2 :=
    { toFun := fun z => (Xm z, Ym z)
      invFun := fun p => mkIn p.1 p.2
      left_inv := fun z => mkIn_Xm_Ym z
      right_inv := fun p => rfl }
  simp only [card_filter]
  rw [← Fintype.sum_prod_type', ← e.symm.sum_comp]
  rfl

lemma mkIn_sub {n : ℕ} (X X' : Matrix ι (Fin n) F2) (Y Y' : Matrix (Fin n) κ F2) :
    mkIn X Y - mkIn X' Y' = mkIn (X - X') (Y - Y') := by
  funext a; rcases a with ⟨i, k⟩ | ⟨k, j⟩ <;> rfl

lemma pair_sub_right (A B B' : Matrix ι κ F2) : pair A (B - B') = pair A B - pair A B' := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

/-- Lemma 3.2 (bilinear agreement), counting form: for any assignment `A` of affine functions,
the number of inputs on which `A f = f` for all `f = f_C`, `C ∈ K`, is at most the number of
common zeros of the `f_C`. -/
theorem agree_le_zero (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) (A : Fn (BIn ι κ n) → Fn (BIn ι κ n))
    (hA : ∀ f, A f ∈ affSpan ([] : List (Fn (BIn ι κ n)))) :
    (univ.filter (fun z => ∀ f ∈ (fL (ι := ι) (κ := κ) n) '' (K : Set (Matrix ι κ F2)),
        A f z = f z)).card ≤
      (univ.filter (fun z => ∀ C ∈ K, fC n C z = 0)).card := by
  classical
  -- affine functions: `A f z = A f 0 + φ_f z`
  have hφ : ∀ f, ∃ φ : (BIn ι κ n → F2) →ₗ[F2] F2, ∀ z, A f z = A f 0 + φ z := by
    intro f
    obtain ⟨φ, hφ⟩ := taffine_of_mem ⊤ [] (by simp) (A f) (hA f)
    exact ⟨φ, fun z => by simpa using hφ 0 z trivial⟩
  choose φ hφ using hφ
  have hR : ∀ z, (∀ f ∈ (fL (ι := ι) (κ := κ) n) '' (K : Set (Matrix ι κ F2)), A f z = f z) ↔
      ∀ C ∈ K, A (fC n C) z = fC n C z := by
    intro z
    constructor
    · intro h C hC; exact h _ ⟨C, hC, rfl⟩
    · rintro h _ ⟨C, hC, rfl⟩; exact h C hC
  simp_rw [hR]
  rw [card_filter_inputs, card_filter_inputs]
  -- step 1: shift in `Y`
  have step1 : ∀ X : Matrix ι (Fin n) F2,
      (univ.filter (fun Y : Matrix (Fin n) κ F2 =>
        ∀ C ∈ K, A (fC n C) (mkIn X Y) = fC n C (mkIn X Y))).card ≤
      (univ.filter (fun Y : Matrix (Fin n) κ F2 =>
        ∀ C ∈ K, fC n C (mkIn X Y) = φ (fC n C) (mkIn 0 Y))).card := by
    intro X
    refine card_filter_le_of_shift _ _ fun Y Y0 hY hY0 C hC => ?_
    have h1 := hY C hC
    have h2 := hY0 C hC
    rw [hφ] at h1 h2
    have e1 : φ (fC n C) (mkIn X Y) - φ (fC n C) (mkIn X Y0) = φ (fC n C) (mkIn 0 (Y - Y0)) := by
      rw [← map_sub, mkIn_sub, sub_self]
    have e2 : fC n C (mkIn X (Y - Y0)) = fC n C (mkIn X Y) - fC n C (mkIn X Y0) := by
      simp only [fC_mkIn, Matrix.mul_sub, pair_sub_right]
    rw [e2, ← e1, ← h1, ← h2]
    ring
  -- step 2: shift in `X`
  have step2 : ∀ Y : Matrix (Fin n) κ F2,
      (univ.filter (fun X : Matrix ι (Fin n) F2 =>
        ∀ C ∈ K, fC n C (mkIn X Y) = φ (fC n C) (mkIn 0 Y))).card ≤
      (univ.filter (fun X : Matrix ι (Fin n) F2 => ∀ C ∈ K, fC n C (mkIn X Y) = 0)).card := by
    intro Y
    refine card_filter_le_of_shift _ _ fun X X0 hX hX0 C hC => ?_
    have e2 : fC n C (mkIn (X - X0) Y) = fC n C (mkIn X Y) - fC n C (mkIn X0 Y) := by
      simp only [fC_mkIn, Matrix.sub_mul, pair_sub_right]
    rw [e2, hX C hC, hX0 C hC, sub_self]
  calc ∑ X, (univ.filter (fun Y : Matrix (Fin n) κ F2 =>
          ∀ C ∈ K, A (fC n C) (mkIn X Y) = fC n C (mkIn X Y))).card
      ≤ ∑ X, (univ.filter (fun Y : Matrix (Fin n) κ F2 =>
          ∀ C ∈ K, fC n C (mkIn X Y) = φ (fC n C) (mkIn 0 Y))).card :=
        Finset.sum_le_sum fun X _ => step1 X
    _ = ∑ Y, (univ.filter (fun X : Matrix ι (Fin n) F2 =>
          ∀ C ∈ K, fC n C (mkIn X Y) = φ (fC n C) (mkIn 0 Y))).card := by
        simp only [card_filter]
        rw [Finset.sum_comm]
    _ ≤ ∑ Y, (univ.filter (fun X : Matrix ι (Fin n) F2 =>
          ∀ C ∈ K, fC n C (mkIn X Y) = 0)).card :=
        Finset.sum_le_sum fun Y _ => step2 Y
    _ = ∑ X, (univ.filter (fun Y : Matrix (Fin n) κ F2 =>
          ∀ C ∈ K, fC n C (mkIn X Y) = 0)).card := by
        simp only [card_filter]
        rw [Finset.sum_comm]

/-! ### Lemma 3.3 (density), counting form -/

/-- `Y ↦ X Y`. -/
def mulL {n : ℕ} (X : Matrix ι (Fin n) F2) : Matrix (Fin n) κ F2 →ₗ[F2] Matrix ι κ F2 where
  toFun Y := X * Y
  map_add' := Matrix.mul_add X
  map_smul' c Y := Matrix.mul_smul X c Y

/-- The column space of `X`. -/
def colSp {n : ℕ} (X : Matrix ι (Fin n) F2) : Submodule F2 (ι → F2) := LinearMap.range X.mulVecLin

lemma range_mulL {n : ℕ} (X : Matrix ι (Fin n) F2) :
    LinearMap.range (mulL (κ := κ) X) = colsIn (colSp X) := by
  apply le_antisymm
  · rintro _ ⟨Y, rfl⟩ j
    exact ⟨fun k => Y k j, rfl⟩
  · intro T hT
    choose v hv using fun j => hT j
    refine ⟨Matrix.of fun k j => v j k, ?_⟩
    ext i j
    have := congrFun (hv j) i
    rw [← this]
    rfl

lemma finrank_comap_eq {V W : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W] (f : V →ₗ[F2] W) (P : Submodule F2 W) :
    finrank F2 (P.comap f) = finrank F2 (LinearMap.ker f) + finrank F2 (P ⊓ LinearMap.range f : Submodule F2 W) := by
  have h := finrank_map_add_inf_ker f (P.comap f)
  rw [Submodule.map_comap_eq, inf_comm, inf_eq_right.2 (LinearMap.ker_le_comap f)] at h
  omega

/-- `dim {Y : XY ∈ K^⊥} + c · dim col(X) = n c + d_{col(X)}`. -/
theorem finrank_preimage {n : ℕ} (K : Submodule F2 (Matrix ι κ F2)) (X : Matrix ι (Fin n) F2) :
    finrank F2 ((mperp K).comap (mulL (κ := κ) X)) + Fintype.card κ * finrank F2 (colSp X) =
      n * Fintype.card κ + dM K (colSp X) := by
  have h1 : finrank F2 ((mperp K).comap (mulL (κ := κ) X)) =
      finrank F2 (LinearMap.ker (mulL (κ := κ) X)) +
        finrank F2 (mperp K ⊓ LinearMap.range (mulL (κ := κ) X) : Submodule F2 (Matrix ι κ F2)) :=
    finrank_comap_eq _ _
  have h2 := LinearMap.finrank_range_add_finrank_ker (mulL (κ := κ) X)
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at h2
  rw [range_mulL] at h1 h2
  rw [finrank_colsIn] at h2
  unfold dM
  omega

lemma card_submodule_filter {V : Type} [AddCommGroup V] [Module F2 V] [Fintype V]
    (S : Submodule F2 V) : (univ.filter (fun v : V => v ∈ S)).card = 2 ^ finrank F2 S := by
  rw [← Fintype.card_subtype]
  have := Module.card_eq_pow_finrank (K := F2) (V := S)
  rw [ZMod.card] at this
  convert this

/-- Lemma 3.3, counting form: `#{zeros of F_K} = ∑_X 2^{dim {Y : XY ∈ K^⊥}}`. -/
theorem zero_count_eq (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) :
    (univ.filter (fun z => ∀ C ∈ K, fC n C z = 0)).card =
      ∑ X : Matrix ι (Fin n) F2, 2 ^ finrank F2 ((mperp K).comap (mulL (κ := κ) X)) := by
  rw [card_filter_inputs]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← card_submodule_filter]
  have : (univ.filter (fun Y : Matrix (Fin n) κ F2 => ∀ C ∈ K, fC n C (mkIn X Y) = 0)) =
      univ.filter (fun Y => Y ∈ (mperp K).comap (mulL (κ := κ) X)) :=
    Finset.filter_congr fun Y _ => by simp [mem_mperp, mulL]
  rw [this]

/-- Lemmas 3.1–3.3 combined: `3^{L(K)} 2^{|inputs|} ≤ 4^{L(K)} ∑_X 2^{dim {Y : XY ∈ K^⊥}}`. -/
theorem agree_bound (n : ℕ) (K : Submodule F2 (Matrix ι κ F2)) :
    3 ^ LK n K * 2 ^ Fintype.card (BIn ι κ n) ≤
      4 ^ LK n K * ∑ X : Matrix ι (Fin n) F2, 2 ^ finrank F2 ((mperp K).comap (mulL (κ := κ) X)) := by
  obtain ⟨gs, hlen, hcomp⟩ := LK_spec n K
  obtain ⟨A, hAaff, hagree⟩ := agree_of_computes hcomp
  have hz := agree_le_zero n K A hAaff
  rw [zero_count_eq] at hz
  rw [hlen] at hagree
  refine hagree.trans (Nat.mul_le_mul_left _ (le_trans (Finset.card_le_card ?_) hz))
  intro z hz'
  simp only [mem_filter, mem_univ, true_and] at hz' ⊢
  exact hz'

/-! ### Lemma 3.4 (rank counts), crude form -/

section Rank

variable {n : ℕ}

/-- The columns indexed by `S` span all columns of `X`. -/
def goodCols (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) F2) : Prop :=
  ∀ j, X.col j ∈ span F2 (Set.range fun i : S => X.col i)

lemma card_goodCols (S : Finset (Fin n)) :
    (univ.filter (goodCols S)).card ≤ 2 ^ (n * S.card) * 2 ^ (S.card * (n - S.card)) := by
  have hc : ∀ X : {X // goodCols S X}, ∀ j, ∃ c : S → F2, ∑ i, c i • X.1.col i = X.1.col j :=
    fun X j => (Submodule.mem_span_range_iff_exists_fun F2).1 (X.2 j)
  choose c hc using hc
  let enc : {X // goodCols S X} → (S → (Fin n → F2)) × ({j // j ∉ S} → S → F2) :=
    fun X => (fun i => X.1.col i, fun j => c X j)
  have henc : Function.Injective enc := by
    intro X X' h
    have h1 : ∀ i : S, X.1.col i = X'.1.col i := fun i => congrFun (congrArg Prod.fst h) i
    have h2 : ∀ j : {j // j ∉ S}, c X j = c X' j := fun j => congrFun (congrArg Prod.snd h) j
    have hcol : ∀ j, X.1.col j = X'.1.col j := by
      intro j
      by_cases hj : j ∈ S
      · exact h1 ⟨j, hj⟩
      · have e1 := hc X j
        have e2 := hc X' j
        rw [← e1, ← e2, h2 ⟨j, hj⟩]
        exact Finset.sum_congr rfl fun i _ => by rw [h1 i]
    apply Subtype.ext
    ext i j
    exact congrFun (hcol j) i
  have := Fintype.card_le_of_injective enc henc
  rw [Fintype.card_subtype] at this
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin, ← pow_mul, ← pow_mul]

lemma colSp_eq (X : Matrix (Fin n) (Fin n) F2) : colSp X = span F2 (Set.range X.col) :=
  Matrix.range_mulVecLin X

lemma exists_goodCols (X : Matrix (Fin n) (Fin n) F2) :
    ∃ S : Finset (Fin n), S.card = finrank F2 (colSp X) ∧ goodCols S X := by
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' F2 X.col
  haveI : Finite κ' := Finite.of_injective a ha
  haveI : Fintype κ' := Fintype.ofFinite κ'
  refine ⟨univ.image a, ?_, ?_⟩
  · rw [card_image_of_injective _ ha, colSp_eq, ← hspan, finrank_span_eq_card hli, card_univ]
  · intro j
    have hj : X.col j ∈ span F2 (Set.range (X.col ∘ a)) := by
      rw [hspan]; exact subset_span ⟨j, rfl⟩
    refine span_le.2 ?_ hj
    rintro _ ⟨k, rfl⟩
    exact subset_span ⟨⟨a k, mem_image_of_mem a (mem_univ k)⟩, rfl⟩

/-- `#{X : rank X = s} ≤ 2^n · 2^{ns} · 2^{s(n-s)}`. -/
theorem card_rank_le (s : ℕ) :
    (univ.filter (fun X : Matrix (Fin n) (Fin n) F2 => finrank F2 (colSp X) = s)).card ≤
      2 ^ n * (2 ^ (n * s) * 2 ^ (s * (n - s))) := by
  have hsub : univ.filter (fun X : Matrix (Fin n) (Fin n) F2 => finrank F2 (colSp X) = s) ⊆
      (powersetCard s (univ : Finset (Fin n))).biUnion (fun S => univ.filter (goodCols S)) := by
    intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    obtain ⟨S, hS, hgood⟩ := exists_goodCols X
    rw [mem_biUnion]
    exact ⟨S, mem_powersetCard.2 ⟨subset_univ _, by rw [hS, hX]⟩,
      mem_filter.2 ⟨mem_univ _, hgood⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ S ∈ powersetCard s (univ : Finset (Fin n)), (univ.filter (goodCols S)).card
      ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin n)), 2 ^ (n * s) * 2 ^ (s * (n - s)) := by
        refine sum_le_sum fun S hS => ?_
        have := card_goodCols S
        rwa [(mem_powersetCard.1 hS).2] at this
    _ = (n.choose s) * (2 ^ (n * s) * 2 ^ (s * (n - s))) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ 2 ^ n * (2 ^ (n * s) * 2 ^ (s * (n - s))) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_two_pow n s)

end Rank

end MMAnd
