import MMAnd.Dual

/-!
# Lemma 5.4 (projection lemma) (PROOF.md Section 5)

For any `K ⊆ F_2^{a×c}`, any space `M` of row functionals (`s = dim M`) and any space `J` of
column functionals, with `Z = K ∩ (M ⊗ J)^⊥` (`= K ⊓ bilAnn M J`) and
`J₀ = {ν ∈ J : Z ν = 0}` (`j = dim J₀`):

  `dim (K^⊥ ∩ (F_2^a ⊗ J)) ≥ (a - s) j + dim (K^⊥ ∩ (M ⊗ J))`.

Here `F_2^a ⊗ J = rowsIn J` (matrices whose rows lie in `J`). `M ⊗ J` is read as
`colsIn M ⊓ rowsIn J`; this contains `tensorSpan M J = span {m νᵀ}`, so the statement implies the
one with the span (`projection_lemma_span`). (In fact the two spaces are equal; not needed.)
-/

namespace MMAnd

open Module Submodule Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Matrices whose rows lie in `J` (the space `F_2^a ⊗ J`). -/
def rowsIn (J : Submodule F2 (κ → F2)) : Submodule F2 (Matrix ι κ F2) where
  carrier := {T | ∀ i, T i ∈ J}
  add_mem' {A B} hA hB i := J.add_mem (hA i) (hB i)
  zero_mem' _ := J.zero_mem
  smul_mem' c A hA i := J.smul_mem c (hA i)

/-- `M ⊗ J = span {m νᵀ : m ∈ M, ν ∈ J}`. -/
def tensorSpan (M : Submodule F2 (ι → F2)) (J : Submodule F2 (κ → F2)) :
    Submodule F2 (Matrix ι κ F2) :=
  span F2 {T | ∃ m ∈ M, ∃ ν ∈ J, T = vecMulVec m ν}

lemma tensorSpan_le (M : Submodule F2 (ι → F2)) (J : Submodule F2 (κ → F2)) :
    tensorSpan M J ≤ colsIn M ⊓ rowsIn J := by
  refine span_le.2 ?_
  rintro _ ⟨m, hm, ν, hν, rfl⟩
  refine ⟨fun j => ?_, fun i => ?_⟩
  · have : (fun i => vecMulVec m ν i j) = ν j • m := by
      funext i; simp [vecMulVec_apply, mul_comm]
    rw [this]; exact M.smul_mem _ hm
  · have : vecMulVec m ν i = m i • ν := by
      funext j; simp [vecMulVec_apply]
    rw [this]; exact J.smul_mem _ hν

lemma pair_vecMulVec (C : Matrix ι κ F2) (m : ι → F2) (ν : κ → F2) :
    pair C (vecMulVec m ν) = m ⬝ᵥ (C *ᵥ ν) := by
  simp only [pair, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `bilAnn M J = (M ⊗ J)^⊥`. -/
lemma bilAnn_eq_mperp (M : Submodule F2 (ι → F2)) (J : Submodule F2 (κ → F2)) :
    bilAnn M J = mperp (tensorSpan M J) := by
  ext C
  rw [mem_bilAnn, mem_mperp]
  constructor
  · intro h T hT
    rw [pair_comm]
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨m, hm, ν, hν, rfl⟩ := hT
      rw [pair_vecMulVec]; exact h m hm ν hν
    | zero => simp [pair]
    | add x y _ _ hx hy => rw [pair_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [pair_smul_right, hx, mul_zero]
  · intro h m hm ν hν
    rw [← pair_vecMulVec, pair_comm]
    exact h _ (subset_span ⟨m, hm, ν, hν, rfl⟩)

lemma mperp_mperp (A : Submodule F2 (Matrix ι κ F2)) : mperp (mperp A) = A :=
  LinearMap.BilinForm.orthogonal_orthogonal pairB_nondeg pairB_refl A

lemma mperp_inf (A B : Submodule F2 (Matrix ι κ F2)) : mperp (A ⊓ B) = mperp A ⊔ mperp B := by
  have hA := LinearMap.BilinForm.orthogonal_orthogonal pairB_nondeg pairB_refl A
  have hB := LinearMap.BilinForm.orthogonal_orthogonal pairB_nondeg pairB_refl B
  conv_lhs => rw [← hA, ← hB]
  rw [← orthogonal_sup]
  exact LinearMap.BilinForm.orthogonal_orthogonal pairB_nondeg pairB_refl _

/-- `rowAnn A` (matrices killed by the row functionals of `A`) is `colsIn (A^⊥)`. -/
lemma rowAnn_eq_colsIn (A : Submodule F2 (ι → F2)) :
    (rowAnn A : Submodule F2 (Matrix ι κ F2)) = colsIn (dotPerp A) := by
  ext T
  rw [mem_rowAnn, mem_colsIn]
  constructor
  · intro h j
    rw [mem_dotPerp]
    intro w hw
    have := congrFun (h w hw) j
    simpa [vecMul, dotProduct] using this
  · intro h α hα
    funext j
    have := (mem_dotPerp.1 (h j)) α hα
    simpa [vecMul, dotProduct] using this

lemma vecMul_rows (α : ι → F2) (T : Matrix ι κ F2) : α ᵥ* T = ∑ i, α i • T i := by
  funext j
  simp [vecMul, dotProduct, Finset.sum_apply]

/-- **Lemma 5.4 (projection lemma).** -/
theorem projection_lemma (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2))
    (J : Submodule F2 (κ → F2)) :
    (Fintype.card ι - finrank F2 M) * finrank F2 (J ⊓ colKer (K ⊓ bilAnn M J) : Submodule F2 (κ → F2)) +
        finrank F2 (mperp K ⊓ (colsIn M ⊓ rowsIn J) : Submodule F2 (Matrix ι κ F2)) ≤
      finrank F2 (mperp K ⊓ rowsIn J : Submodule F2 (Matrix ι κ F2)) := by
  set Z : Submodule F2 (Matrix ι κ F2) := K ⊓ bilAnn M J with hZ
  set J0 := J ⊓ colKer Z with hJ0
  set A := dotPerp M with hAdef
  set V : Submodule F2 (Matrix ι κ F2) := mperp K ⊓ rowsIn J with hV
  set Φ := evalL (κ := κ) A
  -- kernel of `Φ` on `V`
  have hker : V ⊓ LinearMap.ker Φ = mperp K ⊓ (colsIn M ⊓ rowsIn J) := by
    have hk : ∀ T, T ∈ LinearMap.ker Φ ↔ T ∈ colsIn M := fun T => by
      rw [mem_ker_evalL, rowAnn_eq_colsIn, hAdef, dotPerp_dotPerp]
    ext T
    simp only [Submodule.mem_inf, hV, hk]
    tauto
  have h1 : finrank F2 (V.map Φ) + finrank F2 (mperp K ⊓ (colsIn M ⊓ rowsIn J) :
      Submodule F2 (Matrix ι κ F2)) = finrank F2 V := by
    rw [← hker]; exact finrank_map_add_inf_ker Φ V
  -- the maps `A → J₀` all occur in `Φ(V)`
  let post : (A →ₗ[F2] J0) →ₗ[F2] (A →ₗ[F2] (κ → F2)) := LinearMap.llcomp F2 A J0 (κ → F2) J0.subtype
  have hpost_inj : Function.Injective post := by
    intro ψ ψ' h
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun h a
  have hrange : LinearMap.range post ≤ V.map Φ := by
    rintro _ ⟨ψ, rfl⟩
    obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend ψ
    let T : Matrix ι κ F2 := Matrix.of fun i => (ψ' (Pi.single i 1) : κ → F2)
    have hT0 : T ∈ rowsIn J0 := fun i => (ψ' (Pi.single i 1)).2
    -- `T ∈ Z^⊥ = K^⊥ + M ⊗ J`
    have hTZ : T ∈ mperp Z := by
      rw [mem_mperp]
      intro C hC
      unfold pair
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun ((hT0 i).2 C hC) i
      simpa [mulVec, dotProduct] using this
    rw [hZ, mperp_inf, bilAnn_eq_mperp, mperp_mperp] at hTZ
    obtain ⟨D, hD, U, hU, hDU⟩ := Submodule.mem_sup.1 hTZ
    have hU' := tensorSpan_le M J hU
    have hDV : D ∈ V := by
      refine ⟨hD, fun i => ?_⟩
      have : D i = T i - U i := by
        have := congrFun hDU i
        rw [← this]
        funext j
        show D i j = (D i j + U i j) - U i j
        abel
      rw [this]
      exact J.sub_mem (hT0 i).1 (hU'.2 i)
    refine ⟨D, hDV, ?_⟩
    have hΦU : Φ U = 0 := by
      rw [← LinearMap.mem_ker, mem_ker_evalL, rowAnn_eq_colsIn, dotPerp_dotPerp]
      exact hU'.1
    have hΦT : Φ T = post ψ := by
      ext ⟨α, hα⟩ j
      show (α ᵥ* T) j = ((ψ ⟨α, hα⟩ : J0) : κ → F2) j
      rw [vecMul_rows]
      have hα' : α = ∑ i, α i • (Pi.single i 1 : ι → F2) := by
        funext i'; simp [Finset.sum_apply, Pi.single_apply]
      have : (ψ ⟨α, hα⟩ : κ → F2) = (ψ' α : κ → F2) := by
        rw [← hψ']; rfl
      rw [this]
      conv_rhs => rw [hα', map_sum]
      simp [T, Finset.sum_apply]
    rw [← hΦT, ← hDU, map_add, hΦU, add_zero]
  have h2 := Submodule.finrank_mono hrange
  have hAd : finrank F2 A = Fintype.card ι - finrank F2 M := finrank_dotPerp M
  rw [LinearMap.finrank_range_of_inj hpost_inj, Module.finrank_linearMap, hAd] at h2
  omega

/-- Lemma 5.4 with `M ⊗ J` read as the span of the rank-one matrices `m νᵀ`. -/
theorem projection_lemma_span (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2))
    (J : Submodule F2 (κ → F2)) :
    (Fintype.card ι - finrank F2 M) * finrank F2 (J ⊓ colKer (K ⊓ bilAnn M J) : Submodule F2 (κ → F2)) +
        finrank F2 (mperp K ⊓ tensorSpan M J : Submodule F2 (Matrix ι κ F2)) ≤
      finrank F2 (mperp K ⊓ rowsIn J : Submodule F2 (Matrix ι κ F2)) :=
  le_trans (Nat.add_le_add_left (Submodule.finrank_mono (inf_le_inf_left _ (tensorSpan_le M J))) _)
    (projection_lemma K M J)

/-- (P★): `(a - s) j ≤ d'_J`. -/
theorem projection_star (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2))
    (J : Submodule F2 (κ → F2)) :
    (Fintype.card ι - finrank F2 M) * finrank F2 (J ⊓ colKer (K ⊓ bilAnn M J) : Submodule F2 (κ → F2)) ≤
      finrank F2 (mperp K ⊓ rowsIn J : Submodule F2 (Matrix ι κ F2)) :=
  le_trans (Nat.le_add_right _ _) (projection_lemma K M J)

end MMAnd
