import MMAnd.Bil

/-!
# Duality for matrix spaces, `d_M`, and Lemma 5.1 (PROOF.md Sections 0.2, 5)

* `pairB` : the trace pairing as a nondegenerate symmetric bilinear form; `mperp K = K^⊥`.
* `colsIn M` : matrices whose columns lie in `M` (`M ⊗ F_2^c`); `finrank = c · dim M`.
* `rowAnn_eq` : `K[M] = K ∩ (M ⊗ F_2^c)^⊥`.
* `dM K M := dim (K^⊥ ∩ (M ⊗ F_2^c))` and the identity
  `dim K[M] + c · dim M = dim K + d_M` (`finrank_rowAnn_add`).
* `eval_count` : Lemma 5.1, `v (c - b) ≤ d_M`.
-/

namespace MMAnd

open Module Submodule Matrix

/-! ### Abstract duality for a nondegenerate reflexive form -/

section Abstract

variable {E : Type} [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 E]

lemma orthogonal_sup (B : LinearMap.BilinForm F2 E) (A A' : Submodule F2 E) :
    B.orthogonal (A ⊔ A') = B.orthogonal A ⊓ B.orthogonal A' := by
  ext v
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun a ha => h a (Submodule.mem_sup_left ha), fun a ha => h a (Submodule.mem_sup_right ha)⟩
  · rintro ⟨h1, h2⟩ w hw
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, LinearMap.add_apply, h1 a ha, h2 a' ha', add_zero]

/-- `dim (K ∩ V^⊥) + dim V = dim K + dim (K^⊥ ∩ V)`. -/
lemma finrank_inf_orth_add (B : LinearMap.BilinForm F2 E) (hB : B.Nondegenerate) (hR : B.IsRefl)
    (K V : Submodule F2 E) :
    finrank F2 (K ⊓ B.orthogonal V : Submodule F2 E) + finrank F2 V =
      finrank F2 K + finrank F2 (B.orthogonal K ⊓ V : Submodule F2 E) := by
  have e1 : K ⊓ B.orthogonal V = B.orthogonal (B.orthogonal K ⊔ V) := by
    rw [orthogonal_sup, LinearMap.BilinForm.orthogonal_orthogonal hB hR]
  have h1 := LinearMap.BilinForm.finrank_orthogonal hB (B.orthogonal K ⊔ V)
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB K
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal K) V
  have h4 := Submodule.finrank_le (B.orthogonal K ⊔ V)
  have h5 := Submodule.finrank_le K
  rw [e1]
  omega

end Abstract

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma pair_smul_right (c : F2) (A B : Matrix ι κ F2) : pair A (c • B) = c * pair A B := by
  rw [pair_comm, pair_smul_left, pair_comm]

/-- The trace pairing as a bilinear form. -/
def pairB : LinearMap.BilinForm F2 (Matrix ι κ F2) :=
  LinearMap.mk₂ F2 pair pair_add_left (fun c A B => by rw [pair_smul_left]; rfl)
    pair_add_right (fun c A B => by rw [pair_smul_right]; rfl)

@[simp] lemma pairB_apply (A B : Matrix ι κ F2) : pairB A B = pair A B := rfl

lemma pairB_nondeg : (pairB : LinearMap.BilinForm F2 (Matrix ι κ F2)).Nondegenerate := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · ext i j
    have := hA (Matrix.single i j 1)
    rwa [pairB_apply, pair_single] at this
  · ext i j
    have := hA (Matrix.single i j 1)
    rwa [pairB_apply, pair_comm, pair_single] at this

lemma pairB_refl : (pairB : LinearMap.BilinForm F2 (Matrix ι κ F2)).IsRefl := by
  intro A B h
  rw [pairB_apply, pair_comm]; exact h

/-- `K^⊥` for the trace pairing. -/
abbrev mperp (K : Submodule F2 (Matrix ι κ F2)) : Submodule F2 (Matrix ι κ F2) :=
  pairB.orthogonal K

lemma mem_mperp {K : Submodule F2 (Matrix ι κ F2)} {D : Matrix ι κ F2} :
    D ∈ mperp K ↔ ∀ C ∈ K, pair C D = 0 := Iff.rfl

lemma finrank_mperp (K : Submodule F2 (Matrix ι κ F2)) :
    finrank F2 (mperp K) = Fintype.card ι * Fintype.card κ - finrank F2 K := by
  rw [LinearMap.BilinForm.finrank_orthogonal pairB_nondeg, Module.finrank_matrix,
    Module.finrank_self, mul_one]

/-- Matrices whose columns lie in `M` (the space `M ⊗ F_2^c`). -/
def colsIn (M : Submodule F2 (ι → F2)) : Submodule F2 (Matrix ι κ F2) where
  carrier := {T | ∀ j, (fun i => T i j) ∈ M}
  add_mem' {A B} hA hB j := M.add_mem (hA j) (hB j)
  zero_mem' j := M.zero_mem
  smul_mem' c A hA j := M.smul_mem c (hA j)

lemma mem_colsIn {M : Submodule F2 (ι → F2)} {T : Matrix ι κ F2} :
    T ∈ colsIn M ↔ ∀ j, (fun i => T i j) ∈ M := Iff.rfl

/-- `colsIn M ≃ (κ → M)`. -/
def colsEquiv (M : Submodule F2 (ι → F2)) : (colsIn M : Submodule F2 (Matrix ι κ F2)) ≃ₗ[F2] (κ → M) where
  toFun T j := ⟨fun i => T.1 i j, T.2 j⟩
  invFun v := ⟨Matrix.of fun i j => (v j : ι → F2) i, fun j => (v j).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma finrank_colsIn (M : Submodule F2 (ι → F2)) :
    finrank F2 (colsIn M : Submodule F2 (Matrix ι κ F2)) = Fintype.card κ * finrank F2 M := by
  rw [(colsEquiv M).finrank_eq, Module.finrank_pi_fintype]
  simp

lemma colsIn_mono {M M' : Submodule F2 (ι → F2)} (h : M ≤ M') :
    (colsIn M : Submodule F2 (Matrix ι κ F2)) ≤ colsIn M' := fun _ hT j => h (hT j)

/-- `K[M] = K ∩ (M ⊗ F_2^c)^⊥`: `rowAnn M` is the orthogonal of `colsIn M`. -/
lemma pair_colMat_left (m : ι → F2) (j : κ) (C : Matrix ι κ F2) :
    pair (Matrix.of fun i j' => if j' = j then m i else 0 : Matrix ι κ F2) C = (m ᵥ* C) j := by
  simp only [pair, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, vecMul, dotProduct]

lemma colMat_mem_colsIn {M : Submodule F2 (ι → F2)} {m : ι → F2} (hm : m ∈ M) (j : κ) :
    (Matrix.of fun i j' => if j' = j then m i else 0 : Matrix ι κ F2) ∈ colsIn M := by
  intro j'
  by_cases hj : j' = j
  · subst hj; simpa using hm
  · have : (fun i => (Matrix.of fun i j'' => if j'' = j then m i else 0 : Matrix ι κ F2) i j') =
        0 := by funext i; simp [hj]
    rw [this]; exact M.zero_mem

/-- `K[M] = K ∩ (M ⊗ F_2^c)^⊥`: `rowAnn M` is the orthogonal of `colsIn M`. -/
lemma rowAnn_eq (M : Submodule F2 (ι → F2)) :
    (rowAnn M : Submodule F2 (Matrix ι κ F2)) = mperp (colsIn M) := by
  ext C
  rw [mem_rowAnn, mem_mperp]
  constructor
  · intro h T hT
    unfold pair
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := congrFun (h _ (hT j)) j
    simp only [vecMul, dotProduct, Pi.zero_apply] at this
    exact this
  · intro h m hm
    funext j
    rw [← pair_colMat_left]
    exact h _ (colMat_mem_colsIn hm j)

/-- `d_M = dim (K^⊥ ∩ (M ⊗ F_2^c))`. -/
noncomputable def dM (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2)) : ℕ :=
  finrank F2 (mperp K ⊓ colsIn M : Submodule F2 (Matrix ι κ F2))

/-- `dim K[M] + c · dim M = dim K + d_M` (in the square case: `dim K[M] = n(n - s) - t + d_M`). -/
theorem finrank_rowAnn_add (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2)) :
    finrank F2 (K ⊓ rowAnn M : Submodule F2 (Matrix ι κ F2)) + Fintype.card κ * finrank F2 M =
      finrank F2 K + dM K M := by
  rw [rowAnn_eq, ← finrank_colsIn (κ := κ) M]
  exact finrank_inf_orth_add pairB pairB_nondeg pairB_refl K _

lemma dM_mono (K : Submodule F2 (Matrix ι κ F2)) {M M' : Submodule F2 (ι → F2)} (h : M ≤ M') :
    dM K M ≤ dM K M' :=
  Submodule.finrank_mono (inf_le_inf_left _ (colsIn_mono h))

/-- `d_{M'} ≤ d_M + c (dim M' - dim M)` for `M ≤ M'`. -/
lemma dM_le_add (K : Submodule F2 (Matrix ι κ F2)) {M M' : Submodule F2 (ι → F2)} (h : M ≤ M') :
    dM K M' + Fintype.card κ * finrank F2 M ≤ dM K M + Fintype.card κ * finrank F2 M' := by
  have h1 := finrank_rowAnn_add K M
  have h2 := finrank_rowAnn_add K M'
  have h3 : finrank F2 (K ⊓ rowAnn M' : Submodule F2 (Matrix ι κ F2)) ≤
      finrank F2 (K ⊓ rowAnn M : Submodule F2 (Matrix ι κ F2)) :=
    Submodule.finrank_mono (inf_le_inf_left _ fun C hC m hm => hC m (h hm))
  omega

lemma dM_le_finrank_mperp (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2)) :
    dM K M ≤ finrank F2 (mperp K) := Submodule.finrank_mono inf_le_left

/-! ### Lemma 5.1 (evaluation count) -/

/-- Row evaluation `C ↦ (m ∈ M ↦ mᵀ C)`. -/
def evalL (M : Submodule F2 (ι → F2)) : Matrix ι κ F2 →ₗ[F2] (M →ₗ[F2] (κ → F2)) where
  toFun C :=
    { toFun := fun m => (m : ι → F2) ᵥ* C
      map_add' := fun a b => by simp [Matrix.add_vecMul]
      map_smul' := fun c a => by simp [Matrix.smul_vecMul] }
  map_add' A B := by ext m j; simp [Matrix.vecMul_add]
  map_smul' c A := by ext m j; simp [Matrix.vecMul_smul]

lemma mem_ker_evalL {M : Submodule F2 (ι → F2)} {C : Matrix ι κ F2} :
    C ∈ LinearMap.ker (evalL (κ := κ) M) ↔ C ∈ rowAnn M := by
  rw [LinearMap.mem_ker, mem_rowAnn]
  constructor
  · intro h m hm
    exact LinearMap.congr_fun h ⟨m, hm⟩
  · intro h
    ext ⟨m, hm⟩ j
    exact congrFun (h m hm) j

/-- `C ↦ (m ↦ (ν ↦ mᵀ C ν))`. -/
noncomputable def evalJ (M : Submodule F2 (ι → F2)) (J : Submodule F2 (κ → F2)) :
    Matrix ι κ F2 →ₗ[F2] (M →ₗ[F2] (J →ₗ[F2] F2)) :=
  LinearMap.llcomp F2 M (κ → F2) (J →ₗ[F2] F2)
    (J.subtype.dualMap ∘ₗ (dotB : LinearMap.BilinForm F2 (κ → F2))) ∘ₗ evalL (κ := κ) M

lemma nat_identity (s v c b : ℕ) (hv : v ≤ s) (hb : b ≤ c) :
    (s - v) * (c - b) + s * b + v * (c - b) = c * s := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + v := ⟨s - v, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + b := ⟨c - b, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  ring

/-- Lemma 5.1: with `W = K[M]`, `J` the column kernel of `W` (`b = dim J`),
`Z = {C ∈ K : mᵀ C ν = 0 ∀ m ∈ M, ν ∈ J}` and `M₀ = {m ∈ M : mᵀ Z = 0}` (`v = dim M₀`):
`v (c - b) ≤ d_M`. -/
theorem eval_count (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2)) :
    finrank F2 (M ⊓ rowKer (K ⊓ bilAnn M (colKer (K ⊓ rowAnn M))) : Submodule F2 (ι → F2)) *
      (Fintype.card κ - finrank F2 (colKer (K ⊓ rowAnn M : Submodule F2 (Matrix ι κ F2)))) ≤
      dM K M := by
  set W : Submodule F2 (Matrix ι κ F2) := K ⊓ rowAnn M with hW
  set J := colKer W with hJ
  set Z : Submodule F2 (Matrix ι κ F2) := K ⊓ bilAnn M J with hZ
  set M0 := M ⊓ rowKer Z with hM0
  have hbc : finrank F2 J ≤ Fintype.card κ := finrank_le_card J
  have hvs : finrank F2 M0 ≤ finrank F2 M := Submodule.finrank_mono inf_le_left
  have hZK : Z ≤ K := inf_le_left
  have hWZ : W ≤ Z := by
    intro C hC
    refine ⟨hC.1, fun m hm ν _ => ?_⟩
    rw [dotProduct_mulVec, hC.2 m hm, zero_dotProduct]
  -- (a) the image of `K`
  have hKW : K ⊓ LinearMap.ker (evalL (κ := κ) M) = W := by
    ext C; simp only [Submodule.mem_inf, mem_ker_evalL, hW]
  have ha := finrank_map_add_inf_ker (evalL (κ := κ) M) K
  rw [hKW] at ha
  have hid := finrank_rowAnn_add K M
  rw [← hW] at hid
  -- (b) the image of `Z`
  have hZW : Z ⊓ LinearMap.ker (evalL (κ := κ) M) = W := by
    apply le_antisymm
    · rw [← hKW]; exact inf_le_inf_right _ hZK
    · exact le_inf hWZ (fun C hC => mem_ker_evalL.2 hC.2)
  have hb := finrank_map_add_inf_ker (evalL (κ := κ) M) Z
  rw [hZW] at hb
  -- (c) `dim K - dim Z ≤ s b`
  have hc : finrank F2 K ≤ finrank F2 M * finrank F2 J + finrank F2 Z := by
    let Ψ := evalJ (κ := κ) M J
    have h1 := finrank_map_add_inf_ker (W' := M →ₗ[F2] (J →ₗ[F2] F2)) Ψ K
    have h2 : finrank F2 (K.map Ψ) ≤ finrank F2 M * finrank F2 J := by
      refine (Submodule.finrank_le _).trans (le_of_eq ?_)
      rw [Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_self, mul_one]
    have h3 : K ⊓ LinearMap.ker Ψ ≤ Z := by
      intro C hC
      refine ⟨hC.1, fun m hm ν hν => ?_⟩
      have := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.1 hC.2) ⟨m, hm⟩) ⟨ν, hν⟩
      simpa [Ψ, evalJ, evalL, dotProduct_mulVec] using this
    have := Submodule.finrank_mono h3
    omega
  -- (d) `dim (image of Z) ≤ (s - v)(c - b)`
  obtain ⟨M1, hM1M, hM01, hM01sup⟩ := exists_compl_within (inf_le_left : M0 ≤ M)
  rw [← hM0] at hM01 hM01sup
  have hM1dim : finrank F2 M1 = finrank F2 M - finrank F2 M0 := by
    have := finrank_sup_of_inf_bot hM01
    rw [hM01sup] at this
    omega
  have hd : finrank F2 (Z.map (evalL (κ := κ) M)) ≤
      (finrank F2 M - finrank F2 M0) * (Fintype.card κ - finrank F2 J) := by
    have hZW1 : Z ⊓ LinearMap.ker (evalL (κ := κ) M1) = W := by
      apply le_antisymm
      · intro C hC
        refine ⟨hZK hC.1, ?_⟩
        show ∀ m ∈ M, m ᵥ* C = 0
        intro m hm
        rw [← hM01sup] at hm
        obtain ⟨m0, hm0, m1, hm1, rfl⟩ := Submodule.mem_sup.1 hm
        rw [Matrix.add_vecMul, hm0.2 C hC.1, (mem_ker_evalL.1 hC.2) m1 hm1, add_zero]
      · exact le_inf hWZ (fun C hC => mem_ker_evalL.2 fun m hm => hC.2 m (hM1M hm))
    have hb1 := finrank_map_add_inf_ker (evalL (κ := κ) M1) Z
    rw [hZW1] at hb1
    let P := dotPerp J
    let post : (M1 →ₗ[F2] P) →ₗ[F2] (M1 →ₗ[F2] (κ → F2)) :=
      LinearMap.llcomp F2 M1 P (κ → F2) P.subtype
    have hle : Z.map (evalL (κ := κ) M1) ≤ LinearMap.range post := by
      rintro _ ⟨C, hC, rfl⟩
      have hval : ∀ m : M1, evalL (κ := κ) M1 C m ∈ P := by
        intro ⟨m, hm⟩
        rw [mem_dotPerp]
        intro w hw
        have := hC.2 m (hM1M hm) w hw
        rw [dotProduct_mulVec] at this
        show w ⬝ᵥ ((m : ι → F2) ᵥ* C) = 0
        rw [dotProduct_comm]; exact this
      exact ⟨LinearMap.codRestrict P (evalL (κ := κ) M1 C) hval, by ext; rfl⟩
    have h1 := Submodule.finrank_mono hle
    have h2 := LinearMap.finrank_range_le post
    rw [Module.finrank_linearMap, hM1dim, finrank_dotPerp] at h2
    omega
  have hiden := nat_identity (finrank F2 M) (finrank F2 M0) (Fintype.card κ) (finrank F2 J) hvs hbc
  omega

end MMAnd
