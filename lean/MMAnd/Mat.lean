import MMAnd.Defs

/-!
# Matrix spaces over F₂: functionals, moves, chains (PROOF.md Sections 0.2, 1, 2)

Pure linear algebra; no circuits. Matrices are `Matrix ι κ F2` (`a × c` with `a = |ι|`,
`c = |κ|`). A row functional `m : ι → F2` acts by `C ↦ m ᵥ* C` (`= mᵀ C`), a column functional
`ν : κ → F2` acts by `C ↦ C *ᵥ ν`.

* `rowAnn M`, `colAnn Q` : matrices killed by all row functionals of `M` / column functionals of `Q`;
  so `K ⊓ rowAnn M` is `K[M]` and `K ⊓ colAnn Q` is `K⟨Q⟩` of PROOF.md.
* `bilAnn M Q` : matrices with `mᵀ C ν = 0` for all `m ∈ M`, `ν ∈ Q`.
* `validP K M Q`, `dest K M Q` : the move `P(M,Q)` (Section 1, Definition (moves)).
* `Reach K K' g` : valid moves `P` and `F` lead from `K` to `K'` dropping (at least) `g`
  directions; `CG K g := ∃ K', Reach K K' g` means `chain(K) ≥ g`.
* `colKer W`, `rowKer W` : dead column / row functionals; `gam W = c - dim colKer W` is `γ(W)`.
* `floor_chain_col` / `floor_chain_row` : Lemma 2.1 in both orientations.
-/

namespace MMAnd

open Module Submodule Matrix

/-! ### Generic linear algebra helpers -/

section Generic

variable {V W' : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [AddCommGroup W'] [Module F2 W'] [FiniteDimensional F2 W']

lemma finrank_map_add_inf_ker (f : V →ₗ[F2] W') (K : Submodule F2 V) :
    finrank F2 (K.map f) + finrank F2 (K ⊓ LinearMap.ker f : Submodule F2 V) = finrank F2 K := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict K)
  rw [LinearMap.range_domRestrict] at h
  have hk : finrank F2 (LinearMap.ker (f.domRestrict K)) =
      finrank F2 (K ⊓ LinearMap.ker f : Submodule F2 V) := by
    rw [LinearMap.ker_domRestrict]
    have hm : (Submodule.comap K.subtype (LinearMap.ker f)).map K.subtype =
        K ⊓ LinearMap.ker f := by
      rw [Submodule.map_comap_subtype]
    rw [← hm, Submodule.finrank_map_subtype_eq]
  omega

lemma finrank_map_le_target (f : V →ₗ[F2] W') (K : Submodule F2 V) :
    finrank F2 (K.map f) ≤ finrank F2 W' := Submodule.finrank_le _

/-- A complement of `D` inside `J`. -/
lemma exists_compl_within {D J : Submodule F2 V} (h : D ≤ J) :
    ∃ J'' : Submodule F2 V, J'' ≤ J ∧ D ⊓ J'' = ⊥ ∧ D ⊔ J'' = J := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl D
  refine ⟨C ⊓ J, inf_le_right, ?_, ?_⟩
  · rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  · rw [← sup_inf_assoc_of_le C h, hC.sup_eq_top, top_inf_eq]

lemma finrank_sup_of_inf_bot {A B : Submodule F2 V} (h : A ⊓ B = ⊥) :
    finrank F2 (A ⊔ B : Submodule F2 V) = finrank F2 A + finrank F2 B := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [h, finrank_bot] at this
  omega

lemma z2_smul_cases (c : F2) (v : V) : c • v = 0 ∨ c • v = v := by
  fin_cases c
  · left; exact zero_smul _ _
  · right; exact one_smul _ _

/-- In `F₂`, every nonzero element of `span {m}` is `m`. -/
lemma eq_of_mem_span_singleton {m x : V} (hx : x ∈ F2 ∙ m) (hx0 : x ≠ 0) : x = m := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rcases z2_smul_cases c m with h | h
  · exact absurd h hx0
  · exact h

lemma finrank_pos_of_ne_bot {K : Submodule F2 V} (h : K ≠ ⊥) : 0 < finrank F2 K :=
  Nat.pos_of_ne_zero (fun h0 => h (Submodule.finrank_eq_zero.1 h0))

lemma exists_le_finrank_eq (K : Submodule F2 V) {k : ℕ} (hk : k ≤ finrank F2 K) :
    ∃ H : Submodule F2 V, H ≤ K ∧ finrank F2 H = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  refine ⟨span F2 (Set.range (K.subtype ∘ f)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  · rw [finrank_span_eq_card (hf.map' K.subtype (Submodule.ker_subtype K)), Fintype.card_fin]

end Generic


/-! ### Dot-product duality on `κ → F2` -/

section Dot

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The dot product as a bilinear form. -/
def dotB : LinearMap.BilinForm F2 (κ → F2) :=
  LinearMap.mk₂ F2 (fun v w => v ⬝ᵥ w) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

@[simp] lemma dotB_apply (v w : κ → F2) : dotB v w = v ⬝ᵥ w := rfl

lemma dotB_nondeg : (dotB : LinearMap.BilinForm F2 (κ → F2)).Nondegenerate := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · funext j
    have := hv (Pi.single j 1)
    simpa [dotProduct_single] using this
  · funext j
    have := hv (Pi.single j 1)
    simpa [single_dotProduct] using this

lemma dotB_refl : (dotB : LinearMap.BilinForm F2 (κ → F2)).IsRefl := by
  intro v w h
  simpa [dotProduct_comm] using h

/-- Vectors orthogonal (for the dot product) to all of `J`. -/
abbrev dotPerp (J : Submodule F2 (κ → F2)) : Submodule F2 (κ → F2) := dotB.orthogonal J

lemma mem_dotPerp {J : Submodule F2 (κ → F2)} {v : κ → F2} :
    v ∈ dotPerp J ↔ ∀ w ∈ J, w ⬝ᵥ v = 0 := Iff.rfl

lemma finrank_dotPerp (J : Submodule F2 (κ → F2)) :
    finrank F2 (dotPerp J) = Fintype.card κ - finrank F2 J := by
  rw [LinearMap.BilinForm.finrank_orthogonal dotB_nondeg, Module.finrank_fintype_fun_eq_card]

lemma dotPerp_dotPerp (J : Submodule F2 (κ → F2)) : dotPerp (dotPerp J) = J :=
  LinearMap.BilinForm.orthogonal_orthogonal dotB_nondeg dotB_refl J

lemma finrank_le_card (J : Submodule F2 (κ → F2)) : finrank F2 J ≤ Fintype.card κ := by
  have := Submodule.finrank_le J
  rwa [Module.finrank_fintype_fun_eq_card] at this

end Dot

/-! ### Matrix spaces, functionals and moves -/

section Moves

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Row action `C ↦ m ᵥ* C` as a linear map. -/
def rowL (m : ι → F2) : Matrix ι κ F2 →ₗ[F2] (κ → F2) where
  toFun C := m ᵥ* C
  map_add' A B := Matrix.vecMul_add A B m
  map_smul' c A := by simp [Matrix.vecMul_smul]

/-- Column action `C ↦ C *ᵥ ν` as a linear map. -/
def colL (ν : κ → F2) : Matrix ι κ F2 →ₗ[F2] (ι → F2) where
  toFun C := C *ᵥ ν
  map_add' A B := Matrix.add_mulVec A B ν
  map_smul' c A := by simp [Matrix.smul_mulVec]

@[simp] lemma rowL_apply (m : ι → F2) (C : Matrix ι κ F2) : rowL (κ := κ) m C = m ᵥ* C := rfl
@[simp] lemma colL_apply (ν : κ → F2) (C : Matrix ι κ F2) : colL (ι := ι) ν C = C *ᵥ ν := rfl

/-- `{C | ∀ m ∈ M, mᵀ C = 0}`. -/
def rowAnn (M : Submodule F2 (ι → F2)) : Submodule F2 (Matrix ι κ F2) where
  carrier := {C | ∀ m ∈ M, m ᵥ* C = 0}
  add_mem' {A B} hA hB m hm := by simp [Matrix.vecMul_add, hA m hm, hB m hm]
  zero_mem' m _ := by simp
  smul_mem' c A hA m hm := by simp [Matrix.vecMul_smul, hA m hm]

/-- `{C | ∀ ν ∈ Q, C ν = 0}`. -/
def colAnn (Q : Submodule F2 (κ → F2)) : Submodule F2 (Matrix ι κ F2) where
  carrier := {C | ∀ ν ∈ Q, C *ᵥ ν = 0}
  add_mem' {A B} hA hB ν hν := by simp [Matrix.add_mulVec, hA ν hν, hB ν hν]
  zero_mem' ν _ := by simp
  smul_mem' c A hA ν hν := by simp [Matrix.smul_mulVec, hA ν hν]

/-- `{C | ∀ m ∈ M, ∀ ν ∈ Q, mᵀ C ν = 0}`. -/
def bilAnn (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2)) :
    Submodule F2 (Matrix ι κ F2) where
  carrier := {C | ∀ m ∈ M, ∀ ν ∈ Q, m ⬝ᵥ (C *ᵥ ν) = 0}
  add_mem' {A B} hA hB m hm ν hν := by
    simp [Matrix.add_mulVec, dotProduct_add, hA m hm ν hν, hB m hm ν hν]
  zero_mem' m _ ν _ := by simp
  smul_mem' c A hA m hm ν hν := by
    simp [Matrix.smul_mulVec, dotProduct_smul, hA m hm ν hν]

lemma mem_rowAnn {M : Submodule F2 (ι → F2)} {C : Matrix ι κ F2} :
    C ∈ rowAnn M ↔ ∀ m ∈ M, m ᵥ* C = 0 := Iff.rfl
lemma mem_colAnn {Q : Submodule F2 (κ → F2)} {C : Matrix ι κ F2} :
    C ∈ colAnn Q ↔ ∀ ν ∈ Q, C *ᵥ ν = 0 := Iff.rfl
lemma mem_bilAnn {M : Submodule F2 (ι → F2)} {Q : Submodule F2 (κ → F2)} {C : Matrix ι κ F2} :
    C ∈ bilAnn M Q ↔ ∀ m ∈ M, ∀ ν ∈ Q, m ⬝ᵥ (C *ᵥ ν) = 0 := Iff.rfl

/-- Dead column functionals of `W`. -/
def colKer (W : Submodule F2 (Matrix ι κ F2)) : Submodule F2 (κ → F2) where
  carrier := {ν | ∀ C ∈ W, C *ᵥ ν = 0}
  add_mem' {a b} ha hb C hC := by simp [Matrix.mulVec_add, ha C hC, hb C hC]
  zero_mem' C _ := by simp
  smul_mem' c a ha C hC := by simp [Matrix.mulVec_smul, ha C hC]

/-- Dead row functionals of `W`. -/
def rowKer (W : Submodule F2 (Matrix ι κ F2)) : Submodule F2 (ι → F2) where
  carrier := {m | ∀ C ∈ W, m ᵥ* C = 0}
  add_mem' {a b} ha hb C hC := by simp [Matrix.add_vecMul, ha C hC, hb C hC]
  zero_mem' C _ := by simp
  smul_mem' c a ha C hC := by simp [Matrix.smul_vecMul, ha C hC]

lemma mem_colKer {W : Submodule F2 (Matrix ι κ F2)} {ν : κ → F2} :
    ν ∈ colKer W ↔ ∀ C ∈ W, C *ᵥ ν = 0 := Iff.rfl
lemma mem_rowKer {W : Submodule F2 (Matrix ι κ F2)} {m : ι → F2} :
    m ∈ rowKer W ↔ ∀ C ∈ W, m ᵥ* C = 0 := Iff.rfl

/-- `γ(W)`: the number of alive column directions. -/
noncomputable def gam (W : Submodule F2 (Matrix ι κ F2)) : ℕ :=
  Fintype.card κ - finrank F2 (colKer W)

/-- `α(W)`: the number of alive row directions. -/
noncomputable def alp (W : Submodule F2 (Matrix ι κ F2)) : ℕ :=
  Fintype.card ι - finrank F2 (rowKer W)

/-- Validity of the move `P(M, Q)` on `K`: every nonzero `m ∈ M` and every nonzero `ν ∈ Q` is
alive in `K⁰ = K ∩ bilAnn M Q`. -/
def validP (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2))
    (Q : Submodule F2 (κ → F2)) : Prop :=
  (∀ m ∈ M, m ≠ 0 → ∃ C ∈ K ⊓ bilAnn M Q, m ᵥ* C ≠ 0) ∧
  (∀ ν ∈ Q, ν ≠ 0 → ∃ C ∈ K ⊓ bilAnn M Q, C *ᵥ ν ≠ 0)

/-- Destination of the move `P(M, Q)`. -/
def dest (K : Submodule F2 (Matrix ι κ F2)) (M : Submodule F2 (ι → F2))
    (Q : Submodule F2 (κ → F2)) : Submodule F2 (Matrix ι κ F2) :=
  K ⊓ rowAnn M ⊓ colAnn Q

/-- `Reach K K' g`: a finite sequence of valid moves `P` and moves `F` (passing to a subspace)
leads from `K` to `K'` and drops at least `g` directions. -/
inductive Reach : Submodule F2 (Matrix ι κ F2) → Submodule F2 (Matrix ι κ F2) → ℕ → Prop
  | sub {K K'} : K' ≤ K → Reach K K' 0
  | move {K} (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2)) :
      validP K M Q → Reach K (dest K M Q) (finrank F2 M + finrank F2 Q)
  | trans {K₁ K₂ K₃ g₁ g₂} : Reach K₁ K₂ g₁ → Reach K₂ K₃ g₂ → Reach K₁ K₃ (g₁ + g₂)
  | weaken {K K' g g'} : Reach K K' g → g' ≤ g → Reach K K' g'

/-- `chain(K) ≥ g`. -/
def CG (K : Submodule F2 (Matrix ι κ F2)) (g : ℕ) : Prop := ∃ K', Reach K K' g

lemma CG.weaken {K : Submodule F2 (Matrix ι κ F2)} {g g' : ℕ} (h : CG K g) (hg : g' ≤ g) :
    CG K g' := let ⟨K', hK⟩ := h; ⟨K', hK.weaken hg⟩

lemma CG.zero (K : Submodule F2 (Matrix ι κ F2)) : CG K 0 := ⟨K, Reach.sub le_rfl⟩

/-- Compose: reach `K₁`, pass to a subspace `W ≤ K₁`, continue from `W`. -/
lemma CG.of_reach {K K₁ W : Submodule F2 (Matrix ι κ F2)} {g₁ g₂ : ℕ} (h₁ : Reach K K₁ g₁)
    (hW : W ≤ K₁) (h₂ : CG W g₂) : CG K (g₁ + g₂) := by
  obtain ⟨K', hK'⟩ := h₂
  refine ⟨K', ?_⟩
  have := (h₁.trans (Reach.sub hW)).trans hK'
  simpa using this

lemma bilAnn_bot_left (Q : Submodule F2 (κ → F2)) :
    (bilAnn ⊥ Q : Submodule F2 (Matrix ι κ F2)) = ⊤ := by
  ext C; simp only [Submodule.mem_top, iff_true]
  intro m hm ν _
  rw [(Submodule.mem_bot F2).1 hm, zero_dotProduct]

lemma bilAnn_bot_right (M : Submodule F2 (ι → F2)) :
    (bilAnn M ⊥ : Submodule F2 (Matrix ι κ F2)) = ⊤ := by
  ext C; simp only [Submodule.mem_top, iff_true]
  intro m _ ν hν
  rw [(Submodule.mem_bot F2).1 hν, mulVec_zero, dotProduct_zero]

/-- A pure column move `P(0, Q)` is valid when every nonzero `ν ∈ Q` is alive in `K`. -/
lemma validP_col {K : Submodule F2 (Matrix ι κ F2)} {Q : Submodule F2 (κ → F2)}
    (h : ∀ ν ∈ Q, ν ≠ 0 → ∃ C ∈ K, C *ᵥ ν ≠ 0) : validP K ⊥ Q := by
  refine ⟨fun m hm hm0 => absurd ((Submodule.mem_bot F2).1 hm) hm0, fun ν hν hν0 => ?_⟩
  obtain ⟨C, hC, hCν⟩ := h ν hν hν0
  refine ⟨C, ⟨hC, ?_⟩, hCν⟩
  rw [bilAnn_bot_left]; trivial

/-- A pure row move `P(M, 0)` is valid when every nonzero `m ∈ M` is alive in `K`. -/
lemma validP_row {K : Submodule F2 (Matrix ι κ F2)} {M : Submodule F2 (ι → F2)}
    (h : ∀ m ∈ M, m ≠ 0 → ∃ C ∈ K, m ᵥ* C ≠ 0) : validP K M ⊥ := by
  refine ⟨fun m hm hm0 => ?_, fun ν hν hν0 => absurd ((Submodule.mem_bot F2).1 hν) hν0⟩
  obtain ⟨C, hC, hCm⟩ := h m hm hm0
  refine ⟨C, ⟨hC, ?_⟩, hCm⟩
  rw [bilAnn_bot_right]; trivial

lemma dest_le (K : Submodule F2 (Matrix ι κ F2)) (M Q) : dest K M Q ≤ K :=
  inf_le_left.trans inf_le_left

end Moves

/-! ### The floor-chain lemma (PROOF.md Lemma 2.1) -/

section FloorChain

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma exists_ne_entry {C : Matrix ι κ F2} (hC : C ≠ 0) : ∃ i j, C i j ≠ 0 := by
  by_contra h
  push Not at h
  exact hC (Matrix.ext fun i j => h i j)

lemma exists_alive_row {W : Submodule F2 (Matrix ι κ F2)} (hW : W ≠ ⊥) :
    ∃ m : ι → F2, ∃ C ∈ W, m ᵥ* C ≠ 0 := by
  obtain ⟨C, hC, hC0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨i, j, hij⟩ := exists_ne_entry hC0
  refine ⟨Pi.single i 1, C, hC, fun h => hij ?_⟩
  have := congrFun h j
  simpa [single_one_vecMul] using this

lemma exists_alive_col {W : Submodule F2 (Matrix ι κ F2)} (hW : W ≠ ⊥) :
    ∃ ν : κ → F2, ∃ C ∈ W, C *ᵥ ν ≠ 0 := by
  obtain ⟨C, hC, hC0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨i, j, hij⟩ := exists_ne_entry hC0
  refine ⟨Pi.single j 1, C, hC, fun h => hij ?_⟩
  have := congrFun h i
  simpa [mulVec_single_one] using this

lemma colKer_antitone {W₁ W₂ : Submodule F2 (Matrix ι κ F2)} (h : W₁ ≤ W₂) :
    colKer W₂ ≤ colKer W₁ := fun _ hν C hC => hν C (h hC)

lemma rowKer_antitone {W₁ W₂ : Submodule F2 (Matrix ι κ F2)} (h : W₁ ≤ W₂) :
    rowKer W₂ ≤ rowKer W₁ := fun _ hm C hC => hm C (h hC)

lemma gam_pos {W : Submodule F2 (Matrix ι κ F2)} (hW : W ≠ ⊥) : 0 < gam W := by
  obtain ⟨ν, C, hC, hCν⟩ := exists_alive_col hW
  have hne : colKer W ≠ ⊤ := by
    intro h
    exact hCν ((h ▸ Submodule.mem_top : ν ∈ colKer W) C hC)
  have := Submodule.finrank_lt hne
  rw [Module.finrank_fintype_fun_eq_card] at this
  unfold gam; omega

lemma gam_le (W : Submodule F2 (Matrix ι κ F2)) : gam W ≤ Fintype.card κ := by
  unfold gam; omega

/-- `mᵀ C` is orthogonal to every dead column of `W`. -/
lemma rowL_map_le_dotPerp (W : Submodule F2 (Matrix ι κ F2)) (m : ι → F2) :
    W.map (rowL m) ≤ dotPerp (colKer W) := by
  rintro _ ⟨C, hC, rfl⟩
  rw [mem_dotPerp]
  intro w hw
  rw [rowL_apply, dotProduct_comm, ← dotProduct_mulVec, hw C hC, dotProduct_zero]

lemma finrank_rowL_map_le_gam (W : Submodule F2 (Matrix ι κ F2)) (m : ι → F2) :
    finrank F2 (W.map (rowL m)) ≤ gam W := by
  have h1 := Submodule.finrank_mono (rowL_map_le_dotPerp W m)
  rw [finrank_dotPerp] at h1
  exact h1

/-- The linear map `C ↦ (ν ∈ J ↦ (mᵀ C) ν)`. -/
noncomputable def psiL (m : ι → F2) (J : Submodule F2 (κ → F2)) :
    Matrix ι κ F2 →ₗ[F2] Module.Dual F2 J :=
  J.subtype.dualMap ∘ₗ (dotB : LinearMap.BilinForm F2 (κ → F2)) ∘ₗ rowL m

lemma mem_ker_psiL {m : ι → F2} {J : Submodule F2 (κ → F2)} {C : Matrix ι κ F2} :
    C ∈ LinearMap.ker (psiL m J) ↔ ∀ ν ∈ J, m ⬝ᵥ (C *ᵥ ν) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h ν hν
    have := LinearMap.congr_fun h ⟨ν, hν⟩
    simpa [psiL, dotProduct_mulVec] using this
  · intro h
    ext ⟨ν, hν⟩
    have := h ν hν
    simpa [psiL, dotProduct_mulVec] using this

lemma finrank_dual_sub (J : Submodule F2 (κ → F2)) :
    finrank F2 (Module.Dual F2 J) = finrank F2 J := Subspace.dual_finrank_eq

theorem floor_chain_col : ∀ (d : ℕ) (W : Submodule F2 (Matrix ι κ F2)), finrank F2 W = d →
    W ≠ ⊥ → ∀ k, 1 ≤ k → (k - 1) * gam W < d → CG W (gam W + k - 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W hd hW k hk hkd
  set γ := gam W with hγdef
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl (colKer W)
  have hJR := Submodule.finrank_add_eq_of_isCompl hR
  rw [Module.finrank_fintype_fun_eq_card] at hJR
  have hRdim : finrank F2 R = γ := by rw [hγdef]; unfold gam; omega
  have hRalive : ∀ ν ∈ R, ν ≠ 0 → ∃ C ∈ W, C *ᵥ ν ≠ 0 := by
    intro ν hν h0
    by_contra hc
    push Not at hc
    have hνJ : ν ∈ colKer W := fun C hC => hc C hC
    have : ν ∈ colKer W ⊓ R := ⟨hνJ, hν⟩
    rw [hR.inf_eq_bot, Submodule.mem_bot] at this
    exact h0 this
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨_, (Reach.move ⊥ R (validP_col hRalive)).weaken ?_⟩
    simp [hRdim]
  have hk2 : 2 ≤ k := by omega
  have hγd : γ < d := by
    have : γ ≤ (k - 1) * γ := Nat.le_mul_of_pos_left γ (by omega)
    omega
  obtain ⟨m, C0, hC0, hm⟩ := exists_alive_row hW
  set W' : Submodule F2 (Matrix ι κ F2) := W ⊓ LinearMap.ker (rowL m) with hW'def
  set u := finrank F2 (W.map (rowL m)) with hudef
  have hu : u + finrank F2 W' = d := by rw [← hd]; exact finrank_map_add_inf_ker _ _
  have hu1 : 1 ≤ u := by
    have hne : W.map (rowL m) ≠ ⊥ := by
      intro h
      have : rowL m C0 ∈ W.map (rowL m) := Submodule.mem_map_of_mem hC0
      rw [h, Submodule.mem_bot] at this
      exact hm this
    exact finrank_pos_of_ne_bot hne
  have huγ : u ≤ γ := finrank_rowL_map_le_gam W m
  have hW'ne : W' ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hu
    omega
  have hW'W : W' ≤ W := inf_le_left
  set J' := R ⊓ colKer W' with hJ'def
  set b := finrank F2 J' with hbdef
  have hJle : colKer W ≤ colKer W' := colKer_antitone hW'W
  have hcolW' : colKer W' = colKer W ⊔ J' := by
    rw [hJ'def, ← sup_inf_assoc_of_le R hJle, hR.sup_eq_top, top_inf_eq]
  have hJJ' : colKer W ⊓ J' = ⊥ := by
    rw [eq_bot_iff, ← hR.inf_eq_bot]
    exact inf_le_inf_left _ inf_le_left
  have hbR : b ≤ γ := by rw [← hRdim]; exact Submodule.finrank_mono inf_le_left
  have hfin : finrank F2 (colKer W') = finrank F2 (colKer W) + b := by
    rw [hcolW', finrank_sup_of_inf_bot hJJ']
  have hgam' : gam W' = γ - b := by
    show Fintype.card κ - finrank F2 (colKer W') = γ - b
    rw [hfin, hγdef]; unfold gam; omega
  have hJ'alive : ∀ ν ∈ J', ν ≠ 0 → ∃ C ∈ W, C *ᵥ ν ≠ 0 :=
    fun ν hν h0 => hRalive ν hν.1 h0
  have hJ'W' : ∀ ν ∈ J', ∀ C ∈ W', C *ᵥ ν = 0 := fun ν hν C hC => hν.2 C hC
  by_cases hub : u ≤ b
  · -- Case `u ≤ b`: play `P(0, J')`, then `F` to `W'`.
    have hmove := Reach.move ⊥ J' (validP_col hJ'alive)
    have hsub : W' ≤ dest W ⊥ J' := by
      intro C hC
      refine ⟨⟨hW'W hC, fun x hx => ?_⟩, fun ν hν => hJ'W' ν hν C hC⟩
      rw [(Submodule.mem_bot F2).1 hx, zero_vecMul]
    have hlt : d - u < d := by omega
    have hrec : (k - 1) * gam W' < d - u := by
      rw [hgam']
      have h1 : (k - 1) * (γ - b) + b ≤ (k - 1) * γ := by
        obtain ⟨g', hg'⟩ : ∃ g', γ = g' + b := ⟨γ - b, by omega⟩
        rw [hg', Nat.add_sub_cancel]
        have : b ≤ (k - 1) * b := Nat.le_mul_of_pos_left b (by omega)
        nlinarith
      omega
    have hIH := ih (d - u) hlt W' (by omega) hW'ne k hk hrec
    have := CG.of_reach hmove hsub hIH
    refine this.weaken ?_
    rw [hgam', finrank_bot]; omega
  · -- Case `u > b`.
    push Not at hub
    set Z : Submodule F2 (Matrix ι κ F2) := W ⊓ LinearMap.ker (psiL m J') with hZdef
    have hZW : Z ≤ W := inf_le_left
    have hZdim : d - b ≤ finrank F2 Z := by
      have h1 : finrank F2 (W.map (psiL m J')) + finrank F2 Z = finrank F2 W :=
        finrank_map_add_inf_ker (psiL m J') W
      have h2 := finrank_map_le_target (psiL m J') W
      rw [finrank_dual_sub] at h2
      omega
    have hW'Z : W' ≤ Z := by
      intro C hC
      refine ⟨hW'W hC, mem_ker_psiL.2 fun ν _ => ?_⟩
      rw [dotProduct_mulVec, show m ᵥ* C = 0 from hC.2, zero_dotProduct]
    have hmZ : ∃ C ∈ Z, m ᵥ* C ≠ 0 := by
      have h1 : finrank F2 (Z.map (rowL m)) + finrank F2 (Z ⊓ LinearMap.ker (rowL m) :
          Submodule F2 _) = finrank F2 Z := finrank_map_add_inf_ker (rowL m) Z
      have h2 : finrank F2 (Z ⊓ LinearMap.ker (rowL m) : Submodule F2 _) ≤ finrank F2 W' :=
        Submodule.finrank_mono (inf_le_inf_right _ hZW)
      have hpos : 0 < finrank F2 (Z.map (rowL m)) := by omega
      obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1
        (fun h => by rw [h, finrank_bot] at hpos; omega : Z.map (rowL m) ≠ ⊥)
      obtain ⟨C, hC, rfl⟩ := hy
      exact ⟨C, hC, hy0⟩
    set D := J' ⊓ colKer Z with hDdef
    obtain ⟨J'', hJ''J', hDJ'', hDJ''sup⟩ := exists_compl_within (inf_le_left : D ≤ J')
    have hDJ''dim : finrank F2 D + finrank F2 J'' = b := by
      rw [hbdef, ← hDJ''sup, finrank_sup_of_inf_bot hDJ'']
    have hm0 : m ≠ 0 := by
      rintro rfl; exact hm (by simp)
    -- move 1: `P(0, D)`
    have hmove1 := Reach.move (K := W) ⊥ D (validP_col fun ν hν h0 => hJ'alive ν hν.1 h0)
    set W1 := dest W ⊥ D with hW1def
    have hZW1 : Z ≤ W1 := by
      intro C hC
      refine ⟨⟨hZW hC, fun x hx => ?_⟩, fun ν hν => hν.2 C hC⟩
      rw [(Submodule.mem_bot F2).1 hx, zero_vecMul]
    have hZbil : Z ≤ bilAnn (F2 ∙ m) J'' := by
      intro C hC x hx ν hν
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [smul_dotProduct, (mem_ker_psiL.1 hC.2) ν (hJ''J' hν), smul_zero]
    -- move 2: `P(⟨m⟩, J'')`
    have hvalid2 : validP W1 (F2 ∙ m) J'' := by
      refine ⟨fun x hx hx0 => ?_, fun ε hε hε0 => ?_⟩
      · rw [eq_of_mem_span_singleton hx hx0]
        obtain ⟨C, hC, hCm⟩ := hmZ
        exact ⟨C, ⟨hZW1 hC, hZbil hC⟩, hCm⟩
      · have hεD : ε ∉ D := by
          intro h
          have : ε ∈ D ⊓ J'' := ⟨h, hε⟩
          rw [hDJ'', Submodule.mem_bot] at this
          exact hε0 this
        have : ε ∉ colKer Z := fun h => hεD ⟨hJ''J' hε, h⟩
        rw [mem_colKer] at this
        push Not at this
        obtain ⟨C, hC, hCε⟩ := this
        exact ⟨C, ⟨hZW1 hC, hZbil hC⟩, hCε⟩
    have hmove2 := Reach.move (F2 ∙ m) J'' hvalid2
    have hsub : W' ≤ dest W1 (F2 ∙ m) J'' := by
      intro C hC
      refine ⟨⟨hZW1 (hW'Z hC), fun x hx => ?_⟩, fun ν hν => hJ'W' ν (hJ''J' hν) C hC⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [smul_vecMul, show m ᵥ* C = 0 from hC.2, smul_zero]
    have hlt : d - u < d := by omega
    have hrec : (k - 1 - 1) * gam W' < d - u := by
      rw [hgam']
      have h1 : (k - 1 - 1) * (γ - b) ≤ (k - 1 - 1) * γ := Nat.mul_le_mul_left _ (by omega)
      have h2 : (k - 1 - 1) * γ + γ = (k - 1) * γ := by
        obtain ⟨k2, hk2'⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
        subst hk2'
        rw [show k2 + 2 - 1 - 1 = k2 by omega, show k2 + 2 - 1 = k2 + 1 by omega]
        ring
      omega
    have hIH := ih (d - u) hlt W' (by omega) hW'ne (k - 1) (by omega) hrec
    have := CG.of_reach (hmove1.trans hmove2) hsub hIH
    refine this.weaken ?_
    rw [hgam', finrank_span_singleton hm0, finrank_bot]
    omega

end FloorChain

/-! ### Transposition -/

section Transpose

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- `Kᵀ = {Cᵀ : C ∈ K}`. -/
def trS (K : Submodule F2 (Matrix ι κ F2)) : Submodule F2 (Matrix κ ι F2) :=
  K.comap (Matrix.transposeLinearEquiv κ ι F2 F2).toLinearMap

lemma mem_trS {K : Submodule F2 (Matrix ι κ F2)} {C : Matrix κ ι F2} : C ∈ trS K ↔ Cᵀ ∈ K :=
  Iff.rfl

lemma trS_trS (K : Submodule F2 (Matrix ι κ F2)) : trS (trS K) = K := by
  ext C; simp [mem_trS]

lemma trS_mono {K K' : Submodule F2 (Matrix ι κ F2)} (h : K ≤ K') : trS K ≤ trS K' :=
  fun _ hC => h hC

lemma trS_bot : trS (⊥ : Submodule F2 (Matrix ι κ F2)) = ⊥ := by
  ext C; simp [mem_trS, Submodule.mem_bot]

lemma trS_top : trS (⊤ : Submodule F2 (Matrix ι κ F2)) = ⊤ := by
  ext C; simp [mem_trS]

lemma trS_inf (K K' : Submodule F2 (Matrix ι κ F2)) : trS (K ⊓ K') = trS K ⊓ trS K' := rfl

lemma finrank_trS (K : Submodule F2 (Matrix ι κ F2)) : finrank F2 (trS K) = finrank F2 K := by
  unfold trS
  rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

lemma trS_ne_bot {K : Submodule F2 (Matrix ι κ F2)} (h : K ≠ ⊥) : trS K ≠ ⊥ := by
  intro h'; apply h; rw [← trS_trS K, h', trS_bot]

lemma trS_rowAnn (M : Submodule F2 (ι → F2)) :
    trS (rowAnn M : Submodule F2 (Matrix ι κ F2)) = colAnn M := by
  ext C; simp [mem_trS, mem_rowAnn, mem_colAnn, vecMul_transpose]

lemma trS_colAnn (Q : Submodule F2 (κ → F2)) :
    trS (colAnn Q : Submodule F2 (Matrix ι κ F2)) = rowAnn Q := by
  ext C; simp [mem_trS, mem_rowAnn, mem_colAnn, mulVec_transpose]

lemma trS_bilAnn (M : Submodule F2 (ι → F2)) (Q : Submodule F2 (κ → F2)) :
    trS (bilAnn M Q : Submodule F2 (Matrix ι κ F2)) = bilAnn Q M := by
  ext C
  simp only [mem_trS, mem_bilAnn, mulVec_transpose]
  constructor
  · intro h ν hν m hm
    rw [dotProduct_mulVec, dotProduct_comm]; exact h m hm ν hν
  · intro h m hm ν hν
    rw [← dotProduct_comm, ← dotProduct_mulVec]; exact h ν hν m hm

lemma colKer_trS (W : Submodule F2 (Matrix ι κ F2)) : colKer (trS W) = rowKer W := by
  ext m
  simp only [mem_colKer, mem_rowKer, mem_trS]
  constructor
  · intro h C hC
    have := h Cᵀ (by simpa using hC)
    rwa [mulVec_transpose] at this
  · intro h C hC
    have := h _ hC
    rwa [vecMul_transpose] at this

lemma rowKer_trS (W : Submodule F2 (Matrix ι κ F2)) : rowKer (trS W) = colKer W := by
  rw [← colKer_trS (trS W), trS_trS]

lemma gam_trS (W : Submodule F2 (Matrix ι κ F2)) : gam (trS W) = alp W := by
  unfold gam alp; rw [colKer_trS]

lemma alp_trS (W : Submodule F2 (Matrix ι κ F2)) : alp (trS W) = gam W := by
  unfold gam alp; rw [rowKer_trS]

lemma validP_trS {K : Submodule F2 (Matrix ι κ F2)} {M Q} (h : validP K M Q) :
    validP (trS K) Q M := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ν hν hν0 => ?_, fun m hm hm0 => ?_⟩
  · obtain ⟨C, ⟨hCK, hCb⟩, hC⟩ := h2 ν hν hν0
    refine ⟨Cᵀ, ⟨by simpa [mem_trS] using hCK, ?_⟩, by rwa [vecMul_transpose]⟩
    rw [← trS_bilAnn]; simpa [mem_trS] using hCb
  · obtain ⟨C, ⟨hCK, hCb⟩, hC⟩ := h1 m hm hm0
    refine ⟨Cᵀ, ⟨by simpa [mem_trS] using hCK, ?_⟩, by rwa [mulVec_transpose]⟩
    rw [← trS_bilAnn]; simpa [mem_trS] using hCb

lemma dest_trS (K : Submodule F2 (Matrix ι κ F2)) (M Q) :
    trS (dest K M Q) = dest (trS K) Q M := by
  unfold dest
  rw [trS_inf, trS_inf, trS_rowAnn, trS_colAnn, inf_assoc, inf_assoc, inf_comm (colAnn M)]

lemma Reach.trS {K K' : Submodule F2 (Matrix ι κ F2)} {g : ℕ} (h : Reach K K' g) :
    Reach (trS K) (trS K') g := by
  induction h with
  | sub h => exact Reach.sub (trS_mono h)
  | move M Q hv =>
    rw [dest_trS, add_comm]
    exact Reach.move Q M (validP_trS hv)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | weaken _ hg ih => exact ih.weaken hg

lemma CG.trS {K : Submodule F2 (Matrix ι κ F2)} {g : ℕ} (h : CG K g) : CG (trS K) g :=
  let ⟨K', hK⟩ := h; ⟨_, hK.trS⟩

lemma CG_trS_iff {K : Submodule F2 (Matrix ι κ F2)} {g : ℕ} : CG (trS K) g ↔ CG K g :=
  ⟨fun h => by simpa [trS_trS] using h.trS, CG.trS⟩

/-- Lemma 2.1, fixed column orientation. For `W ≠ 0` with `d = dim W`, `γ = γ(W)`, and every
`k ≥ 1` with `(k-1)γ < d` (so in particular `k = ⌈d/γ⌉`): `chain(W) ≥ γ - 1 + k`. -/
theorem floor_chain_col' {W : Submodule F2 (Matrix ι κ F2)} (hW : W ≠ ⊥) {k : ℕ} (hk : 1 ≤ k)
    (hkd : (k - 1) * gam W < finrank F2 W) : CG W (gam W + k - 1) :=
  floor_chain_col _ W rfl hW k hk hkd

/-- Lemma 2.1, transposed (row) orientation: `chain(W) ≥ α - 1 + k` for `(k-1)α < d`. -/
theorem floor_chain_row {W : Submodule F2 (Matrix ι κ F2)} (hW : W ≠ ⊥) {k : ℕ} (hk : 1 ≤ k)
    (hkd : (k - 1) * alp W < finrank F2 W) : CG W (alp W + k - 1) := by
  rw [← CG_trS_iff, ← gam_trS]
  exact floor_chain_col' (trS_ne_bot hW) hk (by rwa [gam_trS, finrank_trS])

/-- Lemma 2.1 with the ceiling: `chain(W) ≥ γ - 1 + ⌈d/γ⌉`. -/
theorem floor_chain_col_ceil {W : Submodule F2 (Matrix ι κ F2)} (hW : W ≠ ⊥) :
    CG W (gam W - 1 + (finrank F2 W + gam W - 1) / gam W) := by
  have hγ := gam_pos hW
  have hd := finrank_pos_of_ne_bot hW
  set γ := gam W
  set d := finrank F2 W
  have hk : 1 ≤ (d + γ - 1) / γ := by
    rw [Nat.le_div_iff_mul_le hγ]; omega
  have hkd : ((d + γ - 1) / γ - 1) * γ < d := by
    have h1 := Nat.div_mul_le_self (d + γ - 1) γ
    have h2 : ((d + γ - 1) / γ - 1) * γ = (d + γ - 1) / γ * γ - γ := by
      rw [Nat.sub_mul, one_mul]
    omega
  have := floor_chain_col' hW hk hkd
  exact this.weaken (by omega)

/-- Lemma 2.1 with the ceiling, row orientation: `chain(W) ≥ α - 1 + ⌈d/α⌉`. -/
theorem floor_chain_row_ceil {W : Submodule F2 (Matrix ι κ F2)} (hW : W ≠ ⊥) :
    CG W (alp W - 1 + (finrank F2 W + alp W - 1) / alp W) := by
  have := floor_chain_col_ceil (trS_ne_bot hW)
  rw [gam_trS, finrank_trS, CG_trS_iff] at this
  exact this

end Transpose

end MMAnd
