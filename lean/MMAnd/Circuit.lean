import MMAnd.Defs

/-!
# Generic circuit lemmas

* basic facts on `affSpan`, `ValidGates`, `Lset`;
* composition with a substitution of the inputs (`comp_valid`) and pruning of redundant gates;
* the substitution lemma (PROOF.md Lemma 1.3), in a coordinate-free form: `subst_lower`;
* the agreement lemma (PROOF.md Lemma 3.1), in counting form: `agree_count`.
-/

namespace MMAnd

open Module Submodule

variable {α : Type}

/-! ### `affSpan` -/

lemma one_mem_affSpan (gs : List (Fn α)) : (1 : Fn α) ∈ affSpan gs :=
  subset_span (Or.inl (Or.inl rfl))

lemma coord_mem_affSpan (gs : List (Fn α)) (a : α) : coord a ∈ affSpan gs :=
  subset_span (Or.inl (Or.inr ⟨a, rfl⟩))

lemma gate_mem_affSpan {gs : List (Fn α)} {g : Fn α} (h : g ∈ gs) : g ∈ affSpan gs :=
  subset_span (Or.inr h)

lemma affSpan_le {l : List (Fn α)} {P : Submodule F2 (Fn α)} (h1 : (1 : Fn α) ∈ P)
    (hc : ∀ a, coord a ∈ P) (hg : ∀ g ∈ l, g ∈ P) : affSpan l ≤ P := by
  refine span_le.2 ?_
  rintro f ((hf | ⟨a, rfl⟩) | hf)
  · rw [Set.mem_singleton_iff.1 hf]; exact h1
  · exact hc a
  · exact hg f hf

lemma affSpan_mono {l1 l2 : List (Fn α)} (h : ∀ g ∈ l1, g ∈ l2) : affSpan l1 ≤ affSpan l2 :=
  affSpan_le (one_mem_affSpan _) (coord_mem_affSpan _) (fun g hg => gate_mem_affSpan (h g hg))

lemma affSpan_cons (g : Fn α) (l : List (Fn α)) :
    affSpan (g :: l) = span F2 {g} ⊔ affSpan l := by
  apply le_antisymm
  · refine affSpan_le (mem_sup_right (one_mem_affSpan _))
      (fun a => mem_sup_right (coord_mem_affSpan _ a)) ?_
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact mem_sup_left (mem_span_singleton_self _)
    · exact mem_sup_right (gate_mem_affSpan hf)
  · refine sup_le ?_ (affSpan_mono (fun g hg => List.mem_cons_of_mem _ hg))
    exact (span_singleton_le_iff_mem _ _).2 (gate_mem_affSpan (List.mem_cons_self))

lemma mem_affSpan_cons {g f : Fn α} {l : List (Fn α)} (h : f ∈ affSpan (g :: l)) :
    ∃ c : F2, ∃ r ∈ affSpan l, f = c • g + r := by
  rw [affSpan_cons, mem_sup] at h
  obtain ⟨y, hy, z, hz, rfl⟩ := h
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
  exact ⟨c, z, hz, rfl⟩

lemma affSpan_append_of {l2 l3 : List (Fn α)} (h : ∀ g ∈ l2, g ∈ affSpan l3) :
    affSpan (l2 ++ l3) = affSpan l3 := by
  apply le_antisymm
  · refine affSpan_le (one_mem_affSpan _) (coord_mem_affSpan _) ?_
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h g hg
    · exact gate_mem_affSpan hg
  · exact affSpan_mono (fun g hg => List.mem_append_right _ hg)

lemma affSpan_cons_congr {l l' : List (Fn α)} (g : Fn α) (h : affSpan l = affSpan l') :
    affSpan (g :: l) = affSpan (g :: l') := by
  rw [affSpan_cons, affSpan_cons, h]

/-! ### Valid gate sequences -/

lemma ValidGates.of_append {l1 l2 : List (Fn α)} (h : ValidGates (l1 ++ l2)) : ValidGates l2 := by
  induction l1 with
  | nil => simpa using h
  | cons g l ih => exact ih h.1

/-- Removing gates that are already free combinations of the gates below them. -/
lemma prune (l1 l2 l3 : List (Fn α)) (h : ∀ g ∈ l2, g ∈ affSpan l3)
    (hv : ValidGates (l1 ++ l2 ++ l3)) :
    ValidGates (l1 ++ l3) ∧ affSpan (l1 ++ l2 ++ l3) = affSpan (l1 ++ l3) := by
  induction l1 with
  | nil =>
    simp only [List.nil_append] at hv ⊢
    exact ⟨hv.of_append, affSpan_append_of h⟩
  | cons g l ih =>
    obtain ⟨hv1, a, ha, b, hb, hg⟩ := hv
    obtain ⟨ih1, ih2⟩ := ih hv1
    refine ⟨⟨ih1, a, ?_, b, ?_, hg⟩, ?_⟩
    · change a ∈ affSpan (l ++ l3); rw [← ih2]; exact ha
    · change b ∈ affSpan (l ++ l3); rw [← ih2]; exact hb
    · simp only [List.cons_append]
      exact affSpan_cons_congr g (by simpa using ih2)

/-- Precomposition of every function with a substitution `σ` of the inputs. -/
lemma map_affSpan_le (σ : (α → F2) → (α → F2)) (l l' : List (Fn α))
    (hc : ∀ a, (fun x => σ x a) ∈ affSpan l') (hg : ∀ g ∈ l, g ∘ σ ∈ affSpan l') :
    ∀ f ∈ affSpan l, f ∘ σ ∈ affSpan l' := by
  have : affSpan l ≤ (affSpan l').comap (LinearMap.funLeft F2 F2 σ) := by
    refine affSpan_le ?_ ?_ ?_
    · show (1 : Fn α) ∘ σ ∈ affSpan l'
      exact one_mem_affSpan _
    · intro a; exact hc a
    · intro g hg'; exact hg g hg'
  intro f hf
  exact this hf

/-- Composition lemma: if every coordinate of the substitution `σ` is computed by the valid
gates `B`, then any circuit composed with `σ`, stacked on `B`, is valid and computes the
composed functions. -/
theorem comp_valid (σ : (α → F2) → (α → F2)) (B : List (Fn α)) (hB : ValidGates B)
    (hσ : ∀ a, (fun x => σ x a) ∈ affSpan B) :
    ∀ gs : List (Fn α), ValidGates gs →
      ValidGates (gs.map (fun g => g ∘ σ) ++ B) ∧
      ∀ f ∈ affSpan gs, f ∘ σ ∈ affSpan (gs.map (fun g => g ∘ σ) ++ B) := by
  intro gs
  induction gs with
  | nil =>
    intro _
    simp only [List.map_nil, List.nil_append]
    exact ⟨hB, map_affSpan_le σ [] B hσ (by simp)⟩
  | cons g gs ih =>
    rintro ⟨hv, a, ha, b, hb, rfl⟩
    obtain ⟨ih1, ih2⟩ := ih hv
    have hsub : ∀ f ∈ affSpan (gs.map (fun g => g ∘ σ) ++ B),
        f ∈ affSpan ((a * b) ∘ σ :: (gs.map (fun g => g ∘ σ) ++ B)) :=
      fun f hf => affSpan_mono (fun g hg => List.mem_cons_of_mem _ hg) hf
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.cons_append]
      exact ⟨ih1, a ∘ σ, ih2 a ha, b ∘ σ, ih2 b hb, rfl⟩
    · simp only [List.map_cons, List.cons_append]
      refine map_affSpan_le σ _ _ ?_ ?_
      · intro c
        refine hsub _ (affSpan_mono (fun g hg => List.mem_append_right _ hg) (hσ c))
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact gate_mem_affSpan List.mem_cons_self
        · exact hsub _ (ih2 g' (gate_mem_affSpan hg'))

/-! ### `Lset` -/

lemma Lset_le {S : Set (Fn α)} {gs : List (Fn α)} (h : ComputesWith S gs) :
    Lset S ≤ gs.length :=
  Nat.sInf_le ⟨gs, rfl, h⟩

lemma Lset_spec {S : Set (Fn α)} (h : ∃ gs, ComputesWith S gs) :
    ∃ gs : List (Fn α), gs.length = Lset S ∧ ComputesWith S gs := by
  obtain ⟨gs, hgs⟩ := h
  exact Nat.sInf_mem (s := {s | ∃ gs : List (Fn α), gs.length = s ∧ ComputesWith S gs})
    ⟨gs.length, gs, rfl, hgs⟩

lemma le_Lset {S : Set (Fn α)} {k : ℕ} (hex : ∃ gs, ComputesWith S gs)
    (h : ∀ gs, ComputesWith S gs → k ≤ gs.length) : k ≤ Lset S := by
  obtain ⟨gs, hl, hc⟩ := Lset_spec hex
  rw [← hl]; exact h gs hc

lemma ComputesWith.mono {S S' : Set (Fn α)} {gs : List (Fn α)} (h : ComputesWith S' gs)
    (hS : S ⊆ span F2 S') : ComputesWith S gs :=
  ⟨h.1, fun f hf => (span_le.2 h.2) (hS hf)⟩

lemma Lset_mono {S S' : Set (Fn α)} (hS : S ⊆ span F2 S') (hex : ∃ gs, ComputesWith S' gs) :
    Lset S ≤ Lset S' := by
  obtain ⟨gs, hl, hc⟩ := Lset_spec hex
  rw [← hl]; exact Lset_le (hc.mono hS)

/-! ### Small facts about `ZMod 2` -/

lemma z2_add_self : ∀ a : F2, a + a = 0 := by decide

lemma z2_eq_one_of_ne_zero : ∀ {a : F2}, a ≠ 0 → a = 1 := by decide

lemma z2_add_add_cancel : ∀ a b : F2, a + b + a = b := by decide

/-! ### The substitution lemma (PROOF.md Lemma 1.3) -/

/-- `f` does not change along the directions `T`. -/
def TFree (T : Submodule F2 (α → F2)) (f : Fn α) : Prop := ∀ x, ∀ t ∈ T, f (x + t) = f x

lemma taffine_of_mem (T : Submodule F2 (α → F2)) (l : List (Fn α)) (hl : ∀ p ∈ l, TFree T p) :
    ∀ f ∈ affSpan l, ∃ φ : (α → F2) →ₗ[F2] F2, ∀ x, ∀ t ∈ T, f (x + t) = f x + φ t := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ((hf | ⟨a, rfl⟩) | hf)
    · rw [Set.mem_singleton_iff.1 hf]
      exact ⟨0, fun x t _ => by simp⟩
    · exact ⟨LinearMap.proj a, fun x t _ => by simp [coord]⟩
    · exact ⟨0, fun x t ht => by simpa using hl f hf x t ht⟩
  | zero => exact ⟨0, fun x t _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨φ, hφ⟩ := hf
    obtain ⟨ψ, hψ⟩ := hg
    exact ⟨φ + ψ, fun x t ht => by simp [hφ x t ht, hψ x t ht]; ring⟩
  | smul c f _ hf =>
    obtain ⟨φ, hφ⟩ := hf
    exact ⟨c • φ, fun x t ht => by simp [hφ x t ht]; ring⟩

lemma split_first (P : Fn α → Prop) :
    ∀ l : List (Fn α), (∃ g ∈ l, ¬ P g) →
      ∃ post G pre, l = post ++ G :: pre ∧ ¬ P G ∧ ∀ p ∈ pre, P p := by
  intro l
  induction l with
  | nil => rintro ⟨g, hg, _⟩; simp at hg
  | cons h rest ih =>
    intro hex
    by_cases hr : ∃ g ∈ rest, ¬ P g
    · obtain ⟨post, G, pre, rfl, hG, hpre⟩ := ih hr
      exact ⟨h :: post, G, pre, rfl, hG, hpre⟩
    · push Not at hr
      obtain ⟨g, hg, hng⟩ := hex
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨[], g, rest, rfl, hng, hr⟩
      · exact absurd (hr g hg) hng

lemma finrank_inf_ker_add_one (T : Submodule F2 (α → F2)) [Finite α] (φ : (α → F2) →ₗ[F2] F2)
    {t0 : α → F2} (ht0 : t0 ∈ T) (hφ : φ t0 ≠ 0) :
    finrank F2 (T ⊓ LinearMap.ker φ : Submodule F2 (α → F2)) + 1 = finrank F2 T := by
  set ψ : T →ₗ[F2] F2 := φ.comp T.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : finrank F2 (LinearMap.range ψ) = 1 := by
    have hle : finrank F2 (LinearMap.range ψ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ψ)
      simpa using this
    have hne : LinearMap.range ψ ≠ ⊥ := by
      intro h
      have : ψ ⟨t0, ht0⟩ ∈ LinearMap.range ψ := LinearMap.mem_range_self _ _
      rw [h, Submodule.mem_bot] at this
      exact hφ this
    have : finrank F2 (LinearMap.range ψ) ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.1 h)
    omega
  have hk : finrank F2 (LinearMap.ker ψ) = finrank F2 (T ⊓ LinearMap.ker φ : Submodule F2 _) := by
    have hm : (LinearMap.ker ψ).map T.subtype = T ⊓ LinearMap.ker φ := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, hw⟩
      · rintro ⟨hv, hv'⟩
        exact ⟨⟨v, hv⟩, hv', rfl⟩
    rw [← hm, Submodule.finrank_map_subtype_eq]
  omega

/-- The substitution lemma (PROOF.md Lemma 1.3), coordinate-free form.
Let `T` be a space of input directions. The functions of `F` do not change along `T`. The
functions of `G` are "linear along `T`" (all second differences along `T` vanish), and for
every nonzero direction `t ∈ T` some `g ∈ G` has a non-constant first difference along `t`.
Then any circuit computing `F ∪ G` has at least `Lset F + dim T` AND gates. -/
theorem subst_lower [Fintype α] (F : Set (Fn α)) :
    ∀ (k : ℕ) (T : Submodule F2 (α → F2)) (G : Set (Fn α)) (gs : List (Fn α)),
      finrank F2 T = k →
      (∀ f ∈ F, TFree T f) →
      (∀ g ∈ G, ∀ x, ∀ t ∈ T, ∀ s ∈ T, g (x + t + s) + g (x + t) + g (x + s) + g x = 0) →
      (∀ t ∈ T, t ≠ 0 → ∃ g ∈ G, ∃ x y, g (x + t) + g x ≠ g (y + t) + g y) →
      ValidGates gs → F ∪ G ⊆ affSpan gs → Lset F + k ≤ gs.length := by
  intro k
  induction k with
  | zero =>
    intro T G gs _ _ _ _ hv hc
    simpa using Lset_le ⟨hv, fun f hf => hc (Or.inl hf)⟩
  | succ k ih =>
    intro T G gs hk hF hG2 hInd hv hc
    -- a nonzero direction
    have hT : T ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hk; omega
    obtain ⟨t1, ht1, ht1ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
    -- some gate is not `T`-free
    have hex : ∃ g ∈ gs, ¬ TFree T g := by
      by_contra hall
      push Not at hall
      obtain ⟨g, hg, x, y, hxy⟩ := hInd t1 ht1 ht1ne
      obtain ⟨φ, hφ⟩ := taffine_of_mem T gs hall g (hc (Or.inr hg))
      apply hxy
      rw [hφ x t1 ht1, hφ y t1 ht1, z2_add_add_cancel, z2_add_add_cancel]
    obtain ⟨post, G0, pre, rfl, hG0, hpre⟩ := split_first (TFree T) gs hex
    have hv' : ValidGates (G0 :: pre) := hv.of_append
    obtain ⟨hvpre, a, ha, b, hb, hG0eq⟩ := hv'
    obtain ⟨φa, hφa⟩ := taffine_of_mem T pre hpre a ha
    obtain ⟨φb, hφb⟩ := taffine_of_mem T pre hpre b hb
    -- one factor `c` moves along some `t0 ∈ T`
    have hcex : ∃ c ∈ affSpan pre, ∃ φ : (α → F2) →ₗ[F2] F2,
        (∀ x, ∀ t ∈ T, c (x + t) = c x + φ t) ∧
        (∀ x, c x = 0 → G0 x = 0) ∧ ∃ t0 ∈ T, φ t0 = 1 := by
      by_cases h : ∃ t0 ∈ T, φa t0 ≠ 0
      · obtain ⟨t0, ht0, h0⟩ := h
        refine ⟨a, ha, φa, hφa, ?_, t0, ht0,
          z2_eq_one_of_ne_zero h0⟩
        intro x hx; rw [hG0eq]; simp [hx]
      · push Not at h
        by_cases h' : ∃ t0 ∈ T, φb t0 ≠ 0
        · obtain ⟨t0, ht0, h0⟩ := h'
          refine ⟨b, hb, φb, hφb, ?_, t0, ht0,
            z2_eq_one_of_ne_zero h0⟩
          intro x hx; rw [hG0eq]; simp [hx]
        · push Not at h'
          exfalso; apply hG0
          intro x t ht
          rw [hG0eq]
          show a (x + t) * b (x + t) = a x * b x
          rw [hφa x t ht, hφb x t ht, h t ht, h' t ht]; simp
    obtain ⟨c, hcmem, φ, hφ, hc0, t0, ht0, hφt0⟩ := hcex
    -- the substitution
    set σ : (α → F2) → (α → F2) := fun x => x + c x • t0 with hσdef
    have hσc : ∀ a', (fun x => σ x a') ∈ affSpan pre := by
      intro a'
      have : (fun x => σ x a') = coord a' + t0 a' • c := by
        funext x; simp [hσdef, coord, mul_comm]
      rw [this]
      exact add_mem (coord_mem_affSpan _ _) (smul_mem _ _ hcmem)
    have hfreeσ : ∀ f, TFree T f → f ∘ σ = f := by
      intro f hf; funext x
      exact hf x _ (smul_mem _ _ ht0)
    have hcσ : ∀ x, c (σ x) = 0 := by
      intro x
      show c (x + c x • t0) = 0
      rw [hφ x _ (smul_mem _ _ ht0), map_smul, hφt0, smul_eq_mul, mul_one, z2_add_self]
    obtain ⟨hvc, hmc⟩ := comp_valid σ pre hvpre hσc _ hv
    have hmap : (post ++ G0 :: pre).map (fun g => g ∘ σ) ++ pre =
        post.map (fun g => g ∘ σ) ++ (G0 ∘ σ :: pre) ++ pre := by
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      have hpm : pre.map (fun g => g ∘ σ) = pre := by
        conv_rhs => rw [← List.map_id pre]
        exact List.map_congr_left (fun p hp => hfreeσ p (hpre p hp))
      rw [hpm]
    rw [hmap] at hvc hmc
    have hl2 : ∀ g ∈ G0 ∘ σ :: pre, g ∈ affSpan pre := by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · have : G0 ∘ σ = 0 := by funext x; exact hc0 _ (hcσ x)
        rw [this]; exact zero_mem _
      · exact gate_mem_affSpan hg
    obtain ⟨hvnew, hspan⟩ := prune _ _ _ hl2 hvc
    rw [hspan] at hmc
    -- new direction space
    set T' : Submodule F2 (α → F2) := T ⊓ LinearMap.ker φ
    have hk' : finrank F2 T' = k := by
      change finrank F2 (T ⊓ LinearMap.ker φ : Submodule F2 (α → F2)) = k
      have := finrank_inf_ker_add_one T φ ht0 (by rw [hφt0]; decide)
      omega
    have hσadd : ∀ x, ∀ t ∈ T', σ (x + t) = σ x + t := by
      intro x t ht
      obtain ⟨htT, htk⟩ := Submodule.mem_inf.1 ht
      rw [LinearMap.mem_ker] at htk
      simp only [hσdef]
      rw [hφ x t htT, htk, add_zero]; abel
    have hDfree : ∀ g ∈ G, ∀ x, ∀ s ∈ T, ∀ t ∈ T,
        g (x + s + t) + g (x + s) = g (x + t) + g x := by
      intro g hg x s hs t ht
      have := hG2 g hg x s hs t ht
      have e : ∀ p q r w : F2, p + q + r + w = 0 → p + q = r + w := by decide
      exact e _ _ _ _ this
    have key := ih T' ((fun g => g ∘ σ) '' G) (post.map (fun g => g ∘ σ) ++ pre) hk'
      (fun f hf x t ht => hF f hf x t (Submodule.mem_inf.1 ht).1)
      (by
        rintro _ ⟨g, hg, rfl⟩ x t ht s hs
        simp only [Function.comp]
        rw [show x + t + s = x + (t + s) by abel, hσadd x _ (add_mem ht hs),
          hσadd x t ht, hσadd x s hs, ← add_assoc]
        exact hG2 g hg (σ x) t (Submodule.mem_inf.1 ht).1 s (Submodule.mem_inf.1 hs).1)
      (by
        intro t ht htne
        obtain ⟨g, hg, x, y, hxy⟩ := hInd t (Submodule.mem_inf.1 ht).1 htne
        refine ⟨g ∘ σ, ⟨g, hg, rfl⟩, x, y, ?_⟩
        simp only [Function.comp]
        rw [hσadd x t ht, hσadd y t ht]
        have hx := hDfree g hg x _ (smul_mem _ (c x) ht0) t (Submodule.mem_inf.1 ht).1
        have hy := hDfree g hg y _ (smul_mem _ (c y) ht0) t (Submodule.mem_inf.1 ht).1
        simp only [hσdef]
        rw [hx, hy]; exact hxy)
      hvnew
      (by
        rintro f (hf | ⟨g, hg, rfl⟩)
        · have := hmc f (hc (Or.inl hf))
          rwa [hfreeσ f (hF f hf)] at this
        · exact hmc g (hc (Or.inr hg)))
    simp only [List.length_append, List.length_map, List.length_cons] at key ⊢
    omega

end MMAnd
