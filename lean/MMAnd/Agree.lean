import MMAnd.Circuit

/-!
# The agreement lemma (PROOF.md Lemma 3.1), counting form

If valid gates `gs` (with `s` gates) compute all functions of `S`, then there is an assignment
`A` of affine functions to the functions of `S` that agrees with all of them simultaneously on
at least `(3/4)^s · 2^|α|` inputs: `3^s · 2^|α| ≤ 4^s · #{x | ∀ f ∈ S, A f x = f x}`.
-/

namespace MMAnd

open Module Submodule
open scoped Classical

variable {α : Type} [Fintype α]

/-- Exactly three of `0, u, v, u+v+1` equal `u*v`. -/
lemma three_of_four : ∀ u v : F2,
    3 ≤ (Finset.univ.filter (fun r : Fin 4 => (![0, u, v, u + v + 1] : Fin 4 → F2) r = u * v)).card := by
  decide

lemma card_inputs : Fintype.card (α → F2) = 2 ^ Fintype.card α := by
  simp [Fintype.card_fun, ZMod.card]

theorem agree_count : ∀ (gs : List (Fn α)), ValidGates gs → ∀ S : Set (Fn α), S ⊆ affSpan gs →
    ∃ A : Fn α → Fn α, (∀ f, A f ∈ affSpan ([] : List (Fn α))) ∧
      3 ^ gs.length * 2 ^ Fintype.card α ≤
        4 ^ gs.length * (Finset.univ.filter (fun x : α → F2 => ∀ f ∈ S, A f x = f x)).card := by
  intro gs
  induction gs with
  | nil =>
    intro _ S hS
    refine ⟨fun f => if f ∈ affSpan ([] : List (Fn α)) then f else 0, ?_, ?_⟩
    · intro f
      dsimp only
      split_ifs with h
      · exact h
      · exact zero_mem _
    · have : (Finset.univ.filter (fun x : α → F2 => ∀ f ∈ S,
          (if f ∈ affSpan ([] : List (Fn α)) then f else 0) x = f x)) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro f hf
        have hf' : f ∈ affSpan ([] : List (Fn α)) := hS hf
        simp only [if_pos hf']
      rw [this, Finset.card_univ, card_inputs]; simp
  | cons g rest ih =>
    rintro ⟨hvr, a, ha, b, hb, hg⟩ S hS
    -- decompose every function of `S` as `c • g + r`
    have hdec : ∀ f ∈ S, ∃ c : F2, ∃ r ∈ affSpan rest, f = c • g + r :=
      fun f hf => mem_affSpan_cons (hS hf)
    choose! cf rf hrf hfeq using hdec
    set S' : Set (Fn α) := rf '' S ∪ {a, b}
    have hS' : S' ⊆ affSpan rest := by
      rintro f (⟨f', hf', rfl⟩ | hf)
      · exact hrf f' hf'
      · rcases hf with rfl | rfl
        · exact ha
        · exact hb
    obtain ⟨A', hA'aff, hcount⟩ := ih hvr S' hS'
    set cand : Fin 4 → Fn α := ![0, A' a, A' b, A' a + A' b + 1]
    set A : Fin 4 → Fn α → Fn α := fun r f => cf f • cand r + A' (rf f)
    set E' := Finset.univ.filter (fun x : α → F2 => ∀ f ∈ S', A' f x = f x)
    have hcount' : 3 ^ rest.length * 2 ^ Fintype.card α ≤ 4 ^ rest.length * E'.card := by
      convert hcount using 3
      ext x; simp [E']
    set E : Fin 4 → Finset (α → F2) :=
      fun r => Finset.univ.filter (fun x : α → F2 => ∀ f ∈ S, A r f x = f x)
    -- for `x ∈ E'`, at least three choices `r` put `x` in `E r`
    have hx3 : ∀ x ∈ E', 3 ≤ (Finset.univ.filter (fun r : Fin 4 => x ∈ E r)).card := by
      intro x hx
      simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hax : A' a x = a x := hx a (Or.inr (Or.inl rfl))
      have hbx : A' b x = b x := hx b (Or.inr (Or.inr rfl))
      refine le_trans (three_of_four (a x) (b x)) (Finset.card_le_card ?_)
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      intro f hf
      have hrx : cand r x = g x := by
        rw [hg]
        have : cand r x = (![0, a x, b x, a x + b x + 1] : Fin 4 → F2) r := by
          fin_cases r <;> simp [cand, hax, hbx]
        rw [this, hr]; rfl
      have hr' : A' (rf f) x = rf f x := hx (rf f) (Or.inl ⟨f, hf, rfl⟩)
      show cf f • cand r x + A' (rf f) x = f x
      conv_rhs => rw [hfeq f hf]
      rw [hrx, hr']; rfl
    have hsum : 3 * E'.card ≤ ∑ r, (E r).card := by
      have h1 : ∑ r, (E r).card = ∑ x : α → F2, (Finset.univ.filter (fun r : Fin 4 => x ∈ E r)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        simp [E]
      rw [h1, Finset.card_eq_sum_ones, Finset.mul_sum]
      calc ∑ x ∈ E', 3 * 1 ≤ ∑ x ∈ E', (Finset.univ.filter (fun r : Fin 4 => x ∈ E r)).card :=
            Finset.sum_le_sum (fun x hx => by simpa using hx3 x hx)
        _ ≤ ∑ x : α → F2, (Finset.univ.filter (fun r : Fin 4 => x ∈ E r)).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hpig : ∃ r, 3 * E'.card ≤ 4 * (E r).card := by
      by_contra hcon
      push Not at hcon
      have : ∑ r : Fin 4, 4 * (E r).card < ∑ _r : Fin 4, 3 * E'.card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => hcon r)
      rw [← Finset.mul_sum] at this
      simp at this
      omega
    have hcand : ∀ r, cand r ∈ affSpan ([] : List (Fn α)) := by
      have h0 : cand 0 ∈ affSpan ([] : List (Fn α)) := zero_mem _
      have h1 : cand 1 ∈ affSpan ([] : List (Fn α)) := hA'aff a
      have h2 : cand 2 ∈ affSpan ([] : List (Fn α)) := hA'aff b
      have h3 : cand 3 ∈ affSpan ([] : List (Fn α)) :=
        add_mem (add_mem (hA'aff a) (hA'aff b)) (one_mem_affSpan _)
      clear_value cand
      intro r
      fin_cases r
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    obtain ⟨r, hr⟩ := hpig
    refine ⟨A r, ?_, ?_⟩
    · intro f
      refine add_mem (smul_mem _ _ ?_) (hA'aff _)
      exact hcand r
    · simp only [List.length_cons, pow_succ]
      calc 3 ^ rest.length * 3 * 2 ^ Fintype.card α
          = 3 * (3 ^ rest.length * 2 ^ Fintype.card α) := by ring
        _ ≤ 3 * (4 ^ rest.length * E'.card) := Nat.mul_le_mul (le_refl 3) hcount'
        _ = 4 ^ rest.length * (3 * E'.card) := by ring
        _ ≤ 4 ^ rest.length * (4 * (E r).card) := Nat.mul_le_mul (le_refl _) hr
        _ = 4 ^ rest.length * 4 * (E r).card := by ring

/-- Agreement lower bound from any computing circuit. -/
theorem agree_of_computes {S : Set (Fn α)} {gs : List (Fn α)} (h : ComputesWith S gs) :
    ∃ A : Fn α → Fn α, (∀ f, A f ∈ affSpan ([] : List (Fn α))) ∧
      3 ^ gs.length * 2 ^ Fintype.card α ≤
        4 ^ gs.length * (Finset.univ.filter (fun x : α → F2 => ∀ f ∈ S, A f x = f x)).card :=
  agree_count gs h.1 S h.2

end MMAnd
