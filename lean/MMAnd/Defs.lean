import Mathlib

/-!
# Definitions: XOR–AND circuits over F₂ and the AND-count `L`

All definitions used by the main theorems are in this file.

* `Fn α` : Boolean functions `{0,1}^α → {0,1}`, with values in `ZMod 2`. With pointwise
  operations this is a commutative `ZMod 2`-algebra: `+` is XOR and `*` is AND.
* `affSpan gs` : the functions that are XORs (F₂-linear combinations) of the constant `1`,
  the input coordinates `x ↦ x a`, and the functions in the list `gs`. These are exactly the
  functions an XOR–AND circuit can produce for free (XOR gates and constants are free) once the
  AND gates `gs` are available.
* `ValidGates gs` : the list `gs = [g_s, …, g_1]` (newest gate first) is a sequence of AND gates:
  every gate `g_i` equals `a_i * b_i` for some `a_i, b_i` in the free span of the inputs and the
  earlier gates `g_1, …, g_{i-1}`.
* `ComputesWith S gs` : the gates `gs` form a valid gate sequence, and every function of `S` is
  a free (affine) combination of inputs and gates: each output is an affine form.
* `Lset S` : the least number of AND gates of a circuit computing all functions of `S`.
* `L F` : for a map `F : {0,1}^α → {0,1}^β`, `L F = Lset` of its coordinate functions.
* `MM n` : `n × n` matrix multiplication over F₂, as a map from `{0,1}^{2n²}` to `{0,1}^{n²}`.
  The `2n²` inputs are indexed by `(Fin n × Fin n) ⊕ (Fin n × Fin n)`: `Sum.inl (i,k)` is
  `X i k` and `Sum.inr (k,j)` is `Y k j`. Output `(i,j)` is `∑ k, X i k * Y k j`.

This is the model of PROOF.md, Section 0.1: fan-in-2 AND gates over F₂, XOR gates and constants
free, depth and degree unrestricted, exact computation on all inputs. The circuit is described
semantically (by the functions its gates compute), which is equivalent to the syntactic
description: a gate is the product of two affine forms over the inputs and earlier gates, and
an affine form over F₂ evaluates to an element of `affSpan` of the earlier gates.
-/

namespace MMAnd

/-- The field with two elements. -/
abbrev F2 := ZMod 2

/-- Boolean functions on the inputs `α → F2`. Pointwise `+` is XOR and pointwise `*` is AND. -/
abbrev Fn (α : Type) := (α → F2) → F2

variable {α : Type}

/-- The input coordinate `x ↦ x a`. -/
def coord (a : α) : Fn α := fun x => x a

/-- Free (affine) combinations of the constant `1`, the input coordinates, and the gates `gs`. -/
def affSpan (gs : List (Fn α)) : Submodule F2 (Fn α) :=
  Submodule.span F2 ({1} ∪ Set.range coord ∪ {g | g ∈ gs})

/-- A valid sequence of AND gates, newest gate first: each gate is the product of two affine
combinations of the inputs and the earlier gates. -/
def ValidGates : List (Fn α) → Prop
  | [] => True
  | g :: gs => ValidGates gs ∧ ∃ a ∈ affSpan gs, ∃ b ∈ affSpan gs, g = a * b

/-- The gates `gs` form a circuit whose outputs include every function of `S`. -/
def ComputesWith (S : Set (Fn α)) (gs : List (Fn α)) : Prop :=
  ValidGates gs ∧ S ⊆ affSpan gs

/-- The least number of AND gates needed to compute all functions of `S`
(`sInf ∅ = 0` by convention; for the sets used below a circuit always exists). -/
noncomputable def Lset (S : Set (Fn α)) : ℕ :=
  sInf {s | ∃ gs : List (Fn α), gs.length = s ∧ ComputesWith S gs}

/-- The AND-count of a map `F : {0,1}^α → {0,1}^β`: the least number of AND gates of an
XOR–AND circuit computing all output coordinates of `F`. -/
noncomputable def L {β : Type} (F : (α → F2) → (β → F2)) : ℕ :=
  Lset (Set.range fun b : β => fun x => F x b)

/-- The input index set for `n × n` matrix multiplication: `Sum.inl (i,k)` is `X i k`,
`Sum.inr (k,j)` is `Y k j`. -/
abbrev MMIn (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- `n × n` matrix multiplication over F₂ as a map `{0,1}^{2n²} → {0,1}^{n²}`. -/
def MM (n : ℕ) : (MMIn n → F2) → (Fin n × Fin n → F2) :=
  fun z p => ∑ k : Fin n, z (Sum.inl (p.1, k)) * z (Sum.inr (k, p.2))

/-! Sanity checks. -/

/-- For `n = 1`, matrix multiplication is the single product `x * y`. -/
example (z : MMIn 1 → F2) :
    MM 1 z (0, 0) = z (Sum.inl (0, 0)) * z (Sum.inr (0, 0)) := by
  simp [MM]

/-- For `n = 2`, entry `(0,1)` is `X₀₀Y₀₁ + X₀₁Y₁₁`. -/
example (z : MMIn 2 → F2) :
    MM 2 z (0, 1) = z (Sum.inl (0, 0)) * z (Sum.inr (0, 1))
      + z (Sum.inl (0, 1)) * z (Sum.inr (1, 1)) := by
  simp [MM, Fin.sum_univ_two]

/-- A single AND gate `x_a * x_b` is a valid gate sequence. -/
example (a b : α) : ValidGates [coord a * coord b] :=
  ⟨trivial, coord a, Submodule.subset_span (Or.inl (Or.inr ⟨a, rfl⟩)),
    coord b, Submodule.subset_span (Or.inl (Or.inr ⟨b, rfl⟩)), rfl⟩

end MMAnd
