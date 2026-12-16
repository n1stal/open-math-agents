import Mathlib

/-! # Characterizing the direct integral of Hilbert spaces

Source: https://math.stackexchange.com/questions/2378141
Credit: @n1stal

For a measurable field specified by a countable fundamental family, the
direct integral is characterized up to unique unitary equivalence by having
all its vectors represented by square-integrable measurable sections and
pairing them by integration. Representatives need not be unique. Equality
almost everywhere is automatically respected by the pairing formula.
-/

namespace OMA.S_mse_2378141

open MeasureTheory
open scoped InnerProductSpace

variable {B : Type} [MeasurableSpace B] (μ : Measure B)
  (H : B → Type) [∀ x, NormedAddCommGroup (H x)]
  [∀ x, InnerProductSpace ℂ (H x)] [∀ x, CompleteSpace (H x)]

abbrev Sections (u : ℕ → ∀ x, H x) :=
  {s : (∀ x, H x) // (∀ n, Measurable fun x => ⟪u n x, s x⟫_ℂ) ∧
    Integrable (fun x => ‖s x‖ ^ 2) μ}

def Realizes (u : ℕ → ∀ x, H x) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (j : Sections μ H u → E) : Prop :=
  Function.Surjective j ∧ ∀ s t, ⟪j s, j t⟫_ℂ = ∫ x, ⟪s.val x, t.val x⟫_ℂ ∂μ

theorem main :
    ∀ (u : ℕ → ∀ x, H x),
      (∀ m n, Measurable fun x => ⟪u m x, u n x⟫_ℂ) →
      (∀ x, DenseRange fun n => u n x) →
    ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (j : Sections μ H u → E) (k : Sections μ H u → F),
      Realizes μ H u j → Realizes μ H u k →
      ∃! U : E ≃ₗᵢ[ℂ] F, ∀ s, U (j s) = k s := by
  sorry

end OMA.S_mse_2378141
