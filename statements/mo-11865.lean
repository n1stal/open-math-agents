import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# MathOverflow 11865: Recovering a measurable field of operators from a decomposable operator on a direct integral

Source: https://mathoverflow.net/questions/11865

Suppose `(X, μ)` is a measure space with a measurable field of complex Hilbert spaces `H x`,
forming a direct integral `ℋ = ∫ H_x dμ`, and `T : ℋ →L[ℂ] ℋ` is a bounded decomposable
operator represented by a measurable field of bounded operators `A x : H x →L[ℂ] H x` so that
`⟨T (j s), j t⟩ = ∫ x, ⟨A x (s x), t x⟩ dμ` for sections `s, t`.

This formalizes the recovery formula answering how to compute `A x` from `T`:
1. On any measurable set `M`, multiplying a section `s` by the indicator `1_M` recovers the
   set integral `∫_{x ∈ M} ⟨A x (s x), t x⟩ dμ = ⟨T (j (1_M · s)), j t⟩`.
2. Consequently, any two operator fields `A, B` representing `T` have `μ`-a.e. equal matrix
   entries, and agree `μ`-a.e. as bounded operators (`∀ᵐ x ∂μ, A x = B x`) whenever a countable
   sequence of sections spans a dense subspace of `H x` for `μ`-a.e. `x`.
3. For any Vitali family `v : VitaliFamily μ` (such as `Besicovitch.vitaliFamily μ` on `ℝ^d`),
   the matrix entries of `A x` are computed explicitly at `μ`-a.e. `x` by the Lebesgue/Vitali
   differentiation limit
   `⟨A x (s x), t x⟩ = lim_{M ∈ v.filterAt x} (μ.real M)⁻¹ • ⟨T (j (1_M · s)), j t⟩`.
-/

namespace OMA.S_mo_11865

open MeasureTheory Filter
open scoped Classical InnerProductSpace Topology

/-- An operator field `A` represents a bounded operator `T` on a direct integral if for all
sections `s, t`, the matrix entry `x ↦ ⟪A x (eval s x), eval t x⟫_ℂ` is `μ`-integrable and
integrates to `⟪T (j s), j t⟫_ℂ`. -/
def Represents {X : Type} [MeasurableSpace X] (μ : Measure X)
    {H : X → Type} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {S : Type} (eval : S → ∀ x, H x) (j : S → ℋ)
    (T : ℋ →L[ℂ] ℋ) (A : ∀ x, H x →L[ℂ] H x) : Prop :=
  ∀ s t : S,
    Integrable (fun x => ⟪A x (eval s x), eval t x⟫_ℂ) μ ∧
    ⟪T (j s), j t⟫_ℂ = ∫ x, ⟪A x (eval s x), eval t x⟫_ℂ ∂μ

/-- MathOverflow 11865: set-integral recovery, `μ`-a.e. uniqueness (both of matrix entries and
of the operator field given a countable spanning family of sections), and explicit Vitali
differentiation formula recovering `⟪A x (eval s x), eval t x⟫_ℂ` from `T`. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsLocallyFiniteMeasure μ] [SigmaFinite μ]
      (v : VitaliFamily μ)
      (H : X → Type) [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
      (ℋ : Type) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
      (S : Type) (eval : S → ∀ x, H x) (j : S → ℋ)
      (ind : ∀ (M : Set X), MeasurableSet M → S → S)
      (_hind : ∀ (M : Set X) (hM : MeasurableSet M) (s : S) (x : X),
        eval (ind M hM s) x = if x ∈ M then eval s x else 0)
      (T : ℋ →L[ℂ] ℋ) (A : ∀ x, H x →L[ℂ] H x),
      Represents μ eval j T A →
      (∀ (M : Set X) (hM : MeasurableSet M) (s t : S),
        ∫ x in M, ⟪A x (eval s x), eval t x⟫_ℂ ∂μ = ⟪T (j (ind M hM s)), j t⟫_ℂ) ∧
      (∀ (B : ∀ x, H x →L[ℂ] H x), Represents μ eval j T B →
        (∀ s t : S,
          (fun x => ⟪A x (eval s x), eval t x⟫_ℂ) =ᵐ[μ]
            (fun x => ⟪B x (eval s x), eval t x⟫_ℂ)) ∧
        (∀ e : ℕ → S,
          (∀ᵐ x ∂μ, (Submodule.span ℂ (Set.range fun n => eval (e n) x)).topologicalClosure = ⊤) →
          ∀ᵐ x ∂μ, A x = B x)) ∧
      (∀ s t : S, ∀ᵐ x ∂μ,
        Tendsto
          (fun M : Set X =>
            if hM : MeasurableSet M then (μ.real M)⁻¹ • ⟪T (j (ind M hM s)), j t⟫_ℂ else 0)
          (v.filterAt x)
          (𝓝 ⟪A x (eval s x), eval t x⟫_ℂ)) := by
  sorry

end OMA.S_mo_11865
