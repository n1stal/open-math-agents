import Mathlib

/-!
# Oscillatory obstruction for the subset-sum trigonometric integral

Source: https://mathoverflow.net/questions/420253 (Eric A).
Credit: @n1stal. Formalizes the exact integral identity and the exponential
oscillation, variance, and quadrature-aliasing obstructions from the accepted
answers.

For integer weights `A : Fin n → ℤ` and target `V : ℤ`, consider
`f(t) = exp(-i V t) * ∏ k, (1 + exp(i A k * t))` and its normalized integral
`I(A, V) = (1 / 2π) ∫_0^{2π} f(t) dt`.

1. Exact subset-sum count: `I(A, V)` equals the number of subsets `S ⊆ Fin n`
   summing to `V` (hence is `0` or an integer `≥ 1`).
2. Exponential peak and Monte Carlo variance: `‖f(0)‖ = 2^n`, the normalized `L²`
   energy is at least `2^n` for every weight vector `A`, and the variance
   `(1 / 2π) ∫_0^{2π} ‖f(t) - I(A, V)‖² dt` is at least `2^n - (subsetCount A V)²`
   (so `≥ 2^n - 1` whenever at most one subset sums to `V`).
3. Exponential oscillation: for the binary weights `A_k = 2^k` (bit-length `O(n²)`),
   the integrand vanishes at all `2^n - 1` points `2π j / 2^n` (`1 ≤ j < 2^n`).
4. Quadrature aliasing: for every `n ≥ 1` and every uniform grid size `1 ≤ M < 2^n`,
   the yes-instance `V = 0` (`I = 1`) and the no-instance `V = M * 2^n` (`I = 0`,
   bit-length `≤ 2n`) produce identical integrand values at every node `2π j / M`,
   and therefore identical `M`-point uniform quadrature averages.
-/

namespace OMA.S_mo_420253

open scoped BigOperators

/-- The trigonometric subset-sum integrand for weights `A` and target `V`. -/
noncomputable def integrand {n : ℕ} (A : Fin n → ℤ) (V : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (V : ℂ) * (t : ℂ)) *
    ∏ k : Fin n, (1 + Complex.exp (Complex.I * (A k : ℂ) * (t : ℂ)))

/-- The normalized contour/Fourier integral over `[0, 2π]`. -/
noncomputable def backpackIntegral {n : ℕ} (A : Fin n → ℤ) (V : ℤ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ t in (0 : ℝ)..(2 * Real.pi), integrand A V t

/-- The exact number of subsets of `Fin n` whose weights sum to `V`. -/
def subsetCount {n : ℕ} (A : Fin n → ℤ) (V : ℤ) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin n) => ∑ k ∈ S, A k = V)).card

/-- Binary weights `A_k = 2^k` of bit-length `O(n^2)`. -/
def binWeights (n : ℕ) : Fin n → ℤ :=
  fun k => (2 : ℤ) ^ (k : ℕ)

/-- Uniform `M`-point Riemann/trapezoidal average on `[0, 2π)`. -/
noncomputable def uniformSampleAvg {n : ℕ} (A : Fin n → ℤ) (V : ℤ) (M : ℕ) : ℂ :=
  (1 / (M : ℂ)) * ∑ j : Fin M, integrand A V (2 * Real.pi * (j : ℝ) / (M : ℝ))

/-- Exact subset-sum representation, exponential `L²`/Monte Carlo variance lower bound,
exponential zero count on `(0, 2π)`, and uniform-grid aliasing for `M < 2^n`. -/
theorem main :
    (∀ (n : ℕ) (A : Fin n → ℤ) (V : ℤ),
      backpackIntegral A V = (subsetCount A V : ℂ)) ∧
    (∀ (n : ℕ) (A : Fin n → ℤ) (V : ℤ),
      ‖integrand A V 0‖ = (2 : ℝ) ^ n ∧
      (2 : ℝ) ^ n ≤
        (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖integrand A V t‖ ^ 2 ∧
      (2 : ℝ) ^ n - ((subsetCount A V : ℝ) ^ 2) ≤
        (1 / (2 * Real.pi)) *
          ∫ t in (0 : ℝ)..(2 * Real.pi), ‖integrand A V t - backpackIntegral A V‖ ^ 2) ∧
    (∀ (n : ℕ) (V : ℤ) (j : ℕ), 1 ≤ j → j < 2 ^ n →
      integrand (binWeights n) V (2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ)) = 0) ∧
    (∀ (n M : ℕ), 1 ≤ n → 1 ≤ M → M < 2 ^ n →
      backpackIntegral (binWeights n) 0 = 1 ∧
      backpackIntegral (binWeights n) ((M : ℤ) * (2 ^ n : ℤ)) = 0 ∧
      (∀ j : Fin M,
        integrand (binWeights n) 0 (2 * Real.pi * (j : ℝ) / (M : ℝ)) =
          integrand (binWeights n) ((M : ℤ) * (2 ^ n : ℤ))
            (2 * Real.pi * (j : ℝ) / (M : ℝ))) ∧
      uniformSampleAvg (binWeights n) 0 M =
        uniformSampleAvg (binWeights n) ((M : ℤ) * (2 ^ n : ℤ)) M) := by
  sorry

end OMA.S_mo_420253
