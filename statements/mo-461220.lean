import Mathlib

/-!
# Flat induced connections without matching monodromy groups

Source: https://mathoverflow.net/questions/461220 (Victor V Albert).
Credit: @n1stal. Product construction inspired by the answer citing
arXiv:2403.04572. Here both factors are circles.

The question asks for a proof or counterexample to the equivalence. Take
G = U(1) × U(1), H the first factor, and Γ the defining one-dimensional
unitary character. The quotient is the second circle, with fundamental
group written in winding-number coordinates as Multiplicative ℤ.

Use the product metric, global section z ↦ (1,z), and angular coordinates.
The Maurer-Cartan form is the pair of angle differentials, projected to
the first coordinate. In the induced space the first Fourier index is
fixed by Γ, and the second ranges over ℤ. The position ket at θ has
phase exp(-ikθ) in mode k. Heat regularization multiplies it by
exp(-δ(1+k²)/2). The common factor exp(-δ/2) cancels on normalization.
Thus the squared amplitudes before normalization are exp(-δk²).
For a phase c - i s the real Berry coefficient i⟨ψ,∂ψ⟩ is c s' - s c'.
We require convergence of both series and positivity of the normalizer.
-/

namespace OMA.S_mo_461220

open Filter Topology

noncomputable abbrev character : Circle →* Circle := MonoidHom.id Circle

noncomputable def sectionAngles (θ : ℝ) : ℝ × ℝ := (0, θ)

noncomputable def canonical (θ : ℝ) : ℝ :=
  deriv (fun x => (sectionAngles x).1) θ

noncomputable def weight (δ : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-δ * (k : ℝ) ^ 2)

noncomputable def mode (δ θ : ℝ) (k : ℤ) : ℝ :=
  weight δ k * (Real.cos (k * θ) * deriv (fun x : ℝ => Real.sin (k * x)) θ -
    Real.sin (k * θ) * deriv (fun x : ℝ => Real.cos (k * x)) θ)

noncomputable def berry (δ θ : ℝ) : ℝ :=
  (∑' k : ℤ, mode δ θ k) / (∑' k : ℤ, weight δ k)

/-- Both forms vanish in the global section, hence are flat. Even allowing
arbitrary subgroups in place of representation kernels on the fundamental
group side, the two quotients cannot be isomorphic. -/
theorem main :
    (∀ θ : ℝ, canonical θ = 0) ∧
    (∀ δ : ℝ, 0 < δ → Summable (weight δ) ∧ 0 < ∑' k : ℤ, weight δ k) ∧
    (∀ θ : ℝ, (∀ δ : ℝ, 0 < δ → Summable (mode δ θ) ∧ berry δ θ = 0) ∧
      Tendsto (fun δ => berry δ θ) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    ∀ N : Subgroup (Multiplicative ℤ),
      ¬ Nonempty ((Multiplicative ℤ ⧸ N) ≃* (Circle ⧸ character.ker)) := by sorry

end OMA.S_mo_461220
