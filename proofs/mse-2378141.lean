import OMAStatements.S_mse_2378141
import Mathlib

open OMA.S_mse_2378141
open MeasureTheory
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mse_2378141.main := by
  intro B _ μ H _ _ _ u _ _ E F _ _ _ _ _ _ j k hj hk
  have hpair : ∀ s t : Sections μ H u, ⟪k s, k t⟫_ℂ = ⟪j s, j t⟫_ℂ := fun s t => by
    rw [hk.2 s t, hj.2 s t]
  let r : E → Sections μ H u := Function.surjInv hj.1
  have hr : ∀ x : E, j (r x) = x := Function.surjInv_eq hj.1
  let A : E → F := fun x => k (r x)
  have hinner : ∀ (x : E) (t : Sections μ H u), ⟪A x, k t⟫_ℂ = ⟪x, j t⟫_ℂ := fun x t => by
    dsimp [A]
    rw [hpair (r x) t, hr x]
  have hAj : ∀ s : Sections μ H u, A (j s) = k s := fun s => by
    apply ext_inner_right ℂ
    intro y
    obtain ⟨t, rfl⟩ := hk.1 y
    rw [hinner (j s) t, hpair s t]
  have hadd : ∀ x y : E, A (x + y) = A x + A y := fun x y => by
    apply ext_inner_right ℂ
    intro z
    obtain ⟨t, rfl⟩ := hk.1 z
    rw [inner_add_left, hinner (x + y) t, hinner x t, hinner y t, inner_add_left]
  have hsmul : ∀ (c : ℂ) (x : E), A (c • x) = c • A x := fun c x => by
    apply ext_inner_right ℂ
    intro z
    obtain ⟨t, rfl⟩ := hk.1 z
    rw [inner_smul_left, hinner (c • x) t, hinner x t, inner_smul_left]
  let L : E →ₗ[ℂ] F :=
    { toFun := A
      map_add' := hadd
      map_smul' := hsmul }
  have hnorm : ∀ x : E, ‖L x‖ = ‖x‖ := fun x => by
    have hsq : (‖L x‖ : ℝ) ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ⟪L x, L x⟫_ℂ = ⟪x, x⟫_ℂ := by
        change ⟪A x, k (r x)⟫_ℂ = ⟪x, x⟫_ℂ
        rw [hinner x (r x), hr x]
      have h2 : ((‖L x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        simpa [inner_self_eq_norm_sq_to_K] using h1
      exact Complex.ofReal_injective h2
    have hnn1 : 0 ≤ ‖L x‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  let iso : E →ₗᵢ[ℂ] F := ⟨L, hnorm⟩
  have hsurj : Function.Surjective iso := fun y => by
    obtain ⟨s, rfl⟩ := hk.1 y
    exact ⟨j s, hAj s⟩
  let U : E ≃ₗᵢ[ℂ] F := LinearIsometryEquiv.ofSurjective iso hsurj
  refine ⟨U, fun s => hAj s, fun V hV => ?_⟩
  ext x
  obtain ⟨s, rfl⟩ := hj.1 x
  rw [hV s, show U (j s) = k s from hAj s]
