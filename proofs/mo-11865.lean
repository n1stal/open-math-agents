import OMAStatements.S_mo_11865
import Mathlib

open OMA.S_mo_11865
open MeasureTheory Filter
open scoped InnerProductSpace Topology Classical

namespace OMA.Helpers_mo_11865

lemma setIntegral_eq_inner_ind {X : Type} [MeasurableSpace X] {μ : Measure X}
    {H : X → Type} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {ℋ : Type} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {S : Type} {eval : S → ∀ x, H x} {j : S → ℋ}
    {ind : ∀ (M : Set X), MeasurableSet M → S → S}
    (hind : ∀ (M : Set X) (hM : MeasurableSet M) (s : S) (x : X),
      eval (ind M hM s) x = if x ∈ M then eval s x else 0)
    {T : ℋ →L[ℂ] ℋ} {A : ∀ x, H x →L[ℂ] H x}
    (hA : Represents μ eval j T A)
    (M : Set X) (hM : MeasurableSet M) (s t : S) :
    ∫ x in M, ⟪A x (eval s x), eval t x⟫_ℂ ∂μ = ⟪T (j (ind M hM s)), j t⟫_ℂ := by
  rw [(hA (ind M hM s) t).2, ← integral_indicator hM]
  congr 1
  ext x
  rw [hind M hM s x]
  by_cases hx : x ∈ M
  · simp [hx]
  · simp [hx]

lemma clm_eq_of_inner_eq_on_dense {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P Q : E →L[ℂ] E) {u : ℕ → E}
    (hdense : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (hinner : ∀ m n : ℕ, ⟪P (u m), u n⟫_ℂ = ⟪Q (u m), u n⟫_ℂ) :
    P = Q := by
  have hpoint : ∀ m : ℕ, P (u m) = Q (u m) := by
    intro m
    let φ : E →L[ℂ] ℂ := innerSL ℂ (P (u m) - Q (u m))
    have hker : Submodule.span ℂ (Set.range u) ≤ φ.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      change ⟪P (u m) - Q (u m), u n⟫_ℂ = 0
      rw [inner_sub_left, hinner m n, sub_self]
    have hclosed : IsClosed (φ.ker : Set E) := φ.isClosed_ker
    have htop : (⊤ : Submodule ℂ E) ≤ φ.ker := by
      rw [← hdense]
      exact Submodule.topologicalClosure_minimal (Submodule.span ℂ (Set.range u)) hker hclosed
    have hself : P (u m) - Q (u m) ∈ φ.ker := htop trivial
    have hzero : ⟪P (u m) - Q (u m), P (u m) - Q (u m)⟫_ℂ = 0 := hself
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  let D : E →L[ℂ] E := P - Q
  have hkerD : Submodule.span ℂ (Set.range u) ≤ D.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    change P (u m) - Q (u m) = 0
    exact sub_eq_zero.mpr (hpoint m)
  have htopD : (⊤ : Submodule ℂ E) ≤ D.ker := by
    rw [← hdense]
    exact Submodule.topologicalClosure_minimal _ hkerD D.isClosed_ker
  ext x
  have hx : x ∈ D.ker := htopD trivial
  exact sub_eq_zero.mp hx

end OMA.Helpers_mo_11865

theorem OMA.solution : type_of% @OMA.S_mo_11865.main := by
  intro X _ _ _ _ μ _ _ v H _ _ ℋ _ _ S eval j ind hind T A hA
  have hrec : ∀ (M : Set X) (hM : MeasurableSet M) (s t : S),
      ∫ x in M, ⟪A x (eval s x), eval t x⟫_ℂ ∂μ = ⟪T (j (ind M hM s)), j t⟫_ℂ :=
    OMA.Helpers_mo_11865.setIntegral_eq_inner_ind hind hA
  refine ⟨hrec, ?_, ?_⟩
  · intro B hB
    have hmat : ∀ s t : S,
        (fun x => ⟪A x (eval s x), eval t x⟫_ℂ) =ᵐ[μ]
          (fun x => ⟪B x (eval s x), eval t x⟫_ℂ) := by
      intro s t
      apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      · intro M _ _; exact (hA s t).1.integrableOn
      · intro M _ _; exact (hB s t).1.integrableOn
      · intro M hM _
        rw [hrec M hM s t, OMA.Helpers_mo_11865.setIntegral_eq_inner_ind hind hB M hM s t]
    refine ⟨hmat, ?_⟩
    intro e hdense
    have hall : ∀ᵐ x ∂μ, ∀ m n : ℕ,
        ⟪A x (eval (e m) x), eval (e n) x⟫_ℂ = ⟪B x (eval (e m) x), eval (e n) x⟫_ℂ := by
      rw [ae_all_iff]
      intro m
      rw [ae_all_iff]
      intro n
      exact hmat (e m) (e n)
    filter_upwards [hdense, hall] with x hxd hxi
    exact OMA.Helpers_mo_11865.clm_eq_of_inner_eq_on_dense (A x) (B x) hxd hxi
  · intro s t
    have hint : LocallyIntegrable (fun x => ⟪A x (eval s x), eval t x⟫_ℂ) μ :=
      (hA s t).1.locallyIntegrable
    have hlim := v.ae_tendsto_average hint
    filter_upwards [hlim] with x hx
    refine hx.congr' ?_
    filter_upwards [v.eventually_filterAt_measurableSet x] with M hM
    rw [dif_pos hM, setAverage_eq, hrec M hM s t]
