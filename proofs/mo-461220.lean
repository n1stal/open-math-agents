import OMAStatements.S_mo_461220

open OMA.S_mo_461220

namespace TorusExample

private lemma mode_eq (δ θ : ℝ) (k : ℤ) : mode δ θ k = (k : ℝ) * weight δ k := by
  have hd : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
    simpa using (hasDerivAt_id' θ).const_mul (k : ℝ)
  unfold mode
  rw [hd.sin.deriv, hd.cos.deriv]
  linear_combination (k : ℝ) * weight δ k * Real.sin_sq_add_cos_sq (k * θ)

private lemma gauss (δ : ℝ) (hδ : 0 < δ) (d : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-δ * (n : ℝ) ^ 2)) := by
  refine (Real.summable_pow_mul_exp_neg_nat_mul d hδ).of_nonneg_of_le
    (fun n => by positivity) ?_
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_monotone
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hδ.le)
  exact_mod_cast Nat.le_self_pow two_ne_zero n

private lemma weight_sum (δ : ℝ) (hδ : 0 < δ) : Summable (weight δ) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [weight] using gauss δ hδ 0

private lemma mode_sum (δ θ : ℝ) (hδ : 0 < δ) : Summable (mode δ θ) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [mode_eq, weight] using gauss δ hδ 1
  · simpa [mode_eq, weight, neg_mul] using (gauss δ hδ 1).neg

private lemma cancellation (δ θ : ℝ) : berry δ θ = 0 := by
  have h : (∑' k : ℤ, mode δ θ k) = -(∑' k : ℤ, mode δ θ k) := by
    calc
      _ = ∑' k : ℤ, mode δ θ (-k) := ((Equiv.neg ℤ).tsum_eq (mode δ θ)).symm
      _ = ∑' k : ℤ, -mode δ θ k := by
        apply tsum_congr
        intro k
        simp [mode_eq, weight, neg_mul]
      _ = _ := by rw [tsum_neg]
  have hz : (∑' k : ℤ, mode δ θ k) = 0 := by linarith
  unfold berry
  rw [hz, zero_div]

private lemma manyPhases : Uncountable Circle := by
  have hi : Function.Injective (fun x : ℝ => Circle.exp (Real.arctan x)) := by
    intro x y heq
    apply Real.arctan_injective
    have hr : ∀ t : ℝ, Real.arctan t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      fun t => ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos] :
      Real.pi / 2 - -(Real.pi / 2) < 2 * Real.pi) (hr x) (hr y) heq
  exact hi.uncountable

end TorusExample

open TorusExample

theorem OMA.solution : type_of% @OMA.S_mo_461220.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    simp [canonical, sectionAngles]
  · intro δ hδ
    have hs := weight_sum δ hδ
    exact ⟨hs, hs.tsum_pos (fun k => (Real.exp_pos _).le) 0 (Real.exp_pos _)⟩
  · intro θ
    refine ⟨fun δ hδ => ⟨mode_sum δ θ hδ, cancellation δ θ⟩, ?_⟩
    simp only [cancellation]
    exact tendsto_const_nhds
  · rintro N ⟨e⟩
    have : Uncountable Circle := manyPhases
    have : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
    have hq : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk_surjective
    have : Countable (Multiplicative ℤ ⧸ N) := hq.countable
    let f := QuotientGroup.quotientKerEquivOfSurjective character (fun z => ⟨z, rfl⟩)
    exact not_countable (f.surjective.comp e.surjective).countable
