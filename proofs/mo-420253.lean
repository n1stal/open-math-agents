import OMAStatements.S_mo_420253

open OMA.S_mo_420253
open scoped BigOperators

namespace BackpackIntegralProof

private lemma exp_int_two_pi (m : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
  have h : Complex.I * (m : ℂ) * (2 * Real.pi : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma integral_exp_int (m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [intervalIntegral.integral_const]
  · set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      have h3 := h2.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      simpa [c] using exp_int_two_pi m
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, h2pi, sub_self]

private lemma integrand_expand {n : ℕ} (A : Fin n → ℤ) (V : ℤ) (t : ℝ) :
    integrand A V t =
      ∑ S : Finset (Fin n),
        Complex.exp (Complex.I * (((∑ k ∈ S, A k) - V : ℤ) : ℂ) * (t : ℂ)) := by
  unfold integrand
  have hprod : ∏ k ∈ (Finset.univ : Finset (Fin n)),
      (1 + Complex.exp (Complex.I * (A k : ℂ) * (t : ℂ))) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ k ∈ S, Complex.exp (Complex.I * (A k : ℂ) * (t : ℂ)) := by
    rw [Finset.prod_one_add]
  rw [hprod, Finset.mul_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  push_cast
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma backpackIntegral_eq {n : ℕ} (A : Fin n → ℤ) (V : ℤ) :
    backpackIntegral A V = (subsetCount A V : ℂ) := by
  unfold backpackIntegral
  have hfun : (fun t : ℝ => integrand A V t) =
      fun t : ℝ => ∑ S : Finset (Fin n),
        Complex.exp (Complex.I * (((∑ k ∈ S, A k) - V : ℤ) : ℂ) * (t : ℂ)) :=
    funext (integrand_expand A V)
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp_rw [integral_exp_int]
    have hsum : ∑ S : Finset (Fin n),
        (if (∑ k ∈ S, A k) - V = 0 then (2 * Real.pi : ℂ) else 0) =
        ((Finset.univ.filter (fun S : Finset (Fin n) => ∑ k ∈ S, A k = V)).card : ℂ) *
          (2 * Real.pi : ℂ) := by
      have hsub : ∀ S : Finset (Fin n), ((∑ k ∈ S, A k) - V = 0) ↔ ∑ k ∈ S, A k = V :=
        fun S => sub_eq_zero
      simp_rw [hsub]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    unfold subsetCount
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
    field_simp [hpi]
  · intro S _
    exact (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))

private lemma norm_sq_integrand_eq {n : ℕ} (A : Fin n → ℤ) (V : ℤ) (t : ℝ) :
    (‖integrand A V t‖ ^ 2 : ℝ) =
      (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        Complex.exp (Complex.I * (((∑ k ∈ S, A k) - (∑ k ∈ T, A k) : ℤ) : ℂ) * (t : ℂ))).re := by
  have h1 : ((‖integrand A V t‖ ^ 2 : ℝ) : ℂ) =
      integrand A V t * starRingEnd ℂ (integrand A V t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : integrand A V t * starRingEnd ℂ (integrand A V t) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        Complex.exp (Complex.I * (((∑ k ∈ S, A k) - (∑ k ∈ T, A k) : ℤ) : ℂ) * (t : ℂ)) := by
    rw [integrand_expand A V t, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro T _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    push_cast
    ring
  have hre := congrArg Complex.re (h1.trans h2)
  simpa only [Complex.ofReal_re] using hre

private lemma energy_lower_bound {n : ℕ} (A : Fin n → ℤ) (V : ℤ) :
    (2 : ℝ) ^ n ≤
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖integrand A V t‖ ^ 2 := by
  have hfun : (fun t : ℝ => ‖integrand A V t‖ ^ 2) =
      fun t : ℝ => (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        Complex.exp (Complex.I * (((∑ k ∈ S, A k) - (∑ k ∈ T, A k) : ℤ) : ℂ) * (t : ℂ))).re :=
    funext (norm_sq_integrand_eq A V)
  rw [hfun]
  have hint_c : IntervalIntegrable
      (fun t : ℝ => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        Complex.exp (Complex.I * (((∑ k ∈ S, A k) - (∑ k ∈ T, A k) : ℤ) : ℂ) * (t : ℂ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hre_int :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          Complex.exp (Complex.I * (((∑ k ∈ S, A k) - (∑ k ∈ T, A k) : ℤ) : ℂ) * (t : ℂ))).re) =
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          Complex.exp (Complex.I * (((∑ k ∈ S, A k) - (∑ k ∈ T, A k) : ℤ) : ℂ) * (t : ℂ))).re := by
    exact Complex.reCLM.intervalIntegral_comp_comm hint_c
  rw [hre_int, intervalIntegral.integral_finsetSum]
  · have hinner : ∀ S : Finset (Fin n),
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ∑ T : Finset (Fin n),
            Complex.exp (Complex.I * (((∑ k ∈ S, A k) - (∑ k ∈ T, A k) : ℤ) : ℂ) * (t : ℂ))) =
        ∑ T : Finset (Fin n),
          (if (∑ k ∈ S, A k) - (∑ k ∈ T, A k) = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro S
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [integral_exp_int]
      · intro T _
        exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    simp_rw [hinner]
    rw [Complex.re_sum]
    have hterm : ∀ S : Finset (Fin n),
        2 * Real.pi ≤ (∑ T : Finset (Fin n),
          (if (∑ k ∈ S, A k) - (∑ k ∈ T, A k) = 0 then (2 * Real.pi : ℂ) else 0)).re := by
      intro S
      rw [Complex.re_sum]
      have hnonneg : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))),
          0 ≤ (if (∑ k ∈ S, A k) - (∑ k ∈ T, A k) = 0 then (2 * Real.pi : ℂ) else 0).re := by
        intro T _
        split_ifs
        · simp [Real.pi_pos.le]
        · simp
      have hdiag : (if (∑ k ∈ S, A k) - (∑ k ∈ S, A k) = 0 then (2 * Real.pi : ℂ) else 0).re =
          2 * Real.pi := by
        simp
      rw [← hdiag]
      exact Finset.single_le_sum hnonneg (Finset.mem_univ S)
    have hsum_ge : ∑ _S : Finset (Fin n), (2 * Real.pi) ≤
        ∑ S : Finset (Fin n), (∑ T : Finset (Fin n),
          (if (∑ k ∈ S, A k) - (∑ k ∈ T, A k) = 0 then (2 * Real.pi : ℂ) else 0)).re :=
      Finset.sum_le_sum (fun S _ => hterm S)
    have hcard : (∑ _S : Finset (Fin n), (2 * Real.pi)) = (2 : ℝ) ^ n * (2 * Real.pi) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      norm_cast
    rw [hcard] at hsum_ge
    have hpi : 0 < 2 * Real.pi := by positivity
    calc
      (2 : ℝ) ^ n = (1 / (2 * Real.pi)) * ((2 : ℝ) ^ n * (2 * Real.pi)) := by
        field_simp [hpi.ne']
      _ ≤ (1 / (2 * Real.pi)) * ∑ S : Finset (Fin n), (∑ T : Finset (Fin n),
          (if (∑ k ∈ S, A k) - (∑ k ∈ T, A k) = 0 then (2 * Real.pi : ℂ) else 0)).re := by
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  · intro S _
    exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)

private lemma variance_eq {n : ℕ} (A : Fin n → ℤ) (V : ℤ) :
    (1 / (2 * Real.pi)) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖integrand A V t - backpackIntegral A V‖ ^ 2 =
    (1 / (2 * Real.pi)) *
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖integrand A V t‖ ^ 2) -
      (subsetCount A V : ℝ) ^ 2 := by
  set c : ℝ := (subsetCount A V : ℝ)
  have hI : backpackIntegral A V = (c : ℂ) := by
    simpa [c] using backpackIntegral_eq A V
  have hpt : ∀ t : ℝ, ‖integrand A V t - backpackIntegral A V‖ ^ 2 =
      ‖integrand A V t‖ ^ 2 - 2 * c * (integrand A V t).re + c ^ 2 := by
    intro t
    rw [hI]
    have hnorm : ‖integrand A V t - (c : ℂ)‖ ^ 2 =
        Complex.normSq (integrand A V t - (c : ℂ)) := (Complex.normSq_eq_norm_sq _).symm
    have hnorm0 : ‖integrand A V t‖ ^ 2 = Complex.normSq (integrand A V t) :=
      (Complex.normSq_eq_norm_sq _).symm
    rw [hnorm, hnorm0, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  simp_rw [hpt]
  have hf1 : IntervalIntegrable (fun t : ℝ => ‖integrand A V t‖ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold integrand; fun_prop) 0 (2 * Real.pi)
  have hf2 : IntervalIntegrable (fun t : ℝ => 2 * c * (integrand A V t).re)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold integrand; fun_prop) 0 (2 * Real.pi)
  have hf3 : IntervalIntegrable (fun _ : ℝ => c ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add (hf1.sub hf2) hf3,
    intervalIntegral.integral_sub hf1 hf2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  have hint_f : IntervalIntegrable (fun t : ℝ => integrand A V t)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by unfold integrand; fun_prop) 0 (2 * Real.pi)
  have hre : ∫ t in (0 : ℝ)..(2 * Real.pi), (integrand A V t).re =
      (∫ t in (0 : ℝ)..(2 * Real.pi), integrand A V t).re :=
    Complex.reCLM.intervalIntegral_comp_comm hint_f
  have hint_val : ∫ t in (0 : ℝ)..(2 * Real.pi), integrand A V t = (c : ℂ) * (2 * Real.pi : ℂ) := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
    have h := hI
    unfold backpackIntegral at h
    calc
      ∫ t in (0 : ℝ)..(2 * Real.pi), integrand A V t
          = ((1 / (2 * Real.pi : ℂ)) * ∫ t in (0 : ℝ)..(2 * Real.pi), integrand A V t) *
              (2 * Real.pi : ℂ) := by field_simp [hpi]
      _ = (c : ℂ) * (2 * Real.pi : ℂ) := by rw [h]
  rw [hre, hint_val]
  have hre_c : ((c : ℂ) * (2 * Real.pi : ℂ)).re = c * (2 * Real.pi) := by
    simp
  rw [hre_c]
  simp only [sub_zero, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

private lemma odd_part_decomp : ∀ j : ℕ, 1 ≤ j →
    ∃ k q : ℕ, j = 2 ^ k * (2 * q + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨q, rfl⟩
    · have hm : 1 ≤ m := by omega
      have hmlt : m < m + m := by omega
      rcases ih m hmlt hm with ⟨k, q, hkq⟩
      refine ⟨k + 1, q, ?_⟩
      calc
        m + m = 2 * m := by ring
        _ = 2 * (2 ^ k * (2 * q + 1)) := by rw [hkq]
        _ = 2 ^ (k + 1) * (2 * q + 1) := by ring
    · exact ⟨0, q, by ring⟩

private lemma binWeights_zero {n : ℕ} (V : ℤ) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j < 2 ^ n) :
    integrand (binWeights n) V (2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ)) = 0 := by
  rcases odd_part_decomp j hj1 with ⟨k, q, hkq⟩
  have hk_lt : k < n := by
    by_contra hge
    have hge : n ≤ k := Nat.le_of_not_lt (fun h => hge h)
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
    have hle : 2 ^ k ≤ j := by
      rw [hkq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  set r : Fin n := ⟨n - 1 - k, by omega⟩
  unfold integrand
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  have hkn : n - 1 - k + k + 1 = n := by omega
  have harg : Complex.I * ((binWeights n r : ℤ) : ℂ) *
      ((2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) =
      (((2 * q + 1 : ℕ) : ℂ) * Real.pi * Complex.I) := by
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    have hreal : ((2 : ℝ) ^ (n - 1 - k)) * (2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
        ((2 * q + 1 : ℕ) : ℝ) * Real.pi := by
      have hpow : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n - 1 - k) * (2 : ℝ) ^ k * 2 := by
        have hnat : 2 ^ n = 2 ^ (n - 1 - k) * 2 ^ k * 2 := by
          calc
            2 ^ n = 2 ^ (n - 1 - k + k + 1) := by rw [hkn]
            _ = 2 ^ (n - 1 - k) * 2 ^ k * 2 := by rw [pow_add, pow_add, pow_one]
        exact_mod_cast hnat
      have hjr : (j : ℝ) = (2 : ℝ) ^ k * ((2 * q + 1 : ℕ) : ℝ) := by
        exact_mod_cast hkq
      rw [hjr, hpow]
      have ha : (2 : ℝ) ^ (n - 1 - k) ≠ 0 := by positivity
      have hb : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [ha, hb]
    have hcast : ((binWeights n r : ℤ) : ℂ) = (((2 : ℝ) ^ (n - 1 - k) : ℝ) : ℂ) := by
      simp [binWeights, r]
    rw [hcast]
    have hmul : Complex.I * (((2 : ℝ) ^ (n - 1 - k) : ℝ) : ℂ) *
        ((2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) =
        ((((2 : ℝ) ^ (n - 1 - k)) * (2 * Real.pi * (j : ℝ) / ((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast
      ring
    rw [hmul, hreal]
    push_cast
    ring
  rw [harg]
  have hexp : Complex.exp ((((2 * q + 1 : ℕ) : ℂ) * Real.pi * Complex.I)) = -1 := by
    have hsplit : (((2 * q + 1 : ℕ) : ℂ) * Real.pi * Complex.I) =
        (q : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  rw [hexp]
  ring

private lemma binWeights_sum_univ (n : ℕ) :
    ∑ k : Fin n, binWeights n k = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin m, binWeights (m + 1) i.castSucc = ∑ i : Fin m, binWeights m i := rfl
    rw [hcast, ih]
    simp [binWeights]
    ring

private lemma binWeights_sum_lt (n : ℕ) (S : Finset (Fin n)) :
    ∑ k ∈ S, binWeights n k < (2 : ℤ) ^ n := by
  have hle : ∑ k ∈ S, binWeights n k ≤ ∑ k : Fin n, binWeights n k := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro k
    unfold binWeights
    positivity
  have htot := binWeights_sum_univ n
  omega

private lemma binWeights_subsetCount_zero (n : ℕ) :
    subsetCount (binWeights n) 0 = 1 := by
  unfold subsetCount
  have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => ∑ k ∈ S, binWeights n k = 0) =
      {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsum
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨k₀, hk₀⟩
      have hpos : (0 : ℤ) < binWeights n k₀ := by unfold binWeights; positivity
      have hge : binWeights n k₀ ≤ ∑ k ∈ S, binWeights n k :=
        Finset.single_le_sum (fun k _ => by unfold binWeights; positivity) hk₀
      omega
    · rintro rfl
      simp
  rw [hfilt, Finset.card_singleton]

private lemma binWeights_subsetCount_large (n M : ℕ) (hM : 1 ≤ M) :
    subsetCount (binWeights n) ((M : ℤ) * (2 ^ n : ℤ)) = 0 := by
  unfold subsetCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _
  have hlt := binWeights_sum_lt n S
  have hge : (2 : ℤ) ^ n ≤ (M : ℤ) * (2 ^ n : ℤ) := by
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
    nlinarith
  omega

end BackpackIntegralProof

open BackpackIntegralProof

theorem OMA.solution : type_of% @OMA.S_mo_420253.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A V
    exact backpackIntegral_eq A V
  · intro n A V
    refine ⟨?_, energy_lower_bound A V, ?_⟩
    · unfold integrand
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    · rw [variance_eq A V]
      have he := energy_lower_bound A V
      linarith
  · intro n V j hj1 hjn
    exact binWeights_zero V j hj1 hjn
  · intro n M _ hM _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [backpackIntegral_eq, binWeights_subsetCount_zero]
      simp
    · rw [backpackIntegral_eq, binWeights_subsetCount_large n M hM]
      simp
    · intro j
      unfold integrand
      congr 1
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
      set z : ℤ := -((2 : ℤ) ^ n * (j : ℕ))
      have harg : -Complex.I * (((M : ℤ) * (2 ^ n : ℤ) : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) =
          (z : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [z]
        push_cast
        field_simp [hMc]
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    · unfold uniformSampleAvg
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold integrand
      congr 1
      have hM0 : (M : ℝ) ≠ 0 := by positivity
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0
      set z : ℤ := -((2 : ℤ) ^ n * (j : ℕ))
      have harg : -Complex.I * (((M : ℤ) * (2 ^ n : ℤ) : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) =
          (z : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [z]
        push_cast
        field_simp [hMc]
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
