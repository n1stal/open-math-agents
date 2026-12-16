import OMAStatements.S_mo_228441

open OMA.S_mo_228441

namespace GeometricDegreeReduction

private lemma distSq_symm (p q : Point) : distSq p q = distSq q p := by
  unfold distSq
  ring

private lemma atParam_zero (p q : Point) : atParam p q 0 = p := by
  unfold atParam
  ext <;> simp

private lemma atParam_one (p q : Point) : atParam p q 1 = q := by
  unfold atParam
  ext <;> simp

private lemma atParam_symm (p q : Point) (t : ℝ) : atParam p q t = atParam q p (1 - t) := by
  unfold atParam
  ext <;> simp <;> ring

private lemma openSeg_symm (p q : Point) : openSeg p q = openSeg q p := by
  ext x
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨1 - t, by linarith, by linarith, atParam_symm p q t⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨1 - t, by linarith, by linarith, atParam_symm q p t⟩

private lemma closedSeg_symm (p q : Point) : closedSeg p q = closedSeg q p := by
  ext x
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨1 - t, by linarith, by linarith, atParam_symm p q t⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨1 - t, by linarith, by linarith, atParam_symm q p t⟩

private lemma atParam_inj {p q : Point} (hpq : p ≠ q) :
    Function.Injective (atParam p q) := by
  intro t₁ t₂ h
  have h1 : p.1 + t₁ * (q.1 - p.1) = p.1 + t₂ * (q.1 - p.1) := congrArg Prod.fst h
  have h2 : p.2 + t₁ * (q.2 - p.2) = p.2 + t₂ * (q.2 - p.2) := congrArg Prod.snd h
  by_cases hx : q.1 - p.1 = 0
  · have hy : q.2 - p.2 ≠ 0 := by
      intro hy
      apply hpq
      ext <;> linarith
    have : (t₁ - t₂) * (q.2 - p.2) = 0 := by linarith
    have ht : t₁ - t₂ = 0 := (mul_eq_zero.mp this).resolve_right hy
    linarith
  · have : (t₁ - t₂) * (q.1 - p.1) = 0 := by linarith
    have ht : t₁ - t₂ = 0 := (mul_eq_zero.mp this).resolve_right hx
    linarith

private lemma no_even_grid_in_dist2 (u v w : Point)
    (hu : IsEvenGridPoint u) (hv : IsEvenGridPoint v) (hw : IsEvenGridPoint w)
    (hdist : distSq u v = 4) : w ∉ openSeg u v := by
  rcases hu with ⟨a₁, b₁, he₁, rfl⟩
  rcases hv with ⟨a₂, b₂, he₂, rfl⟩
  rcases hw with ⟨a₃, b₃, he₃, rfl⟩
  rintro ⟨t, ht0, ht1, hEq⟩
  have hdistZ : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = 4 := by
    have hR : ((a₁ - a₂ : ℤ) : ℝ) ^ 2 + ((b₁ - b₂ : ℤ) : ℝ) ^ 2 = (4 : ℝ) := by
      simpa [distSq] using hdist
    exact_mod_cast hR
  have hx : (a₃ : ℝ) = (a₁ : ℝ) + t * ((a₂ : ℝ) - (a₁ : ℝ)) := congrArg Prod.fst hEq
  have hy : (b₃ : ℝ) = (b₁ : ℝ) + t * ((b₂ : ℝ) - (b₁ : ℝ)) := congrArg Prod.snd hEq
  rcases he₁ with ⟨k₁, hk₁⟩
  rcases he₃ with ⟨k₃, hk₃⟩
  have hcases : (a₂ - a₁ = 2 ∧ b₂ = b₁) ∨ (a₂ - a₁ = -2 ∧ b₂ = b₁) ∨
      (b₂ - b₁ = 2 ∧ a₂ = a₁) ∨ (b₂ - b₁ = -2 ∧ a₂ = a₁) := by
    have h1a : -2 ≤ a₁ - a₂ := by nlinarith [sq_nonneg (b₁ - b₂)]
    have h1b : a₁ - a₂ ≤ 2 := by nlinarith [sq_nonneg (b₁ - b₂)]
    have h2a : -2 ≤ b₁ - b₂ := by nlinarith [sq_nonneg (a₁ - a₂)]
    have h2b : b₁ - b₂ ≤ 2 := by nlinarith [sq_nonneg (a₁ - a₂)]
    generalize hda : a₁ - a₂ = da at hdistZ h1a h1b
    generalize hdb : b₁ - b₂ = db at hdistZ h2a h2b
    interval_cases da <;> interval_cases db <;> (try norm_num at hdistZ) <;> omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩
  · have hb3 : b₃ = b₁ := by
      have : (b₃ : ℝ) = (b₁ : ℝ) := by rw [hb] at hy; simpa using hy
      exact_mod_cast this
    have ha3_lo : (a₁ : ℝ) < (a₃ : ℝ) := by
      have hda : ((a₂ : ℝ) - (a₁ : ℝ)) = 2 := by exact_mod_cast ha
      rw [hda] at hx; linarith
    have ha3_hi : (a₃ : ℝ) < (a₁ : ℝ) + 2 := by
      have hda : ((a₂ : ℝ) - (a₁ : ℝ)) = 2 := by exact_mod_cast ha
      rw [hda] at hx; linarith
    have ha3_loZ : a₁ < a₃ := by exact_mod_cast ha3_lo
    have ha3_hiZ : a₃ < a₁ + 2 := by exact_mod_cast ha3_hi
    omega
  · have hb3 : b₃ = b₁ := by
      have : (b₃ : ℝ) = (b₁ : ℝ) := by rw [hb] at hy; simpa using hy
      exact_mod_cast this
    have ha3_lo : (a₁ : ℝ) - 2 < (a₃ : ℝ) := by
      have hda : ((a₂ : ℝ) - (a₁ : ℝ)) = -2 := by exact_mod_cast ha
      rw [hda] at hx; linarith
    have ha3_hi : (a₃ : ℝ) < (a₁ : ℝ) := by
      have hda : ((a₂ : ℝ) - (a₁ : ℝ)) = -2 := by exact_mod_cast ha
      rw [hda] at hx; linarith
    have ha3_loZ : a₁ - 2 < a₃ := by exact_mod_cast ha3_lo
    have ha3_hiZ : a₃ < a₁ := by exact_mod_cast ha3_hi
    omega
  · have ha3 : a₃ = a₁ := by
      have : (a₃ : ℝ) = (a₁ : ℝ) := by rw [ha] at hx; simpa using hx
      exact_mod_cast this
    have hb3_lo : (b₁ : ℝ) < (b₃ : ℝ) := by
      have hdb : ((b₂ : ℝ) - (b₁ : ℝ)) = 2 := by exact_mod_cast hb
      rw [hdb] at hy; linarith
    have hb3_hi : (b₃ : ℝ) < (b₁ : ℝ) + 2 := by
      have hdb : ((b₂ : ℝ) - (b₁ : ℝ)) = 2 := by exact_mod_cast hb
      rw [hdb] at hy; linarith
    have hb3_loZ : b₁ < b₃ := by exact_mod_cast hb3_lo
    have hb3_hiZ : b₃ < b₁ + 2 := by exact_mod_cast hb3_hi
    omega
  · have ha3 : a₃ = a₁ := by
      have : (a₃ : ℝ) = (a₁ : ℝ) := by rw [ha] at hx; simpa using hx
      exact_mod_cast this
    have hb3_lo : (b₁ : ℝ) - 2 < (b₃ : ℝ) := by
      have hdb : ((b₂ : ℝ) - (b₁ : ℝ)) = -2 := by exact_mod_cast hb
      rw [hdb] at hy; linarith
    have hb3_hi : (b₃ : ℝ) < (b₁ : ℝ) := by
      have hdb : ((b₂ : ℝ) - (b₁ : ℝ)) = -2 := by exact_mod_cast hb
      rw [hdb] at hy; linarith
    have hb3_loZ : b₁ - 2 < b₃ := by exact_mod_cast hb3_lo
    have hb3_hiZ : b₃ < b₁ := by exact_mod_cast hb3_hi
    omega

private lemma inter_subsingleton_of_no_interior_endpoint
    {u v p q : Point}
    (hdiff : ¬ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))
    (hp_not : p ∉ openSeg u v) (hq_not : q ∉ openSeg u v)
    (hu_not : u ∉ openSeg p q) (hv_not : v ∉ openSeg p q) :
    (openSeg u v ∩ closedSeg p q).Subsingleton := by
  rintro x₁ ⟨⟨t₁, ht₁0, ht₁1, hx₁u⟩, ⟨s₁, hs₁0, hs₁1, hx₁p⟩⟩
    x₂ ⟨⟨t₂, ht₂0, ht₂1, hx₂u⟩, ⟨s₂, hs₂0, hs₂1, hx₂p⟩⟩
  by_contra hne
  have ht_ne : t₁ ≠ t₂ := fun h => hne (by rw [hx₁u, hx₂u, h])
  have hs_ne : s₁ ≠ s₂ := fun h => hne (by rw [hx₁p, hx₂p, h])
  set α : ℝ := (s₂ - s₁) / (t₂ - t₁)
  have htd : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht_ne.symm
  have hsd : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs_ne.symm
  have hα : α ≠ 0 := div_ne_zero hsd htd
  have hline : ∀ t : ℝ, atParam u v t = atParam p q (s₁ + α * (t - t₁)) := by
    intro t
    have h1x : p.1 + s₁ * (q.1 - p.1) = u.1 + t₁ * (v.1 - u.1) :=
      congrArg Prod.fst (hx₁p.symm.trans hx₁u)
    have h2x : p.1 + s₂ * (q.1 - p.1) = u.1 + t₂ * (v.1 - u.1) :=
      congrArg Prod.fst (hx₂p.symm.trans hx₂u)
    have h1y : p.2 + s₁ * (q.2 - p.2) = u.2 + t₁ * (v.2 - u.2) :=
      congrArg Prod.snd (hx₁p.symm.trans hx₁u)
    have h2y : p.2 + s₂ * (q.2 - p.2) = u.2 + t₂ * (v.2 - u.2) :=
      congrArg Prod.snd (hx₂p.symm.trans hx₂u)
    have hdx : v.1 - u.1 = α * (q.1 - p.1) := by
      have : (t₂ - t₁) * (v.1 - u.1) = (s₂ - s₁) * (q.1 - p.1) := by linarith
      dsimp only [α]
      field_simp [htd]
      linarith
    have hdy : v.2 - u.2 = α * (q.2 - p.2) := by
      have : (t₂ - t₁) * (v.2 - u.2) = (s₂ - s₁) * (q.2 - p.2) := by linarith
      dsimp only [α]
      field_simp [htd]
      linarith
    unfold atParam
    ext
    · dsimp only
      calc
        u.1 + t * (v.1 - u.1)
            = (u.1 + t₁ * (v.1 - u.1)) + (t - t₁) * (v.1 - u.1) := by ring
        _ = (p.1 + s₁ * (q.1 - p.1)) + (t - t₁) * (α * (q.1 - p.1)) := by rw [← h1x, hdx]
        _ = p.1 + (s₁ + α * (t - t₁)) * (q.1 - p.1) := by ring
    · dsimp only
      calc
        u.2 + t * (v.2 - u.2)
            = (u.2 + t₁ * (v.2 - u.2)) + (t - t₁) * (v.2 - u.2) := by ring
        _ = (p.2 + s₁ * (q.2 - p.2)) + (t - t₁) * (α * (q.2 - p.2)) := by rw [← h1y, hdy]
        _ = p.2 + (s₁ + α * (t - t₁)) * (q.2 - p.2) := by ring
  set φ0 : ℝ := s₁ + α * (0 - t₁)
  set φ1 : ℝ := s₁ + α * (1 - t₁)
  set ψ0 : ℝ := t₁ + (0 - s₁) / α
  set ψ1 : ℝ := t₁ + (1 - s₁) / α
  have hφ0_eq : u = atParam p q φ0 := by simpa only [atParam_zero] using hline 0
  have hφ1_eq : v = atParam p q φ1 := by simpa only [atParam_one] using hline 1
  have hψ0_eq : atParam u v ψ0 = p := by
    have h := hline ψ0
    have harg : s₁ + α * (ψ0 - t₁) = 0 := by dsimp only [ψ0]; field_simp [hα]; ring
    rw [harg, atParam_zero] at h
    exact h
  have hψ1_eq : atParam u v ψ1 = q := by
    have h := hline ψ1
    have harg : s₁ + α * (ψ1 - t₁) = 1 := by dsimp only [ψ1]; field_simp [hα]; ring
    rw [harg, atParam_one] at h
    exact h
  have hφ0_out : φ0 ≤ 0 ∨ 1 ≤ φ0 := by
    by_contra h
    exact hu_not ⟨φ0, not_le.mp (fun h0 => h (Or.inl h0)), not_le.mp (fun h1 => h (Or.inr h1)), hφ0_eq⟩
  have hφ1_out : φ1 ≤ 0 ∨ 1 ≤ φ1 := by
    by_contra h
    exact hv_not ⟨φ1, not_le.mp (fun h0 => h (Or.inl h0)), not_le.mp (fun h1 => h (Or.inr h1)), hφ1_eq⟩
  have hψ0_out : ψ0 ≤ 0 ∨ 1 ≤ ψ0 := by
    by_contra h
    exact hp_not ⟨ψ0, not_le.mp (fun h0 => h (Or.inl h0)), not_le.mp (fun h1 => h (Or.inr h1)), hψ0_eq.symm⟩
  have hψ1_out : ψ1 ≤ 0 ∨ 1 ≤ ψ1 := by
    by_contra h
    exact hq_not ⟨ψ1, not_le.mp (fun h0 => h (Or.inl h0)), not_le.mp (fun h1 => h (Or.inr h1)), hψ1_eq.symm⟩
  have hφ0_rel : φ0 = -α * ψ0 := by
    dsimp only [φ0, ψ0]
    field_simp [hα]
    ring
  have hφ1_rel : φ1 - 1 = α * (1 - ψ1) := by
    dsimp only [φ1, ψ1]
    field_simp [hα]
    ring
  have hφ0_rel1 : φ0 - 1 = -α * ψ1 := by
    dsimp only [φ0, ψ1]
    field_simp [hα]
    ring
  have hφ1_rel0 : φ1 = α * (1 - ψ0) := by
    dsimp only [φ1, ψ0]
    field_simp [hα]
    ring
  rcases lt_or_gt_of_ne hα with hαn | hαp
  · -- α < 0
    have hφ0_gt : 0 < φ0 := by
      have : s₁ < φ0 := by dsimp only [φ0]; nlinarith
      linarith
    have hφ1_lt : φ1 < 1 := by
      have : φ1 < s₁ := by dsimp only [φ1]; nlinarith
      linarith
    have hφ0_ge1 : 1 ≤ φ0 := hφ0_out.resolve_left (not_le.mpr hφ0_gt)
    have hφ1_le0 : φ1 ≤ 0 := hφ1_out.resolve_right (not_le.mpr hφ1_lt)
    have hψ1_nonneg : 0 ≤ ψ1 := by nlinarith
    have hψ0_le1 : ψ0 ≤ 1 := by nlinarith
    have hψ1_le0 : ψ1 ≤ 0 := by
      rcases hψ1_out with h | h
      · exact h
      · exfalso
        have : φ1 - 1 ≥ 0 := by nlinarith
        linarith
    have hψ0_ge1 : 1 ≤ ψ0 := by
      rcases hψ0_out with h | h
      · exfalso
        have : φ0 ≤ 0 := by nlinarith
        linarith
      · exact h
    have hψ1_0 : ψ1 = 0 := le_antisymm hψ1_le0 hψ1_nonneg
    have hψ0_1 : ψ0 = 1 := le_antisymm hψ0_le1 hψ0_ge1
    have huq : u = q := by rw [← hψ1_eq, hψ1_0, atParam_zero]
    have hvp : v = p := by rw [← hψ0_eq, hψ0_1, atParam_one]
    exact hdiff (Or.inr ⟨huq, hvp⟩)
  · -- α > 0
    have hφ0_lt : φ0 < 1 := by
      have : φ0 < s₁ := by dsimp only [φ0]; nlinarith
      linarith
    have hφ1_gt : 0 < φ1 := by
      have : s₁ < φ1 := by dsimp only [φ1]; nlinarith
      linarith
    have hφ0_le0 : φ0 ≤ 0 := hφ0_out.resolve_right (not_le.mpr hφ0_lt)
    have hφ1_ge1 : 1 ≤ φ1 := hφ1_out.resolve_left (not_le.mpr hφ1_gt)
    have hψ0_nonneg : 0 ≤ ψ0 := by nlinarith
    have hψ1_le1 : ψ1 ≤ 1 := by nlinarith
    have hψ0_le0 : ψ0 ≤ 0 := by
      rcases hψ0_out with h | h
      · exact h
      · exfalso
        have : φ1 ≤ 0 := by nlinarith
        linarith
    have hψ1_ge1 : 1 ≤ ψ1 := by
      rcases hψ1_out with h | h
      · exfalso
        have : 1 ≤ φ0 := by nlinarith
        linarith
      · exact h
    have hψ0_0 : ψ0 = 0 := le_antisymm hψ0_le0 hψ0_nonneg
    have hψ1_1 : ψ1 = 1 := le_antisymm hψ1_le1 hψ1_ge1
    have hup : u = p := by rw [← hψ0_eq, hψ0_0, atParam_zero]
    have hvq : v = q := by rw [← hψ1_eq, hψ1_1, atParam_one]
    exact hdiff (Or.inl ⟨hup, hvq⟩)

private lemma exists_blocker_point (V : Finset Point) (hV : ∀ v ∈ V, IsEvenGridPoint v)
    (u v : Point) (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) (hnd : distSq u v ≠ 4)
    (hnoV : ∀ w ∈ V, w ∉ openSeg u v) :
    ∃ b : Point, b ∈ openSeg u v ∧ b ∉ V ∧
      ∀ p ∈ V, ∀ q ∈ V, distSq p q = 4 → b ∉ closedSeg p q := by
  let E : Finset (Point × Point) := (V ×ˢ V).filter (fun pq => distSq pq.1 pq.2 = 4)
  let badPts : Set Point :=
    (V : Set Point) ∪ ⋃ pq ∈ E, (openSeg u v ∩ closedSeg pq.1 pq.2)
  have hbad_fin : badPts.Finite := by
    apply Set.Finite.union V.finite_toSet
    refine Set.Finite.biUnion E.finite_toSet ?_
    intro pq hpq
    have hpq' := (Finset.mem_filter.mp hpq)
    have hpV : pq.1 ∈ V := (Finset.mem_product.mp hpq'.1).1
    have hqV : pq.2 ∈ V := (Finset.mem_product.mp hpq'.1).2
    have hdpq : distSq pq.1 pq.2 = 4 := hpq'.2
    have hpq_ne : pq.1 ≠ pq.2 := by
      intro hEq
      rw [hEq, distSq] at hdpq
      norm_num at hdpq
    have hdiff : ¬ ((u = pq.1 ∧ v = pq.2) ∨ (u = pq.2 ∧ v = pq.1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnd hdpq
      · exact hnd (by rw [distSq_symm]; exact hdpq)
    exact (inter_subsingleton_of_no_interior_endpoint hdiff
      (hnoV pq.1 hpV) (hnoV pq.2 hqV)
      (no_even_grid_in_dist2 pq.1 pq.2 u (hV _ hpV) (hV _ hqV) (hV _ hu) hdpq)
      (no_even_grid_in_dist2 pq.1 pq.2 v (hV _ hpV) (hV _ hqV) (hV _ hv) hdpq)).finite
  have hpre_fin : (atParam u v ⁻¹' badPts).Finite :=
    hbad_fin.preimage (atParam_inj huv).injOn
  have hIoo_inf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  have hdiff_inf : (Set.Ioo (0 : ℝ) 1 \ atParam u v ⁻¹' badPts).Infinite :=
    hIoo_inf.sdiff hpre_fin
  rcases hdiff_inf.nonempty with ⟨t, ⟨ht0, ht1⟩, ht_not⟩
  refine ⟨atParam u v t, ⟨t, ht0, ht1, rfl⟩, ?_, ?_⟩
  · intro hbV
    exact ht_not (Or.inl hbV)
  · intro p hpV q hqV hdpq hbseg
    apply ht_not
    refine Or.inr ?_
    refine Set.mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpV, hqV⟩, hdpq⟩, ?_⟩
    exact ⟨⟨t, ht0, ht1, rfl⟩, hbseg⟩

private lemma exists_blocker_set (V : Finset Point) (hV : ∀ v ∈ V, IsEvenGridPoint v) :
    ∃ B : Finset Point,
      Disjoint V B ∧
      B.card ≤ V.card ^ 2 ∧
      (∀ p ∈ V, ∀ q ∈ V, distSq p q = 4 → ∀ b ∈ B, b ∉ closedSeg p q) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → distSq u v ≠ 4 → ∃ w ∈ V ∪ B, w ∈ openSeg u v) := by
  classical
  let badPairs : Finset (Point × Point) :=
    (V ×ˢ V).filter (fun uv => uv.1 ≠ uv.2 ∧ distSq uv.1 uv.2 ≠ 4 ∧ ∀ w ∈ V, w ∉ openSeg uv.1 uv.2)
  have hchoose : ∀ uv : Point × Point, uv ∈ badPairs →
      ∃ b : Point, b ∈ openSeg uv.1 uv.2 ∧ b ∉ V ∧
        ∀ p ∈ V, ∀ q ∈ V, distSq p q = 4 → b ∉ closedSeg p q := by
    intro uv huv
    rcases Finset.mem_filter.mp huv with ⟨hprod, hne, hnd, hnoV⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
    exact exists_blocker_point V hV uv.1 uv.2 hu hv hne hnd hnoV
  let pick : Point × Point → Point := fun uv =>
    if h : uv ∈ badPairs then Classical.choose (hchoose uv h) else (0, 0)
  let B : Finset Point := badPairs.image pick
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxV hxB
    rcases Finset.mem_image.mp hxB with ⟨uv, huv, rfl⟩
    simp only [pick, dif_pos huv] at hxV
    exact (Classical.choose_spec (hchoose uv huv)).2.1 hxV
  · calc
      B.card ≤ badPairs.card := Finset.card_image_le
      _ ≤ (V ×ˢ V).card := Finset.card_filter_le _ _
      _ = V.card ^ 2 := by rw [Finset.card_product, sq]
  · intro p hpV q hqV hdpq b hbB
    rcases Finset.mem_image.mp hbB with ⟨uv, huv, rfl⟩
    simp only [pick, dif_pos huv]
    exact (Classical.choose_spec (hchoose uv huv)).2.2 p hpV q hqV hdpq
  · intro u huV v hvV huv hnd
    by_cases hhasV : ∃ w ∈ V, w ∈ openSeg u v
    · rcases hhasV with ⟨w, hwV, hwseg⟩
      exact ⟨w, Finset.mem_union_left B hwV, hwseg⟩
    · have hnoV : ∀ w ∈ V, w ∉ openSeg u v := fun w hwV hwseg => hhasV ⟨w, hwV, hwseg⟩
      have hmem : (u, v) ∈ badPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huV, hvV⟩, huv, hnd, hnoV⟩
      refine ⟨pick (u, v), Finset.mem_union_right V (Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩), ?_⟩
      simp only [pick, dif_pos hmem]
      exact (Classical.choose_spec (hchoose (u, v) hmem)).1

end GeometricDegreeReduction

open GeometricDegreeReduction

theorem OMA.solution : type_of% @OMA.S_mo_228441.main := by
  classical
  refine ⟨no_even_grid_in_dist2, ?_⟩
  intro V hV
  rcases exists_blocker_set V hV with ⟨B, hdisj, hcard, hBavoid, hBblock⟩
  refine ⟨B, hdisj, hcard, hBavoid, hBblock, ?_⟩
  constructor
  · rintro ⟨M, hMedge, hMdeg, hMdisj⟩
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro e heM
      rcases hMedge e heM with ⟨u, v, huV, hvV, hdist, rfl⟩
      have huv : u ≠ v := by
        intro hEq; rw [hEq, distSq] at hdist; norm_num at hdist
      exact ⟨u, v, Finset.mem_union_left B huV, Finset.mem_union_left B hvV, huv, rfl⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hwV | hwB
      · dsimp only
        rw [if_pos hwV]
        exact hMdeg w hwV
      · have hw_notV : w ∉ V := Finset.disjoint_right.mp hdisj hwB
        dsimp only
        rw [if_neg hw_notV, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e heM hw_in
        rcases hMedge e heM with ⟨u, v, huV, hvV, _, rfl⟩
        rcases Sym2.mem_iff.mp hw_in with rfl | rfl
        · exact hw_notV huV
        · exact hw_notV hvV
    · intro e heM u v heq w hw
      rcases hMedge e heM with ⟨u', v', hu'V, hv'V, hdist, heq'⟩
      have hpair := Sym2.eq_iff.mp (heq.symm.trans heq')
      have hdist_uv : distSq u v = 4 := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdist
        · rw [distSq_symm]; exact hdist
      have huV : u ∈ V := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hvV : v ∈ V := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rcases Finset.mem_union.mp hw with hwV | hwB
      · exact no_even_grid_in_dist2 u v w (hV u huV) (hV v hvV) (hV w hwV) hdist_uv
      · intro hwopen
        rcases hwopen with ⟨t, ht0, ht1, rfl⟩
        exact hBavoid u huV v hvV hdist_uv _ hwB ⟨t, ht0.le, ht1.le, rfl⟩
    · intro e₁ he₁ e₂ he₂ hne u₁ v₁ u₂ v₂ heq₁ heq₂ x hx₁ hx₂
      exfalso
      exact Set.disjoint_left.mp (hMdisj e₁ he₁ e₂ he₂ hne u₁ v₁ u₂ v₂ heq₁ heq₂) hx₁ hx₂
  · rintro ⟨H, hHedge, hHdeg, hHnoInt, hHnc⟩
    have hH_in_V : ∀ e ∈ H, ∃ u v : Point, u ∈ V ∧ v ∈ V ∧ u ≠ v ∧ e = s(u, v) := by
      intro e heH
      rcases hHedge e heH with ⟨u, v, huW, hvW, huv, rfl⟩
      have huV : u ∈ V := by
        by_contra hu_notV
        have hdeg0 : (H.filter (fun e' => u ∈ e')).card = 0 := by
          simpa [if_neg hu_notV] using hHdeg u huW
        have hpos : 0 < (H.filter (fun e' => u ∈ e')).card :=
          Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨heH, Sym2.mem_mk_left u v⟩⟩
        omega
      have hvV : v ∈ V := by
        by_contra hv_notV
        have hdeg0 : (H.filter (fun e' => v ∈ e')).card = 0 := by
          simpa [if_neg hv_notV] using hHdeg v hvW
        have hpos : 0 < (H.filter (fun e' => v ∈ e')).card :=
          Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨heH, Sym2.mem_mk_right u v⟩⟩
        omega
      exact ⟨u, v, huV, hvV, huv, rfl⟩
    refine ⟨H, ?_, ?_, ?_⟩
    · intro e heH
      rcases hH_in_V e heH with ⟨u, v, huV, hvV, huv, rfl⟩
      have hdist : distSq u v = 4 := by
        by_contra hnd
        rcases hBblock u huV v hvV huv hnd with ⟨w, hwW, hwopen⟩
        exact hHnoInt s(u, v) heH u v rfl w hwW hwopen
      exact ⟨u, v, huV, hvV, hdist, rfl⟩
    · intro v hvV
      simpa [if_pos hvV] using hHdeg v (Finset.mem_union_left B hvV)
    · intro e₁ he₁ e₂ he₂ hne u₁ v₁ u₂ v₂ heq₁ heq₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hnc := hHnc e₁ he₁ e₂ he₂ hne u₁ v₁ u₂ v₂ heq₁ heq₂ x hx₁ hx₂
      have hx_in_e₁ : x ∈ e₁ := by
        rw [heq₁]
        rcases hnc.1 with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      have hx_in_e₂ : x ∈ e₂ := by
        rw [heq₂]
        rcases hnc.2 with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      have hxV : x ∈ V := by
        rcases hH_in_V e₁ he₁ with ⟨a, b, haV, hbV, _, heq⟩
        rw [heq] at hx_in_e₁
        rcases Sym2.mem_iff.mp hx_in_e₁ with rfl | rfl <;> assumption
      have hdeg1 : (H.filter (fun e => x ∈ e)).card = 1 := by
        simpa [if_pos hxV] using hHdeg x (Finset.mem_union_left B hxV)
      have htwo : 2 ≤ (H.filter (fun e => x ∈ e)).card := by
        have hsub : ({e₁, e₂} : Finset (Sym2 Point)) ⊆ H.filter (fun e => x ∈ e) := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact Finset.mem_filter.mpr ⟨he₁, hx_in_e₁⟩
          · rw [Finset.mem_singleton.mp he']
            exact Finset.mem_filter.mpr ⟨he₂, hx_in_e₂⟩
        calc
          2 = ({e₁, e₂} : Finset (Sym2 Point)).card := (Finset.card_pair hne).symm
          _ ≤ (H.filter (fun e => x ∈ e)).card := Finset.card_le_card hsub
      omega
