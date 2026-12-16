import OMAStatements.S_mo_164362

open OMA.S_mo_164362

namespace PlaneDuality

private lemma startPt (e : Edge) : atParam e 0 = e.1 := by simp [atParam]
private lemma endPt (e : Edge) : atParam e 1 = e.2 := by
  apply Prod.ext <;> simp only [atParam] <;> ring

private lemma affineEval (l : Coeff) (e : Edge) (t : ℝ) :
    side l (atParam e t) = side l e.1 - t * (side l e.1 - side l e.2) := by
  simp only [side, atParam]
  ring

private lemma hitTest (e : Edge) (l : Coeff) : l ∈ wedge e ↔ hits l e := by
  change side l e.1 * side l e.2 ≤ 0 ↔ _
  constructor
  · intro h
    have hc : ContinuousOn (fun t => side l (atParam e t)) (Set.Icc (0 : ℝ) 1) := by
      unfold side atParam
      fun_prop
    rcases mul_nonpos_iff.mp h with h | h
    · exact intermediate_value_Icc' zero_le_one hc
        (show (0 : ℝ) ∈ Set.Icc (side l (atParam e 1)) (side l (atParam e 0)) by
          rw [startPt, endPt]; exact ⟨h.2, h.1⟩)
    · exact intermediate_value_Icc zero_le_one hc
        (show (0 : ℝ) ∈ Set.Icc (side l (atParam e 0)) (side l (atParam e 1)) by
          rw [startPt, endPt]; exact h)
  · rintro ⟨t, ht, h⟩
    rw [affineEval] at h
    by_contra! hpos
    rcases mul_pos_iff.mp hpos with h' | h'
    · rcases lt_or_eq_of_le ht.1 with ht' | ht'
      · nlinarith [mul_pos ht' h'.2,
          mul_nonneg (sub_nonneg.mpr ht.2) h'.1.le]
      · rw [← ht', zero_mul, sub_zero] at h
        exact h'.1.ne' h
    · rcases lt_or_eq_of_le ht.1 with ht' | ht'
      · nlinarith [mul_neg_of_pos_of_neg ht' h'.2,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h'.1.le]
      · rw [← ht', zero_mul, sub_zero] at h
        exact h'.1.ne h

private lemma coords (l : Coeff) (hl : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (p q : Point)
    (hs : side l p = side l q) (ha : along l p = along l q) : p = q := by
  have hn : l.1 ^ 2 + l.2.1 ^ 2 ≠ 0 := by
    rcases hl with h | h <;> positivity
  unfold side at hs
  unfold along at ha
  apply Prod.ext
  · apply mul_left_cancel₀ hn
    linear_combination l.1 * hs - l.2.1 * ha
  · apply mul_left_cancel₀ hn
    linear_combination l.2.1 * hs + l.1 * ha

private lemma recover (e : Edge) (he : e.1 ≠ e.2) (p : Point) :
    dual p ⊆ wedge e ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, atParam e t = p := by
  constructor
  · intro h
    let a := e.2.1 - e.1.1
    let b := e.2.2 - e.1.2
    let l : Coeff := (a, b, -(a * p.1 + b * p.2))
    let m : Coeff := (-b, a, -(-b * p.1 + a * p.2))
    have hl : side l p = 0 := by simp [l, side]
    have hm : side m p = 0 := by simp [m, side]
    obtain ⟨t, ht, hx⟩ := (hitTest e l).mp (h (show l ∈ dual p from hl))
    obtain ⟨u, _, hy⟩ := (hitTest e m).mp (h (show m ∈ dual p from hm))
    have hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
      change a ≠ 0 ∨ b ≠ 0
      by_contra! hz
      exact he (Prod.ext (sub_eq_zero.mp hz.1).symm (sub_eq_zero.mp hz.2).symm)
    refine ⟨t, ht, coords l hn _ _ (hx.trans hl.symm) ?_⟩
    simp only [m, side, atParam, a, b] at hy
    simp only [l, along, atParam, a, b]
    linear_combination hy
  · rintro ⟨t, ht, rfl⟩ l hl
    exact (hitTest e l).mpr ⟨t, ht, hl⟩

private lemma inside (e : Edge) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : atParam e t ≠ e.1 ∧ atParam e t ≠ e.2) : t ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · apply lt_of_le_of_ne ht.1
    intro hz
    exact h.1 (by rw [← hz, startPt])
  · apply lt_of_le_of_ne ht.2
    intro hz
    exact h.2 (by rw [hz, endPt])

private lemma sideCont (p : Point) (C : Set Coeff) :
    ContinuousOn (fun l => side l p) C := by
  unfold side
  fun_prop

variable {C : Set Coeff} {e f : Edge} {l m : Coeff}

private def avoids (C : Set Coeff) (e : Edge) : Prop :=
  ∀ k ∈ C, side k e.1 ≠ 0 ∧ side k e.2 ≠ 0

private lemma stays (hc : IsPreconnected C) (he : avoids C e)
    (hl : l ∈ C) (hm : m ∈ C) (h : hits l e) : hits m e := by
  apply (hitTest e m).mp
  change side m e.1 * side m e.2 ≤ 0
  by_contra! hpos
  have hn : side l e.1 * side l e.2 ≤ 0 := (hitTest e l).mpr h
  obtain ⟨k, hk, hz⟩ := hc.intermediate_value hl hm
    ((sideCont e.1 C).mul (sideCont e.2 C))
    (show (0 : ℝ) ∈ Set.Icc (side l e.1 * side l e.2) (side m e.1 * side m e.2)
      from ⟨hn, hpos.le⟩)
  exact mul_ne_zero (he k hk).1 (he k hk).2 hz

private noncomputable def param (e : Edge) (l : Coeff) : ℝ :=
  side l e.1 / (side l e.1 - side l e.2)

private noncomputable def position (e : Edge) (l : Coeff) : ℝ :=
  along l (atParam e (param e l))

private lemma denom (he : avoids C e) (hl : l ∈ C) (h : hits l e) :
    side l e.1 - side l e.2 ≠ 0 := by
  obtain ⟨t, _, ht⟩ := h
  intro hz
  rw [affineEval, hz, mul_zero, sub_zero] at ht
  exact (he l hl).1 ht

private lemma uniqueParam (he : avoids C e) (hl : l ∈ C)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : side l (atParam e t) = 0) :
    t = param e l := by
  apply (eq_div_iff (denom he hl ⟨t, ht, hz⟩)).mpr
  rw [affineEval] at hz
  exact (sub_eq_zero.mp hz).symm

private lemma crossing (he : avoids C e) (hl : l ∈ C) (h : hits l e) :
    param e l ∈ Set.Ioo (0 : ℝ) 1 ∧ side l (atParam e (param e l)) = 0 := by
  obtain ⟨t, ht, hz⟩ := h
  rw [← uniqueParam he hl t ht hz]
  refine ⟨inside e t ht ⟨?_, ?_⟩, hz⟩
  · intro hx
    rw [hx] at hz
    exact (he l hl).1 hz
  · intro hx
    rw [hx] at hz
    exact (he l hl).2 hz

private lemma positionCont (he : avoids C e) (h : ∀ k ∈ C, hits k e) :
    ContinuousOn (position e) C := by
  have hp : ContinuousOn (param e) C :=
    (sideCont e.1 C).div ((sideCont e.1 C).sub (sideCont e.2 C))
      (fun k hk => denom he hk (h k hk))
  have hx : ContinuousOn (fun k => e.1.1 + param e k * (e.2.1 - e.1.1)) C :=
    continuousOn_const.add (hp.mul continuousOn_const)
  have hy : ContinuousOn (fun k => e.1.2 + param e k * (e.2.2 - e.1.2)) C :=
    continuousOn_const.add (hp.mul continuousOn_const)
  have ha : ContinuousOn (fun k : Coeff => -k.2.1) C := by fun_prop
  have hb : ContinuousOn (fun k : Coeff => k.1) C := by fun_prop
  exact (ha.mul hx).add (hb.mul hy)

private lemma orderStays (hc : IsPreconnected C) (hn : ∀ k ∈ C, k.1 ≠ 0 ∨ k.2.1 ≠ 0)
    (he : avoids C e) (hf : avoids C f)
    (hd : e = f ∨ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      atParam e t ≠ atParam f u)
    (hl : l ∈ C) (hm : m ∈ C) (h : beforeOn l e f) : beforeOn m e f := by
  obtain ⟨t, ht, u, hu, hx, hy, hlt⟩ := h
  have hitE : ∀ k ∈ C, hits k e := fun _ hk => stays hc he hl hk ⟨t, ht, hx⟩
  have hitF : ∀ k ∈ C, hits k f := fun _ hk => stays hc hf hl hk ⟨u, hu, hy⟩
  rw [uniqueParam he hl t ht hx, uniqueParam hf hl u hu hy] at hlt
  change position e l < position f l at hlt
  rcases hd with rfl | hd
  · exact (lt_irrefl _ hlt).elim
  obtain ⟨ha, ha'⟩ := crossing he hm (hitE m hm)
  obtain ⟨hb, hb'⟩ := crossing hf hm (hitF m hm)
  refine ⟨param e m, ⟨ha.1.le, ha.2.le⟩, param f m, ⟨hb.1.le, hb.2.le⟩, ha', hb', ?_⟩
  change position e m < position f m
  by_contra! hrev
  obtain ⟨k, hk, heq⟩ := hc.intermediate_value₂ hl hm (positionCont he hitE)
    (positionCont hf hitF) hlt.le hrev
  obtain ⟨ha₀, ha₁⟩ := crossing he hk (hitE k hk)
  obtain ⟨hb₀, hb₁⟩ := crossing hf hk (hitF k hk)
  exact hd _ ha₀ _ hb₀ (coords k (hn k hk) _ _ (ha₁.trans hb₁.symm) heq)

end PlaneDuality

open PlaneDuality

theorem OMA.solution : type_of% @OMA.S_mo_164362.main := by
  refine ⟨hitTest, recover, ?_, ?_⟩
  · intro e v _ h
    have hmem : ((0, 0, 1) : Coeff) ∈ atInfinity v := by simp [atInfinity]
    have hw := h hmem
    norm_num [wedge, side] at hw
  · intro n E hE hd
    constructor
    · intro p hp i j hi hj
      obtain ⟨t, ht, hx⟩ := (recover _ (hE i) p).mp hi
      obtain ⟨u, hu, hy⟩ := (recover _ (hE j) p).mp hj
      by_contra hij
      exact hd i j hij t (inside _ t ht (by rw [hx]; exact hp i))
        u (inside _ u hu (by rw [hy]; exact hp j)) (hx.trans hy.symm)
    · intro C hc hn hv l hl m hm
      have ha : ∀ i, avoids C (E i) := fun i k hk => hv k hk i
      constructor
      · intro i
        exact ⟨stays hc (ha i) hl hm, stays hc (ha i) hm hl⟩
      · intro i j
        have hpair : E i = E j ∨ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
            atParam (E i) t ≠ atParam (E j) u := by
          by_cases hij : i = j
          · exact Or.inl (congrArg E hij)
          · exact Or.inr (hd i j hij)
        exact ⟨orderStays hc hn (ha i) (ha j) hpair hl hm,
          orderStays hc hn (ha i) (ha j) hpair hm hl⟩
