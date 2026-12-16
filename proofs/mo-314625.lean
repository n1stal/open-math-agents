import OMAStatements.S_mo_314625

namespace OMA.P_mo_314625

open OMA.S_mo_314625 MeasureTheory Set TopologicalSpace Filter

variable {X S I : Type} [MeasurableSpace X] [TopologicalSpace S] [T2Space S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  {m : Measure X} {μ : Measure S} [IsProbabilityMeasure m] [IsProbabilityMeasure μ]
  [m.IsComplete] [μ.IsComplete] [μ.InnerRegular]
  {f : I → X → ℝ} {g : I → C(S, ℝ)}

private lemma criterion : Spatial m μ f g ↔ Criterion m μ f g := by
  constructor
  · rintro ⟨D, F, h, hi⟩
    refine ⟨D, F, h, fun N hN hn => ?_, fun E hE he hp => ?_⟩
    · exact (hi N hN (measurableSet_of_null hn)).2.trans hn
    · obtain ⟨hm, heq⟩ := hi E hE he
      rw [← heq] at hp
      exact hm.exists_lt_isCompact hp
  rintro ⟨D, F, h, hn, hk⟩
  refine ⟨D, F, h, fun E hE he => ?_⟩
  obtain ⟨_, hd, inj, hf, law, _⟩ := h
  let B := toMeasurable μ (F '' E)ᶜ
  have hb : MeasurableSet B := measurableSet_toMeasurable _ _
  have sub : (F '' E)ᶜ ⊆ B := subset_toMeasurable _ _
  have hz : m (E ∩ F ⁻¹' B) = 0 := by
    by_contra hpos
    obtain ⟨K, hK, hc, hp⟩ := hk (E ∩ F ⁻¹' B) (inter_subset_left.trans hE)
      (he.inter (hf hb)) (pos_of_ne_zero hpos)
    have kb : K ⊆ B := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hK hy
      exact hx.2
    have ke : K ⊆ F '' E := hK.trans (image_mono inter_subset_left)
    have hsub : (F '' E)ᶜ ⊆ B \ K := fun y hy => ⟨sub hy, fun hyK => hy (ke hyK)⟩
    have hle : μ B ≤ μ (B \ K) := by
      rw [measure_toMeasurable]
      exact measure_mono hsub
    have hadd : μ (B \ K) + μ K = μ B := by
      rw [← measure_union disjoint_sdiff_self_left hc.isClosed.measurableSet,
        diff_union_of_subset kb]
    have htop : μ (B \ K) ≠ ⊤ := measure_ne_top μ _
    have hK0 : μ K = 0 := by
      by_contra hK
      have hlt : μ (B \ K) < μ (B \ K) + μ K := ENNReal.lt_add_right htop hK
      rw [hadd] at hlt
      exact not_le_of_gt hlt hle
    exact hp.ne' hK0
  have hn' := hn (E ∩ F ⁻¹' B) (inter_subset_left.trans hE) hz
  have decomp : F '' E = Bᶜ ∪ F '' (E ∩ F ⁻¹' B) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxb : F x ∈ B
      · exact Or.inr ⟨x, ⟨hx, hxb⟩, rfl⟩
      · exact Or.inl hxb
    · rintro (hy | ⟨x, hx, rfl⟩)
      · by_contra hye
        exact hy (sub hye)
      · exact ⟨x, hx.1, rfl⟩
  have hm : MeasurableSet (F '' E) := by
    rw [decomp]
    exact hb.compl.union (measurableSet_of_null hn')
  refine ⟨hm, (law _ hm).symm.trans (measure_congr ?_)⟩
  filter_upwards [hd] with x hx
  apply propext
  change F x ∈ F '' E ↔ x ∈ E
  constructor
  · rintro ⟨y, hy, heq⟩
    have hyx : y = x := inj (hE hy) hx heq
    simpa only [hyx] using hy
  · intro hxe
    exact ⟨x, hxe, rfl⟩

private lemma count_clopens (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] : Countable (Clopens Y) := by
  classical
  have cover (s : Clopens Y) : ∃ t : Finset (countableBasis Y),
      s.1 = (SetLike.coe t).sUnion :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _
      (isBasis_countableBasis Y) s.1 s.2.1.isCompact s.2.2
  choose T hT using cover
  have hi : Function.Injective T := by
    intro s t h
    ext1
    change s.carrier = t.carrier
    rw [hT s, hT t, h]
  exact hi.countable

private lemma count_compact (u : C(S, ℝ)) (K : Set S) (hk : IsCompact K)
    (hi : InjOn u K) (U : ℝ → Clopens S)
    (lo : ∀ s r, u s < r → s ∈ U r)
    (up : ∀ s r, r < u s → s ∉ U r) : K.Countable := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let v : K → ℝ := fun x => u x
  have hv : Continuous v := u.continuous.comp continuous_subtype_val
  have hv' : Function.Injective v := fun x y h => Subtype.ext (hi x.2 y.2 h)
  letI : SecondCountableTopology K :=
    (hv.isClosedEmbedding hv').isEmbedding.secondCountableTopology
  letI : Countable (Clopens K) := count_clopens K
  let W : K → Clopens K := fun x =>
    ⟨Subtype.val ⁻¹' (U (v x) : Set S), (U (v x)).2.preimage continuous_subtype_val⟩
  let code := fun x : K => (W x, decide (x ∈ W x))
  have contra (x y : K) (h : code x = code y) (hlt : v x < v y) : False := by
    have he : W x = W y := congrArg Prod.fst h
    have hx : x ∈ W x := by rw [he]; exact lo x (v y) hlt
    have hy : y ∉ W y := by rw [← he]; exact up y (v x) hlt
    have hb : decide (x ∈ W x) = decide (y ∈ W y) := congrArg Prod.snd h
    simp [hx, hy] at hb
  have hinj : Function.Injective code := by
    intro x y he
    exact hv' (le_antisymm (le_of_not_gt (contra y x he.symm))
      (le_of_not_gt (contra x y he)))
  exact Set.countable_coe_iff.mp hinj.countable

private lemma obstruction [NullSingletonClass m] [μ.IsOpenPosMeasure]
    (i : I) (hi : Function.Injective (f i))
    (cuts : ∀ r : ℝ, ∃ (j : I) (U : Clopens S),
      (∀ᵐ x ∂m, f j x = 1 ↔ f i x < r) ∧ (∀ s, g j s = 1 ↔ s ∈ U)) :
    ¬ Spatial m μ f g := by
  classical
  intro iso
  obtain ⟨D, F, h, _, pos⟩ := criterion.mp iso
  obtain ⟨hd, hd', _, _, law, rep⟩ := h
  choose j U hj hu using cuts
  have transfer (r : ℝ) : ∀ᵐ x ∂m, F x ∈ U r ↔ g i (F x) < r := by
    filter_upwards [rep i, rep (j r), hj r] with x hx hy hz
    rw [← hu r, hy, hx, hz]
  have avoid (B : Set S) (ho : IsOpen B) (ha : ∀ᵐ x ∂m, F x ∉ B) : B = ∅ := by
    apply (ho.measure_zero_iff_eq_empty (μ := μ)).mp
    rw [← law B ho.measurableSet]
    simpa only [not_not, Set.preimage] using ae_iff.mp ha
  have lo (s : S) (r : ℝ) (hlt : g i s < r) : s ∈ U r := by
    by_contra hn
    have H := avoid ({t | g i t < r} ∩ (U r : Set S)ᶜ)
      ((isOpen_lt (g i).continuous continuous_const).inter (U r).2.1.isOpen_compl) (by
        filter_upwards [transfer r] with x hx
        exact fun h => h.2 (hx.mpr h.1))
    exact Set.nonempty_iff_ne_empty.mp
      (show ({t | g i t < r} ∩ (U r : Set S)ᶜ).Nonempty from ⟨s, hlt, hn⟩) H
  have up (s : S) (r : ℝ) (hlt : r < g i s) : s ∉ U r := by
    intro hs
    have H := avoid ({t | r < g i t} ∩ (U r : Set S))
      ((isOpen_lt continuous_const (g i).continuous).inter (U r).2.2) (by
        filter_upwards [transfer r] with x hx
        exact fun h => (not_lt_of_gt h.1) (hx.mp h.2))
    exact Set.nonempty_iff_ne_empty.mp
      (show ({t | r < g i t} ∩ (U r : Set S)).Nonempty from ⟨s, hlt, hs⟩) H
  let E := D ∩ {x | g i (F x) = f i x}
  have he : MeasurableSet E := by
    refine hd.inter ?_
    have hh := (measurableSet_of_null (ae_iff.mp (rep i))).compl
    change MeasurableSet {x | ¬¬ g i (F x) = f i x} at hh
    simpa only [not_not] using hh
  have eae : ∀ᵐ x ∂m, x ∈ E := hd'.and (rep i)
  have heq : m E = 1 := (prob_compl_eq_zero_iff he).mp (ae_iff.mp eae)
  obtain ⟨K, hK, hc, hp⟩ := pos E inter_subset_left he (by rw [heq]; norm_num)
  have hinj : InjOn (g i) K := by
    intro s hs t ht heq'
    obtain ⟨x, hx, rfl⟩ := hK hs
    obtain ⟨y, hy, rfl⟩ := hK ht
    have ex : g i (F x) = f i x := hx.2
    have ey : g i (F y) = f i y := hy.2
    exact congrArg F (hi (ex.symm.trans (heq'.trans ey)))
  have count := count_compact (g i) K hc hinj U lo up
  have cn := ((count.image (g i)).preimage hi).measure_zero m
  have sub : ∀ᵐ x ∂m, x ∉ F ⁻¹' K := by
    have out : ∀ᵐ x ∂m, x ∉ (f i) ⁻¹' ((g i) '' K) := by
      rw [ae_iff]
      simpa only [not_not, Set.preimage, Set.mem_setOf_eq] using cn
    filter_upwards [out, rep i] with x hx hxi
    exact fun hxf => hx ⟨F x, hxf, hxi⟩
  apply hp.ne'
  rw [← law K hc.isClosed.measurableSet]
  simpa only [not_not, Set.preimage, Set.mem_setOf_eq] using ae_iff.mp sub

end OMA.P_mo_314625

theorem OMA.solution : type_of% @OMA.S_mo_314625.main := by
  intro X S I _ _ _ _ _ _ m μ _ _ _ _ _ f g
  refine ⟨OMA.P_mo_314625.criterion, ?_⟩
  intro _ _ i hi cuts
  exact OMA.P_mo_314625.obstruction i hi cuts
