import OMAStatements.S_mo_435410
import Mathlib

namespace OMA.P_mo_435410

open Set Filter Topology
open scoped Manifold ContDiff Classical

abbrev E2 := Fin 2 → ℝ
noncomputable abbrev I2 : ModelWithCorners ℝ E2 E2 := modelWithCornersSelf ℝ E2

/-- Sign `(-1)^k` as a real number, avoiding `zpow` coercion friction. -/
def signInt (k : ℤ) : ℝ := if Even k then 1 else -1

lemma signInt_zero : signInt 0 = 1 := by simp [signInt]

lemma signInt_one : signInt 1 = -1 := by simp [signInt]

lemma signInt_neg (k : ℤ) : signInt (-k) = signInt k := by
  simp [signInt, even_neg]

lemma signInt_add (a b : ℤ) : signInt (a + b) = signInt a * signInt b := by
  simp only [signInt, Int.even_add]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

lemma signInt_mul_self (k : ℤ) : signInt k * signInt k = 1 := by
  unfold signInt; split_ifs <;> norm_num

lemma signInt_ne_zero (k : ℤ) : signInt k ≠ 0 := by
  unfold signInt; split_ifs <;> norm_num

lemma int_eq_zero_of_abs_lt_one {k : ℤ} (h : |(k : ℝ)| < 1) : k = 0 := by
  rw [abs_lt] at h
  have h1 : (-1 : ℤ) < k := by exact_mod_cast h.1
  have h2 : k < (1 : ℤ) := by exact_mod_cast h.2
  omega

/-- Equivalence relation `(x, y) ~ (x + k, (-1)^k y)` defining the open Möbius strip. -/
def mobiusRel (a b : ℝ × ℝ) : Prop :=
  ∃ k : ℤ, b.1 = a.1 + (k : ℝ) ∧ b.2 = signInt k * a.2

def mobiusSetoid : Setoid (ℝ × ℝ) where
  r := mobiusRel
  iseqv := {
    refl := fun a => ⟨0, by simp [signInt_zero]⟩
    symm := by
      rintro a b ⟨k, h1, h2⟩
      refine ⟨-k, ?_, ?_⟩
      · push_cast; linarith
      · rw [signInt_neg, h2, ← mul_assoc, signInt_mul_self, one_mul]
    trans := by
      rintro a b c ⟨k, hk1, hk2⟩ ⟨m, hm1, hm2⟩
      refine ⟨k + m, ?_, ?_⟩
      · push_cast; linarith
      · rw [hm2, hk2, ← mul_assoc, mul_comm (signInt m), signInt_add]
  }

/-- The open Möbius strip `(ℝ × ℝ) / ((x, y) ~ (x + k, (-1)^k y))`. -/
abbrev Mobius : Type := Quotient mobiusSetoid

def mkM (p : ℝ × ℝ) : Mobius := Quotient.mk mobiusSetoid p

lemma mkM_eq_iff {a b : ℝ × ℝ} : mkM a = mkM b ↔ mobiusRel a b :=
  Quotient.eq (r := mobiusSetoid)

lemma mkM_shift (x y : ℝ) (k : ℤ) :
    mkM (x + (k : ℝ), signInt k * y) = mkM (x, y) :=
  (mkM_eq_iff.mpr ⟨k, rfl, rfl⟩).symm

instance instMonoidMobius : Monoid Mobius where
  mul := Quotient.lift₂ (fun a b => mkM (a.1 + b.1, a.2 * b.2)) (by
    rintro a₁ b₁ a₂ b₂ ⟨k, hk1, hk2⟩ ⟨m, hm1, hm2⟩
    apply Quotient.sound
    refine ⟨k + m, ?_, ?_⟩
    · push_cast; linarith
    · rw [hk2, hm2, signInt_add]; ring)
  one := mkM (0, 1)
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => by
    show mkM ((x.1 + y.1) + z.1, (x.2 * y.2) * z.2) = mkM (x.1 + (y.1 + z.1), x.2 * (y.2 * z.2))
    rw [add_assoc, mul_assoc]
  one_mul := fun a => Quotient.inductionOn a fun x => by
    change mkM (0 + x.1, 1 * x.2) = mkM x
    simp
  mul_one := fun a => Quotient.inductionOn a fun x => by
    change mkM (x.1 + 0, x.2 * 1) = mkM x
    simp

lemma mkM_mul (a b : ℝ × ℝ) : mkM a * mkM b = mkM (a.1 + b.1, a.2 * b.2) := rfl

instance instTopMobius : TopologicalSpace Mobius := instTopologicalSpaceQuotient

lemma continuous_mkM : Continuous mkM := continuous_quot_mk

/-- The deck transformation `(x, y) ↦ (x + k, (-1)^k y)` is a homeomorphism of `ℝ × ℝ`. -/
def deckHomeo (k : ℤ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 + (k : ℝ), signInt k * p.2)
  invFun p := (p.1 - (k : ℝ), signInt k * p.2)
  left_inv p := by
    ext
    · simp
    · simp [← mul_assoc, signInt_mul_self]
  right_inv p := by
    ext
    · simp
    · simp [← mul_assoc, signInt_mul_self]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma isOpenMap_mkM : IsOpenMap mkM := by
  intro U hU
  change IsOpen (mkM ⁻¹' (mkM '' U))
  have hpre : mkM ⁻¹' (mkM '' U) = ⋃ k : ℤ, deckHomeo k '' U := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨a, ha, hab⟩
      rcases mkM_eq_iff.mp hab with ⟨k, h1, h2⟩
      refine ⟨k, a, ha, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨k, a, ha, rfl⟩
      exact ⟨a, ha, (mkM_shift a.1 a.2 k).symm⟩
  rw [hpre]
  exact isOpen_iUnion fun k => (deckHomeo k).isOpenMap U hU

instance instConnectedMobius : ConnectedSpace Mobius where
  isPreconnected_univ := by
    have h : (Set.univ : Set Mobius) = mkM '' Set.univ := by
      ext p; simp only [mem_univ, mem_image, true_and, true_iff]
      exact Quotient.exists_rep p
    rw [h]
    exact isPreconnected_univ.image mkM continuous_mkM.continuousOn
  toNonempty := ⟨mkM (0, 0)⟩

instance instSecondCountableMobius : SecondCountableTopology Mobius := by
  obtain ⟨B, hBcount, hBne, hBbasis⟩ :=
    TopologicalSpace.exists_countable_basis (ℝ × ℝ)
  refine ⟨⟨(fun U => mkM '' U) '' B, hBcount.image _, ?_⟩⟩
  refine TopologicalSpace.IsTopologicalBasis.eq_generateFrom ?_
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, hU, rfl⟩
    exact isOpenMap_mkM U (hBbasis.isOpen hU)
  · intro p V hp hV
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    have ha : a ∈ mkM ⁻¹' V := hp
    have hpreV : IsOpen (mkM ⁻¹' V) := hV.preimage continuous_mkM
    obtain ⟨U, hUB, haU, hUV⟩ := hBbasis.exists_subset_of_mem_open ha hpreV
    exact ⟨mkM '' U, ⟨U, hUB, rfl⟩, ⟨a, haU, rfl⟩, image_subset_iff.mpr hUV⟩

instance instT2Mobius : T2Space Mobius := by
  constructor
  intro p q hpq
  obtain ⟨a, ha_eq⟩ := Quotient.exists_rep p
  obtain ⟨b, hb_eq⟩ := Quotient.exists_rep q
  subst ha_eq; subst hb_eq
  change mkM a ≠ mkM b at hpq
  let k : ℤ := round (b.1 - a.1)
  let a' : ℝ × ℝ := (a.1 + (k : ℝ), signInt k * a.2)
  have ha'_eq : mkM a' = mkM a := mkM_shift a.1 a.2 k
  have hab_dist : |b.1 - a'.1| ≤ 1 / 2 := by
    change |b.1 - (a.1 + (round (b.1 - a.1) : ℝ))| ≤ 1 / 2
    have h1 := abs_sub_round (b.1 - a.1)
    have h2 : b.1 - (a.1 + (round (b.1 - a.1) : ℝ)) = (b.1 - a.1) - (round (b.1 - a.1) : ℝ) := by ring
    rw [h2]; exact h1
  by_cases hx : a'.1 = b.1
  · have hy : a'.2 ≠ b.2 := by
      intro hy
      apply hpq
      rw [← ha'_eq]
      exact congrArg mkM (Prod.ext hx hy)
    let r : ℝ := |b.2 - a'.2| / 2
    have hr : 0 < r := by
      dsimp [r]
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hy.symm)) two_pos
    let U₁ : Set (ℝ × ℝ) := Ioo (a'.1 - 1 / 4) (a'.1 + 1 / 4) ×ˢ Ioo (a'.2 - r) (a'.2 + r)
    let U₂ : Set (ℝ × ℝ) := Ioo (b.1 - 1 / 4) (b.1 + 1 / 4) ×ˢ Ioo (b.2 - r) (b.2 + r)
    refine ⟨mkM '' U₁, mkM '' U₂,
      isOpenMap_mkM U₁ (isOpen_Ioo.prod isOpen_Ioo),
      isOpenMap_mkM U₂ (isOpen_Ioo.prod isOpen_Ioo),
      ?_, ?_, ?_⟩
    · change mkM a ∈ mkM '' U₁
      rw [← ha'_eq]
      exact ⟨a', ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
    · change mkM b ∈ mkM '' U₂
      exact ⟨b, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨u, ⟨⟨hu1a, hu1b⟩, ⟨hu2a, hu2b⟩⟩, rfl⟩ ⟨v, ⟨⟨hv1a, hv1b⟩, ⟨hv2a, hv2b⟩⟩, huv⟩
      rcases mkM_eq_iff.mp huv.symm with ⟨m, hm1, hm2⟩
      have hm_lt : |(m : ℝ)| < 1 := by
        have h1 : (m : ℝ) = v.1 - u.1 := by linarith
        rw [h1, abs_lt]
        constructor <;> linarith
      have hm0 : m = 0 := int_eq_zero_of_abs_lt_one hm_lt
      subst hm0
      rw [signInt_zero, one_mul] at hm2
      have hdist : |b.2 - a'.2| < 2 * r := by
        rw [abs_lt]
        constructor <;> linarith
      dsimp [r] at hdist
      linarith
  · let r : ℝ := min (1 / 4) (|b.1 - a'.1| / 2)
    have hr : 0 < r := lt_min (by norm_num) (div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx))) two_pos)
    have hr1 : r ≤ 1 / 4 := min_le_left _ _
    have hr2 : r ≤ |b.1 - a'.1| / 2 := min_le_right _ _
    let U₁ : Set (ℝ × ℝ) := Ioo (a'.1 - r) (a'.1 + r) ×ˢ Set.univ
    let U₂ : Set (ℝ × ℝ) := Ioo (b.1 - r) (b.1 + r) ×ˢ Set.univ
    refine ⟨mkM '' U₁, mkM '' U₂,
      isOpenMap_mkM U₁ (isOpen_Ioo.prod isOpen_univ),
      isOpenMap_mkM U₂ (isOpen_Ioo.prod isOpen_univ),
      ?_, ?_, ?_⟩
    · change mkM a ∈ mkM '' U₁
      rw [← ha'_eq]
      exact ⟨a', ⟨⟨by linarith, by linarith⟩, trivial⟩, rfl⟩
    · change mkM b ∈ mkM '' U₂
      exact ⟨b, ⟨⟨by linarith, by linarith⟩, trivial⟩, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨u, ⟨⟨hu1a, hu1b⟩, _⟩, rfl⟩ ⟨v, ⟨⟨hv1a, hv1b⟩, _⟩, huv⟩
      rcases mkM_eq_iff.mp huv.symm with ⟨m, hm1, _⟩
      have hm_eq : (m : ℝ) = (v.1 - b.1) - (u.1 - a'.1) + (b.1 - a'.1) := by linarith
      have hm_lt : |(m : ℝ)| < 1 := by
        have h1 : |v.1 - b.1| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
        have h2 : |u.1 - a'.1| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
        calc |(m : ℝ)|
            = |(v.1 - b.1) - (u.1 - a'.1) + (b.1 - a'.1)| := by rw [hm_eq]
          _ ≤ |(v.1 - b.1) - (u.1 - a'.1)| + |b.1 - a'.1| := abs_add_le _ _
          _ ≤ |v.1 - b.1| + |u.1 - a'.1| + |b.1 - a'.1| := by linarith [abs_sub (v.1 - b.1) (u.1 - a'.1)]
          _ < r + r + 1 / 2 := by linarith
          _ ≤ 1 := by linarith
      have hm0 : m = 0 := int_eq_zero_of_abs_lt_one hm_lt
      subst hm0
      have hvu : v.1 = u.1 := by simpa using hm1
      have hba : |b.1 - a'.1| < 2 * r := by
        rw [abs_lt]; constructor <;> linarith
      linarith

/-- Strip open set in `ℝ × ℝ` centered at `c` with width `1`. -/
def stripDom (c : ℝ) : Set (ℝ × ℝ) := Ioo (c - 1 / 2) (c + 1 / 2) ×ˢ Set.univ

lemma isOpen_stripDom (c : ℝ) : IsOpen (stripDom c) := isOpen_Ioo.prod isOpen_univ

lemma stripDom_injOn (c : ℝ) : InjOn mkM (stripDom c) := by
  rintro a ⟨⟨ha1, ha2⟩, _⟩ b ⟨⟨hb1, hb2⟩, _⟩ hab
  rcases mkM_eq_iff.mp hab with ⟨k, hk1, hk2⟩
  have hk_lt : |(k : ℝ)| < 1 := by
    have h1 : (k : ℝ) = b.1 - a.1 := by linarith
    rw [h1, abs_lt]; constructor <;> linarith
  have hk0 : k = 0 := int_eq_zero_of_abs_lt_one hk_lt
  subst hk0
  ext
  · simpa using hk1.symm
  · simpa [signInt_zero] using hk2.symm

/-- Coordinate map `ℝ × ℝ → Fin 2 → ℝ`. -/
def toE2 (p : ℝ × ℝ) : E2 := ![p.1, p.2]

def ofE2 (v : E2) : ℝ × ℝ := (v 0, v 1)

lemma continuous_toE2 : Continuous toE2 :=
  continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

lemma continuous_ofE2 : Continuous ofE2 :=
  (continuous_apply 0).prodMk (continuous_apply 1)

lemma ofE2_toE2 (p : ℝ × ℝ) : ofE2 (toE2 p) = p := by
  ext <;> simp [ofE2, toE2]

lemma toE2_ofE2 (v : E2) : toE2 (ofE2 v) = v := by
  ext i; fin_cases i <;> simp [toE2, ofE2]

/-- Open chart on `Mobius` covering `x ∈ (c - 1/2, c + 1/2)`. -/
noncomputable def stripChart (c : ℝ) : OpenPartialHomeomorph Mobius E2 where
  toFun p :=
    if h : p ∈ mkM '' stripDom c then toE2 (Classical.choose h) else 0
  invFun v := mkM (ofE2 v)
  source := mkM '' stripDom c
  target := {v : E2 | c - 1 / 2 < v 0 ∧ v 0 < c + 1 / 2}
  map_source' := by
    intro p hp
    simp only [hp, ↓reduceDIte, mem_ofPred_eq, toE2, Matrix.cons_val_zero]
    exact (Classical.choose_spec hp).1.1
  map_target' := by
    rintro v ⟨hv1, hv2⟩
    exact ⟨ofE2 v, ⟨⟨hv1, hv2⟩, trivial⟩, rfl⟩
  left_inv' := by
    intro p hp
    simp only [hp, ↓reduceDIte, ofE2_toE2]
    exact (Classical.choose_spec hp).2
  right_inv' := by
    rintro v ⟨hv1, hv2⟩
    have hmem : mkM (ofE2 v) ∈ mkM '' stripDom c := ⟨ofE2 v, ⟨⟨hv1, hv2⟩, trivial⟩, rfl⟩
    simp only [hmem, ↓reduceDIte]
    have hspec := Classical.choose_spec hmem
    have heq := stripDom_injOn c hspec.1 ⟨⟨hv1, hv2⟩, trivial⟩ hspec.2
    rw [heq, toE2_ofE2]
  open_source := isOpenMap_mkM _ (isOpen_stripDom c)
  open_target :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpenMap_mkM _ (isOpen_stripDom c))]
    intro W hW
    have hpre : (mkM '' stripDom c) ∩
        (fun p => if h : p ∈ mkM '' stripDom c then toE2 (Classical.choose h) else 0) ⁻¹' W =
        mkM '' (stripDom c ∩ toE2 ⁻¹' W) := by
      ext p
      constructor
      · rintro ⟨hp, hWp⟩
        simp only [mem_preimage, hp, ↓reduceDIte] at hWp
        exact ⟨Classical.choose hp, ⟨(Classical.choose_spec hp).1, hWp⟩, (Classical.choose_spec hp).2⟩
      · rintro ⟨a, ⟨ha, hWa⟩, rfl⟩
        have hmem : mkM a ∈ mkM '' stripDom c := ⟨a, ha, rfl⟩
        refine ⟨hmem, ?_⟩
        simp only [mem_preimage, hmem, ↓reduceDIte]
        have heq := stripDom_injOn c (Classical.choose_spec hmem).1 ha (Classical.choose_spec hmem).2
        rw [heq]
        exact hWa
    rw [hpre]
    exact isOpenMap_mkM _ ((isOpen_stripDom c).inter (hW.preimage continuous_toE2))
  continuousOn_invFun := (continuous_mkM.comp continuous_ofE2).continuousOn

lemma stripChart_apply (c x y : ℝ) (h1 : c - 1 / 2 < x) (h2 : x < c + 1 / 2) :
    stripChart c (mkM (x, y)) = ![x, y] := by
  have h := (stripChart c).right_inv (by exact ⟨h1, h2⟩ : (![x, y] : E2) ∈ (stripChart c).target)
  simpa [stripChart, ofE2] using h

lemma stripChart_mem_source (c x y : ℝ) (h1 : c - 1 / 2 < x) (h2 : x < c + 1 / 2) :
    mkM (x, y) ∈ (stripChart c).source :=
  ⟨(x, y), ⟨⟨h1, h2⟩, trivial⟩, rfl⟩

noncomputable def chart0 : OpenPartialHomeomorph Mobius E2 := stripChart (1 / 2)
noncomputable def chart1 : OpenPartialHomeomorph Mobius E2 := stripChart 0

lemma mobius_covered (p : Mobius) : p ∈ chart0.source ∨ p ∈ chart1.source := by
  obtain ⟨⟨x, y⟩, rfl⟩ := Quotient.exists_rep p
  let k : ℤ := ⌊x⌋
  let x' : ℝ := x - (k : ℝ)
  have hx0 : 0 ≤ x' := Int.fract_nonneg x
  have hx1 : x' < 1 := Int.fract_lt_one x
  have heq : mkM (x, y) = mkM (x', signInt (-k) * y) := by
    have h := mkM_shift x y (-k)
    have hx' : x + ((-k : ℤ) : ℝ) = x' := by push_cast; dsimp [x']; ring
    rw [hx'] at h
    exact h.symm
  change mkM (x, y) ∈ chart0.source ∨ mkM (x, y) ∈ chart1.source
  rw [heq]
  by_cases h0 : x' = 0
  · right
    rw [h0]
    exact stripChart_mem_source 0 0 _ (by norm_num) (by norm_num)
  · left
    have hpos : 0 < x' := lt_of_le_of_ne hx0 (Ne.symm h0)
    exact stripChart_mem_source (1 / 2) x' _ (by linarith) (by linarith)

noncomputable instance instChartedSpaceMobius : ChartedSpace E2 Mobius where
  atlas := {chart0, chart1}
  chartAt p := by
    classical
    exact if p ∈ chart0.source then chart0 else chart1
  mem_chart_source p := by
    classical
    by_cases h : p ∈ chart0.source
    · simp [h]
    · simp [h]
      exact (mobius_covered p).resolve_left h
  chart_mem_atlas p := by
    classical
    by_cases h : p ∈ chart0.source <;> simp [h]

/-- Transition map between any two `stripChart`s is locally an affine map, hence `C^∞`. -/
lemma contDiffOn_strip_trans (c d : ℝ) :
    ContDiffOn ℝ ∞ ((stripChart d) ∘ (stripChart c).symm)
      ((stripChart c).symm ⁻¹' (stripChart d).source ∩ (stripChart c).target) := by
  intro v hv
  rcases hv with ⟨hsrc, htgt⟩
  have hmem : mkM (ofE2 v) ∈ (stripChart d).source := hsrc
  rcases hmem with ⟨⟨u, w⟩, ⟨⟨hu1, hu2⟩, _⟩, huv⟩
  rcases mkM_eq_iff.mp huv.symm with ⟨k, hk1, hk2⟩
  -- On a small open ball around `v`, `(v' 0 + k)` stays in `(d - 1/2, d + 1/2)`!
  have hvk1 : d - 1 / 2 < v 0 + (k : ℝ) := by dsimp [ofE2] at hk1; linarith
  have hvk2 : v 0 + (k : ℝ) < d + 1 / 2 := by dsimp [ofE2] at hk1; linarith
  let U : Set E2 := {z : E2 | d - 1 / 2 < z 0 + (k : ℝ) ∧ z 0 + (k : ℝ) < d + 1 / 2}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_apply 0).add continuous_const)).inter
      (isOpen_lt ((continuous_apply 0).add continuous_const) continuous_const)
  have hvU : v ∈ U := ⟨hvk1, hvk2⟩
  let g : E2 → E2 := fun z => ![z 0 + (k : ℝ), signInt k * z 1]
  have hg_diff : ContDiffAt ℝ ∞ g v := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · change ContDiffAt ℝ ∞ (fun z : E2 => z 0 + (k : ℝ)) v
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt.add contDiffAt_const
    · change ContDiffAt ℝ ∞ (fun z : E2 => signInt k * z 1) v
      exact contDiffAt_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt
  have heq : ((stripChart d) ∘ (stripChart c).symm) =ᶠ[𝓝 v] g := by
    filter_upwards [hUopen.mem_nhds hvU] with z hz
    change stripChart d (mkM (z 0, z 1)) = ![z 0 + (k : ℝ), signInt k * z 1]
    rw [← mkM_shift (z 0) (z 1) k]
    exact stripChart_apply d (z 0 + (k : ℝ)) (signInt k * z 1) hz.1 hz.2
  exact (hg_diff.congr_of_eventuallyEq heq).contDiffWithinAt

instance instIsManifoldMobius : IsManifold I2 ∞ Mobius := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hwrap : ∀ c d : ℝ,
      ContDiffOn ℝ ∞ (↑I2 ∘ ↑((stripChart c).symm ≫ₕ stripChart d) ∘ ↑I2.symm)
        (↑I2.symm ⁻¹' ((stripChart c).symm ≫ₕ stripChart d).source ∩ range ↑I2) := by
    intro c d
    have h := contDiffOn_strip_trans c d
    simpa [I2, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
      OpenPartialHomeomorph.trans_source, Set.inter_comm] using h
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact hwrap (1 / 2) (1 / 2)
  · exact hwrap (1 / 2) 0
  · exact hwrap 0 (1 / 2)
  · exact hwrap 0 0

/-- Smoothness of the monoid multiplication on `Mobius`. -/
lemma contMDiff_mul_mobius :
    ContMDiff (I2.prod I2) I2 ∞ (fun p : Mobius × Mobius => p.1 * p.2) := by
  rw [contMDiff_iff]
  refine ⟨?_, ?_⟩
  · -- Continuity of multiplication on `Mobius × Mobius` via quotient map `q × q`.
    have hqprod : IsOpenMap (Prod.map mkM mkM) := isOpenMap_mkM.prodMap isOpenMap_mkM
    have hsurj : Function.Surjective (Prod.map mkM mkM) :=
      Quotient.mk_surjective.prodMap Quotient.mk_surjective
    have hcomp : Continuous ((fun p : Mobius × Mobius => p.1 * p.2) ∘ Prod.map mkM mkM) := by
      have : ((fun p : Mobius × Mobius => p.1 * p.2) ∘ Prod.map mkM mkM) =
          fun ab : (ℝ × ℝ) × (ℝ × ℝ) => mkM (ab.1.1 + ab.2.1, ab.1.2 * ab.2.2) := by
        funext ⟨a, b⟩; rfl
      rw [this]
      exact continuous_mkM.comp
        (((continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)).prodMk
         ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))
    rw [continuous_def]
    intro W hW
    have hpre := hW.preimage hcomp
    have himg : Prod.map mkM mkM '' (Prod.map mkM mkM ⁻¹' ((fun p : Mobius × Mobius => p.1 * p.2) ⁻¹' W)) =
        (fun p : Mobius × Mobius => p.1 * p.2) ⁻¹' W := hsurj.image_preimage _
    rw [← himg]
    exact hqprod _ hpre
  · intro x y
    -- Choose centers c1, c2, c3 for the three charts at x.1, x.2, and y.
    have hc1 : ∃ c₁ : ℝ, chartAt E2 x.1 = stripChart c₁ := by
      classical
      change ∃ c₁ : ℝ, (if x.1 ∈ chart0.source then chart0 else chart1) = stripChart c₁
      split_ifs
      · exact ⟨1 / 2, rfl⟩
      · exact ⟨0, rfl⟩
    have hc2 : ∃ c₂ : ℝ, chartAt E2 x.2 = stripChart c₂ := by
      classical
      change ∃ c₂ : ℝ, (if x.2 ∈ chart0.source then chart0 else chart1) = stripChart c₂
      split_ifs
      · exact ⟨1 / 2, rfl⟩
      · exact ⟨0, rfl⟩
    have hc3 : ∃ c₃ : ℝ, chartAt E2 y = stripChart c₃ := by
      classical
      change ∃ c₃ : ℝ, (if y ∈ chart0.source then chart0 else chart1) = stripChart c₃
      split_ifs
      · exact ⟨1 / 2, rfl⟩
      · exact ⟨0, rfl⟩
    rcases hc1 with ⟨c₁, hc₁⟩
    rcases hc2 with ⟨c₂, hc₂⟩
    rcases hc3 with ⟨c₃, hc₃⟩
    intro vw hvw
    -- vw ∈ range (I2.prod I2) ∩ ...
    have hmem : (chartAt E2 x.1).symm vw.1 * (chartAt E2 x.2).symm vw.2 ∈ (chartAt E2 y).source :=
      hvw.2.1
    rw [hc₁, hc₂, hc₃] at hmem
    rcases hmem with ⟨⟨u, w⟩, ⟨⟨hu1, hu2⟩, _⟩, huv⟩
    -- mkM (u, w) = mkM (vw.1 0 + vw.2 0, vw.1 1 * vw.2 1)
    rcases mkM_eq_iff.mp huv.symm with ⟨k, hk1, hk2⟩
    have h1 : c₃ - 1 / 2 < vw.1 0 + vw.2 0 + (k : ℝ) := by
      change u = vw.1 0 + vw.2 0 + (k : ℝ) at hk1; linarith
    have h2 : vw.1 0 + vw.2 0 + (k : ℝ) < c₃ + 1 / 2 := by
      change u = vw.1 0 + vw.2 0 + (k : ℝ) at hk1; linarith
    let U : Set (E2 × E2) :=
      {z : E2 × E2 | c₃ - 1 / 2 < z.1 0 + z.2 0 + (k : ℝ) ∧ z.1 0 + z.2 0 + (k : ℝ) < c₃ + 1 / 2}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const
        (((continuous_apply 0).comp continuous_fst).add ((continuous_apply 0).comp continuous_snd) |>.add continuous_const)).inter
      (isOpen_lt
        (((continuous_apply 0).comp continuous_fst).add ((continuous_apply 0).comp continuous_snd) |>.add continuous_const)
        continuous_const)
    let g : E2 × E2 → E2 := fun z => ![z.1 0 + z.2 0 + (k : ℝ), signInt k * (z.1 1 * z.2 1)]
    have hg_diff : ContDiffAt ℝ ∞ g vw := by
      refine contDiffAt_pi.mpr fun i => ?_
      fin_cases i
      · change ContDiffAt ℝ ∞ (fun z : E2 × E2 => z.1 0 + z.2 0 + (k : ℝ)) vw
        exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt).comp vw contDiffAt_fst).add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffAt).comp vw contDiffAt_snd)).add contDiffAt_const
      · change ContDiffAt ℝ ∞ (fun z : E2 × E2 => signInt k * (z.1 1 * z.2 1)) vw
        exact contDiffAt_const.mul
          ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt).comp vw contDiffAt_fst).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffAt).comp vw contDiffAt_snd))
    have heq : (fun z : E2 × E2 => stripChart c₃ ((stripChart c₁).symm z.1 * (stripChart c₂).symm z.2)) =ᶠ[𝓝 vw] g := by
      filter_upwards [hUopen.mem_nhds ⟨h1, h2⟩] with z hz
      change stripChart c₃ (mkM (z.1 0, z.1 1) * mkM (z.2 0, z.2 1)) =
        ![z.1 0 + z.2 0 + (k : ℝ), signInt k * (z.1 1 * z.2 1)]
      rw [mkM_mul, ← mkM_shift (z.1 0 + z.2 0) (z.1 1 * z.2 1) k]
      exact stripChart_apply c₃ _ _ hz.1 hz.2
    have htarget : (extChartAt I2 y ∘ (fun p : Mobius × Mobius => p.1 * p.2) ∘
        (extChartAt (I2.prod I2) x).symm) =ᶠ[𝓝 vw] g := by
      filter_upwards [heq] with z hz
      change (chartAt E2 y) ((chartAt E2 x.1).symm z.1 * (chartAt E2 x.2).symm z.2) = g z
      rw [hc₁, hc₂, hc₃]
      exact hz
    exact (hg_diff.congr_of_eventuallyEq htarget).contDiffWithinAt

/-- Non-parallelizability of `Mobius`: the determinant of a global frame in `chart0` and `chart1`
must have opposite signs at `[3/4, 0]` and the same sign at `[1/4, 0]`, contradicting connectedness
of `chart0.source` and `chart1.source`. -/
lemma not_parallelizable_mobius : ¬ OMA.S_mo_435410.IsParallelizable 2 Mobius := by
  rintro ⟨T, hTbase, hTlin⟩
  have : T.IsLinear ℝ := hTlin
  let pPos : Mobius := mkM (1 / 4, 0)
  let pNeg : Mobius := mkM (3 / 4, 0)
  let pZero : Mobius := mkM (0, 0)
  have hpPos0 : pPos ∈ chart0.source := stripChart_mem_source (1 / 2) (1 / 4) 0 (by norm_num) (by norm_num)
  have hpNeg0 : pNeg ∈ chart0.source := stripChart_mem_source (1 / 2) (3 / 4) 0 (by norm_num) (by norm_num)
  have hpPos1 : pPos ∈ chart1.source := stripChart_mem_source 0 (1 / 4) 0 (by norm_num) (by norm_num)
  have hpNeg_eq : pNeg = mkM (-1 / 4, 0) := by
    have h := mkM_shift (3 / 4) 0 (-1)
    have h1 : (3 / 4 : ℝ) + ((-1 : ℤ) : ℝ) = -1 / 4 := by norm_num
    rw [h1, mul_zero] at h
    exact h.symm
  have hpNeg1 : pNeg ∈ chart1.source := by
    rw [hpNeg_eq]
    exact stripChart_mem_source 0 (-1 / 4) 0 (by norm_num) (by norm_num)
  have hpZero0 : pZero ∉ chart0.source := by
    rintro ⟨⟨u, w⟩, ⟨⟨hu1, hu2⟩, _⟩, huv⟩
    rcases mkM_eq_iff.mp huv with ⟨k, hk1, _⟩
    have hk_lt : |(k : ℝ)| < 1 := by
      have : (k : ℝ) = -u := by linarith
      rw [this, abs_neg, abs_lt]; constructor <;> linarith
    have hk0 : k = 0 := int_eq_zero_of_abs_lt_one hk_lt
    subst hk0
    simp only [Int.cast_zero, add_zero] at hk1
    dsimp at hu1 hk1
    linarith
  have hchart_pPos : chartAt E2 pPos = chart0 := by
    classical
    change (if pPos ∈ chart0.source then chart0 else chart1) = chart0
    simp [hpPos0]
  have hchart_pNeg : chartAt E2 pNeg = chart0 := by
    classical
    change (if pNeg ∈ chart0.source then chart0 else chart1) = chart0
    simp [hpNeg0]
  have hchart_pZero : chartAt E2 pZero = chart1 := by
    classical
    change (if pZero ∈ chart0.source then chart0 else chart1) = chart1
    simp [hpZero0]
  -- Two tangent-bundle trivializations: e0 over chart0.source, e1 over chart1.source.
  let e0 := trivializationAt E2 (TangentSpace I2) pPos
  let e1 := trivializationAt E2 (TangentSpace I2) pZero
  have he0_base : e0.baseSet = chart0.source := by
    change (chartAt E2 pPos).source = chart0.source
    rw [hchart_pPos]
  have he1_base : e1.baseSet = chart1.source := by
    change (chartAt E2 pZero).source = chart1.source
    rw [hchart_pZero]
  -- Build the matrix-valued determinant functions d0 on chart0.source and d1 on chart1.source.
  let secT (x : Mobius) (j : Fin 2) : TangentBundle I2 Mobius :=
    T.toOpenPartialHomeomorph.symm (x, Pi.single j 1)
  have hsecT_eq : ∀ (x : Mobius) (j : Fin 2),
      secT x j = ⟨x, T.symm x (Pi.single j 1)⟩ := fun x j =>
    (T.mk_symm (by rw [hTbase]; trivial) (Pi.single j 1)).symm
  have hsecT_proj : ∀ (x : Mobius) (j : Fin 2), (secT x j).proj = x := fun x j => by
    rw [hsecT_eq]
  let colOf (e : Bundle.Trivialization E2 (Bundle.TotalSpace.proj : TangentBundle I2 Mobius → Mobius))
      (x : Mobius) (j : Fin 2) : E2 :=
    (e (secT x j)).2
  let matOf (e : Bundle.Trivialization E2 (Bundle.TotalSpace.proj : TangentBundle I2 Mobius → Mobius))
      (x : Mobius) : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => colOf e x j i
  let detOf (e : Bundle.Trivialization E2 (Bundle.TotalSpace.proj : TangentBundle I2 Mobius → Mobius))
      (x : Mobius) : ℝ :=
    (matOf e x).det
  -- Continuity of detOf e on e.baseSet.
  have hcont_det : ∀ (e : Bundle.Trivialization E2 (Bundle.TotalSpace.proj : TangentBundle I2 Mobius → Mobius)),
      ContinuousOn (detOf e) e.baseSet := by
    intro e
    have hcont_entry : ∀ i j : Fin 2, ContinuousOn (fun x => matOf e x i j) e.baseSet := by
      intro i j
      have hsymm : ContinuousOn (fun x : Mobius => secT x j) e.baseSet := by
        have h1 : ContinuousOn T.toOpenPartialHomeomorph.symm (Set.univ ×ˢ Set.univ) := by
          have hT := T.toOpenPartialHomeomorph.continuousOn_symm
          rw [T.target_eq, hTbase] at hT
          exact hT
        have h2 : ContinuousOn (fun x : Mobius => (x, (Pi.single j (1 : ℝ) : E2))) e.baseSet :=
          continuousOn_id.prodMk continuousOn_const
        exact h1.comp h2 (fun x _ => ⟨trivial, trivial⟩)
      have hmaps : MapsTo (fun x : Mobius => secT x j) e.baseSet e.source := by
        intro x hx
        rw [e.source_eq, mem_preimage, hsecT_proj]
        exact hx
      have he_comp : ContinuousOn (fun x : Mobius => (e (secT x j)).2) e.baseSet :=
        continuous_snd.comp_continuousOn (e.continuousOn.comp hsymm hmaps)
      exact (continuous_apply i).comp_continuousOn he_comp
    have hdet_eq : detOf e = fun x => matOf e x 0 0 * matOf e x 1 1 - matOf e x 0 1 * matOf e x 1 0 := by
      funext x
      exact Matrix.det_fin_two (matOf e x)
    rw [hdet_eq]
    exact ((hcont_entry 0 0).mul (hcont_entry 1 1)).sub ((hcont_entry 0 1).mul (hcont_entry 1 0))
  -- Non-vanishing of detOf e on e.baseSet (for linear e).
  have hne_det : ∀ (e : Bundle.Trivialization E2 (Bundle.TotalSpace.proj : TangentBundle I2 Mobius → Mobius))
      [e.IsLinear ℝ] (x : Mobius), x ∈ e.baseSet → detOf e x ≠ 0 := by
    intro e _ x hx
    let L : E2 ≃ₗ[ℝ] E2 :=
      (T.linearEquivAt ℝ x (by rw [hTbase]; trivial)).symm.trans (e.linearEquivAt ℝ x hx)
    have hL_eq : ∀ v : E2, L v = (matOf e x).mulVec v := by
      intro v
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        matOf, colOf]
      have hcol : ∀ j : Fin 2, L (Pi.single j 1) = (e (secT x j)).2 := by
        intro j
        rw [hsecT_eq]
        rfl
      rw [hcol 0, hcol 1]
      ring
    intro hdet0
    -- If det (matOf e x) = 0, then there is a nonzero v with mulVec v = 0, contradicting L injective.
    have hker : ∃ v : E2, v ≠ 0 ∧ (matOf e x).mulVec v = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    rcases hker with ⟨v, hv0, hv⟩
    have hLv : L v = 0 := by rw [hL_eq v, hv]
    exact hv0 (L.injective (by rw [hLv, map_zero]))
  -- Connectedness of stripChart c source (image of connected Ioo × univ under mkM).
  have hconn_strip : ∀ c : ℝ, IsConnected (stripChart c).source := by
    intro c
    have h1 : IsConnected (Ioo (c - 1 / 2) (c + 1 / 2) ×ˢ (Set.univ : Set ℝ)) :=
      (isConnected_Ioo (by linarith)).prod isConnected_univ
    exact h1.image mkM continuous_mkM.continuousOn
  -- Same-sign lemma on connected set.
  have hsame_sign : ∀ (S : Set Mobius) (f : Mobius → ℝ),
      IsConnected S → ContinuousOn f S → (∀ x ∈ S, f x ≠ 0) →
      ∀ a ∈ S, ∀ b ∈ S, 0 < f a * f b := by
    intro S f hS hcont hne a ha b hb
    by_contra hle
    push Not at hle
    have h0mem : (0 : ℝ) ∈ f '' S := by
      have hconn_img : IsPreconnected (f '' S) := hS.isPreconnected.image f hcont
      have ha' : f a ∈ f '' S := ⟨a, ha, rfl⟩
      have hb' : f b ∈ f '' S := ⟨b, hb, rfl⟩
      rcases le_total (f a) (f b) with hab | hba
      · have hfa : f a ≤ 0 := by nlinarith
        have hfb : 0 ≤ f b := by nlinarith
        exact hconn_img.Icc_subset ha' hb' ⟨hfa, hfb⟩
      · have hfb : f b ≤ 0 := by nlinarith
        have hfa : 0 ≤ f a := by nlinarith
        exact hconn_img.Icc_subset hb' ha' ⟨hfb, hfa⟩
    rcases h0mem with ⟨x, hx, hfx⟩
    exact hne x hx hfx
  have hpos0 : 0 < detOf e0 pPos * detOf e0 pNeg :=
    hsame_sign chart0.source (detOf e0) (hconn_strip (1 / 2))
      (by rw [← he0_base]; exact hcont_det e0)
      (fun x hx => hne_det e0 x (by rw [he0_base]; exact hx))
      pPos hpPos0 pNeg hpNeg0
  have hpos1 : 0 < detOf e1 pPos * detOf e1 pNeg :=
    hsame_sign chart1.source (detOf e1) (hconn_strip 0)
      (by rw [← he1_base]; exact hcont_det e1)
      (fun x hx => hne_det e1 x (by rw [he1_base]; exact hx))
      pPos hpPos1 pNeg hpNeg1
  -- Now relate e1 to e0 at pPos (derivative = id, det = +1) and at pNeg (derivative = diag(1,-1), det = -1)!
  have htrans_pos : (chart1 ∘ chart0.symm) =ᶠ[𝓝 (![1 / 4, 0] : E2)] id := by
    let U : Set E2 := {z : E2 | -1 / 2 < z 0 ∧ z 0 < 1 / 2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    filter_upwards [hU.mem_nhds (by show -1 / 2 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 / 2; norm_num)] with z hz
    change stripChart 0 (mkM (z 0, z 1)) = z
    rw [stripChart_apply 0 (z 0) (z 1) (by linarith [hz.1]) (by linarith [hz.2])]
    exact toE2_ofE2 z
  have htrans_neg : (chart1 ∘ chart0.symm) =ᶠ[𝓝 (![3 / 4, 0] : E2)]
      (fun z : E2 => ![z 0 - 1, -z 1]) := by
    let U : Set E2 := {z : E2 | 1 / 2 < z 0 ∧ z 0 < 3 / 2}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    filter_upwards [hU.mem_nhds (by show 1 / 2 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 3 / 2; norm_num)] with z hz
    change stripChart 0 (mkM (z 0, z 1)) = ![z 0 - 1, -z 1]
    rw [← mkM_shift (z 0) (z 1) (-1)]
    have h1 : z 0 + ((-1 : ℤ) : ℝ) = z 0 - 1 := by push_cast; ring
    have h2 : signInt (-1) * z 1 = -z 1 := by rw [signInt_neg, signInt_one]; ring
    rw [h1, h2]
    exact stripChart_apply 0 (z 0 - 1) (-z 1) (by linarith [hz.1]) (by linarith [hz.2])
  have hchart0_pPos : chart0 pPos = ![1 / 4, 0] :=
    stripChart_apply (1 / 2) (1 / 4) 0 (by norm_num) (by norm_num)
  have hchart0_pNeg : chart0 pNeg = ![3 / 4, 0] :=
    stripChart_apply (1 / 2) (3 / 4) 0 (by norm_num) (by norm_num)
  have hrel_pos : ∀ z : TangentBundle I2 Mobius, z.proj = pPos → (e1 z).2 = (e0 z).2 := by
    intro z hz
    have h1 := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I := I2) pZero z)
    have h0 := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I := I2) pPos z)
    dsimp [e1, e0]
    rw [h1, h0, hz, hchart_pZero, hchart_pPos]
    have hfn1 : (↑(chart1.extend I2) ∘ ↑(chart0.extend I2).symm : E2 → E2) = chart1 ∘ chart0.symm := by
      funext w; rfl
    have hfn0 : (↑(chart0.extend I2) ∘ ↑(chart0.extend I2).symm : E2 → E2) = chart0 ∘ chart0.symm := by
      funext w; rfl
    have hpt : (chart0.extend I2) pPos = ![1 / 4, 0] := hchart0_pPos
    have hrng : Set.range (I2 : E2 → E2) = Set.univ := range_id
    rw [hfn1, hfn0, hpt, hrng, fderivWithin_univ, fderivWithin_univ]
    have hd_id : fderiv ℝ (chart1 ∘ chart0.symm) ![1 / 4, 0] = ContinuousLinearMap.id ℝ E2 := by
      rw [Filter.EventuallyEq.fderiv_eq htrans_pos, fderiv_id]
    have hd_self : fderiv ℝ (chart0 ∘ chart0.symm) ![1 / 4, 0] = ContinuousLinearMap.id ℝ E2 := by
      have hself : (chart0 ∘ chart0.symm) =ᶠ[𝓝 (![1 / 4, 0] : E2)] id := by
        filter_upwards [chart0.open_target.mem_nhds (by show (1 / 2 : ℝ) - 1 / 2 < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 + 1 / 2; norm_num)] with w hw
        exact chart0.right_inv hw
      rw [Filter.EventuallyEq.fderiv_eq hself, fderiv_id]
    rw [hd_id, hd_self]
  have hrel_neg : ∀ z : TangentBundle I2 Mobius, z.proj = pNeg →
      (e1 z).2 = ![(e0 z).2 0, -((e0 z).2 1)] := by
    intro z hz
    have h1 := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I := I2) pZero z)
    have h0 := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I := I2) pPos z)
    dsimp [e1, e0]
    rw [h1, h0, hz, hchart_pZero, hchart_pPos, hchart_pNeg]
    have hfn1 : (↑(chart1.extend I2) ∘ ↑(chart0.extend I2).symm : E2 → E2) = chart1 ∘ chart0.symm := by
      funext w; rfl
    have hfn0 : (↑(chart0.extend I2) ∘ ↑(chart0.extend I2).symm : E2 → E2) = chart0 ∘ chart0.symm := by
      funext w; rfl
    have hpt : (chart0.extend I2) pNeg = ![3 / 4, 0] := hchart0_pNeg
    have hrng : Set.range (I2 : E2 → E2) = Set.univ := range_id
    rw [hfn1, hfn0, hpt, hrng, fderivWithin_univ, fderivWithin_univ]
    have hd_self : fderiv ℝ (chart0 ∘ chart0.symm) ![3 / 4, 0] = ContinuousLinearMap.id ℝ E2 := by
      have hself : (chart0 ∘ chart0.symm) =ᶠ[𝓝 (![3 / 4, 0] : E2)] id := by
        filter_upwards [chart0.open_target.mem_nhds (by show (1 / 2 : ℝ) - 1 / 2 < 3 / 4 ∧ (3 / 4 : ℝ) < 1 / 2 + 1 / 2; norm_num)] with w hw
        exact chart0.right_inv hw
      rw [Filter.EventuallyEq.fderiv_eq hself, fderiv_id]
    rw [hd_self]
    let v : E2 := z.snd
    change (fderiv ℝ (chart1 ∘ chart0.symm) ![3 / 4, 0]) v = ![v 0, -v 1]
    let Lflip : E2 →L[ℝ] E2 :=
      ContinuousLinearMap.pi fun i =>
        match i with
        | ⟨0, _⟩ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
        | ⟨1, _⟩ => -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    have hderiv_flip : HasFDerivAt (fun z : E2 => ![z 0 - 1, -z 1]) Lflip ![3 / 4, 0] := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · change HasFDerivAt (fun z : E2 => z 0 - 1) (ContinuousLinearMap.proj 0) ![3 / 4, 0]
        simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.sub_const (1 : ℝ)
      · change HasFDerivAt (fun z : E2 => -z 1) (-(ContinuousLinearMap.proj 1)) ![3 / 4, 0]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.neg
    have hd_neg : fderiv ℝ (chart1 ∘ chart0.symm) ![3 / 4, 0] = Lflip := by
      rw [Filter.EventuallyEq.fderiv_eq htrans_neg, hderiv_flip.fderiv]
    rw [hd_neg]
    ext i
    fin_cases i <;> simp [Lflip]
  have hdet_pos : detOf e1 pPos = detOf e0 pPos := by
    have hmat : matOf e1 pPos = matOf e0 pPos := by
      ext i j
      dsimp [matOf, colOf]
      rw [hrel_pos _ (hsecT_proj pPos j)]
    dsimp only [detOf]
    rw [hmat]
  have hdet_neg : detOf e1 pNeg = -detOf e0 pNeg := by
    dsimp [detOf]
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    have hcol : ∀ j : Fin 2, colOf e1 pNeg j = ![colOf e0 pNeg j 0, -(colOf e0 pNeg j 1)] := by
      intro j
      exact hrel_neg _ (hsecT_proj pNeg j)
    have h00 : matOf e1 pNeg 0 0 = matOf e0 pNeg 0 0 := by
      dsimp [matOf]; rw [hcol 0]; rfl
    have h01 : matOf e1 pNeg 0 1 = matOf e0 pNeg 0 1 := by
      dsimp [matOf]; rw [hcol 1]; rfl
    have h10 : matOf e1 pNeg 1 0 = -matOf e0 pNeg 1 0 := by
      dsimp [matOf]; rw [hcol 0]; rfl
    have h11 : matOf e1 pNeg 1 1 = -matOf e0 pNeg 1 1 := by
      dsimp [matOf]; rw [hcol 1]; rfl
    rw [h00, h01, h10, h11]
    ring
  rw [hdet_pos, hdet_neg] at hpos1
  linarith

end OMA.P_mo_435410

theorem OMA.solution : type_of% @OMA.S_mo_435410.main :=
  ⟨2, OMA.P_mo_435410.Mobius,
    OMA.P_mo_435410.instTopMobius,
    OMA.P_mo_435410.instT2Mobius,
    OMA.P_mo_435410.instSecondCountableMobius,
    OMA.P_mo_435410.instConnectedMobius,
    OMA.P_mo_435410.instChartedSpaceMobius,
    OMA.P_mo_435410.instIsManifoldMobius,
    OMA.P_mo_435410.instMonoidMobius,
    OMA.P_mo_435410.contMDiff_mul_mobius,
    OMA.P_mo_435410.not_parallelizable_mobius⟩
