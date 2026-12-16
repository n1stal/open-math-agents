import OMAStatements.S_mo_440173

open OMA.S_mo_440173

namespace NF0Interp

private lemma orbit_step {V : Type*} {e : V} {h : V → V} {x : V}
    (hx : x ∈ orbit e h) : h x ∈ orbit e h := by
  rcases hx with ⟨n, rfl⟩
  exact ⟨n + 1, by rw [Function.iterate_succ_apply']⟩

private lemma orbit_ne_of_avoid {V : Type*} {e : V} {h : V → V}
    (havoid : ∀ x, h x ≠ e) : ∀ {x : V}, x ∈ orbit e h → shiftMap e h x ≠ e := by
  intro x hx
  simp only [shiftMap, if_pos hx]
  exact havoid x

private lemma shiftMap_ne {V : Type*} {e : V} {h : V → V}
    (havoid : ∀ x, h x ≠ e) (x : V) : shiftMap e h x ≠ e := by
  classical
  by_cases hx : x ∈ orbit e h
  · rw [shiftMap, if_pos hx]
    exact havoid x
  · rw [shiftMap, if_neg hx]
    intro hxe
    exact hx ⟨0, hxe.symm⟩

private lemma shiftMap_inj {V : Type*} (e : V) {h : V → V}
    (hinj : Function.Injective h) :
    Function.Injective (shiftMap e h) := by
  classical
  intro x y hxy
  by_cases hx : x ∈ orbit e h <;> by_cases hy : y ∈ orbit e h
  · rw [shiftMap, if_pos hx, shiftMap, if_pos hy] at hxy
    exact hinj hxy
  · rw [shiftMap, if_pos hx, shiftMap, if_neg hy] at hxy
    exfalso
    exact hy (hxy ▸ orbit_step hx)
  · rw [shiftMap, if_neg hx, shiftMap, if_pos hy] at hxy
    exfalso
    exact hx (hxy.symm ▸ orbit_step hy)
  · rw [shiftMap, if_neg hx, shiftMap, if_neg hy] at hxy
    exact hxy

private lemma shiftMap_range {V : Type*} {e : V} {h : V → V}
    (havoid : ∀ x, h x ≠ e) :
    Set.range (shiftMap e h) = {x : V | x ≠ e} := by
  classical
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact shiftMap_ne havoid x
  · intro hye
    by_cases hy : y ∈ orbit e h
    · rcases hy with ⟨n, rfl⟩
      cases n with
      | zero => exact (hye rfl).elim
      | succ m =>
        refine ⟨h^[m] e, ?_⟩
        rw [shiftMap, if_pos ⟨m, rfl⟩]
        exact (Function.iterate_succ_apply' h m e).symm
    · refine ⟨y, ?_⟩
      rw [shiftMap, if_neg hy]

end NF0Interp

open NF0Interp

theorem OMA.solution : type_of% @OMA.S_mo_440173.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V e h hinj havoid
    exact ⟨shiftMap_inj e hinj, shiftMap_range havoid⟩
  · intro V mem e h hext hempty hinj havoid
    have hsi := shiftMap_inj e hinj
    have hsr := shiftMap_range havoid
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact hsi (hext _ _ hab)
    · intro x
      by_contra hne
      have hne' : ∀ y, ¬ memForward mem (shiftMap e h) y x := fun y hy => hne ⟨y, hy⟩
      have hje : shiftMap e h x = e := hext _ _ (fun y => ⟨fun hy => (hne' y hy).elim, fun hy => (hempty y hy).elim⟩)
      exact shiftMap_ne havoid x hje
    · exact ⟨e, h e, (havoid e).symm⟩
    · rintro P ⟨y₀, hy₀⟩ ⟨s, hs⟩
      have hse : s ≠ e := by
        intro hEq
        exact hempty y₀ ((hs y₀).mpr hy₀ |> fun h => hEq ▸ h)
      have hsran : s ∈ Set.range (shiftMap e h) := hsr ▸ hse
      rcases hsran with ⟨t, ht⟩
      refine ⟨t, fun y => ?_⟩
      change mem y (shiftMap e h t) ↔ P y
      rw [ht]
      exact hs y
  · intro V mem K h hext hne hinj havoid
    have hsi := shiftMap_inj K hinj
    have hsr := shiftMap_range havoid
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = K <;> by_cases hb : b = K
      · rw [ha, hb]
      · exfalso
        have hbran : b ∈ Set.range (shiftMap K h) := hsr ▸ hb
        rcases hbran with ⟨zb, rfl⟩
        rcases hne zb with ⟨y, hy⟩
        have hya : memBackward mem (shiftMap K h) y a := (hab y).mpr ⟨zb, rfl, hy⟩
        rcases hya with ⟨za, hza, _⟩
        exact shiftMap_ne havoid za (hza.trans ha)
      · exfalso
        have haran : a ∈ Set.range (shiftMap K h) := hsr ▸ ha
        rcases haran with ⟨za, rfl⟩
        rcases hne za with ⟨y, hy⟩
        have hyb : memBackward mem (shiftMap K h) y b := (hab y).mp ⟨za, rfl, hy⟩
        rcases hyb with ⟨zb, hzb, _⟩
        exact shiftMap_ne havoid zb (hzb.trans hb)
      · rcases (hsr ▸ ha : a ∈ Set.range (shiftMap K h)) with ⟨za, rfl⟩
        rcases (hsr ▸ hb : b ∈ Set.range (shiftMap K h)) with ⟨zb, rfl⟩
        congr 1
        apply hext
        intro y
        constructor
        · intro hy
          rcases (hab y).mp ⟨za, rfl, hy⟩ with ⟨z', hz', hy'⟩
          rw [← hsi hz']
          exact hy'
        · intro hy
          rcases (hab y).mpr ⟨zb, rfl, hy⟩ with ⟨z', hz', hy'⟩
          rw [← hsi hz']
          exact hy'
    · intro y ⟨z, hz, _⟩
      exact shiftMap_ne havoid z hz
    · intro P hP
      refine ⟨K, fun y => ⟨fun ⟨z, hz, _⟩ => (shiftMap_ne havoid z hz).elim, fun hy => (hP y hy).elim⟩⟩
    · rintro P ⟨s, hs⟩
      refine ⟨shiftMap K h s, fun y => ?_⟩
      constructor
      · rintro ⟨z, hz, hy⟩
        rw [hsi hz] at hy
        exact (hs y).mp hy
      · intro hy
        exact ⟨s, rfl, (hs y).mpr hy⟩
  · intro V mem u hV hnext huniv
    classical
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      change ∃ y, mem y (collapseEmpty mem u x)
      unfold collapseEmpty
      split_ifs with h
      · exact h
      · rcases hV with ⟨y₀⟩
        exact ⟨y₀, huniv y₀⟩
    · intro y
      change mem y (collapseEmpty mem u u)
      unfold collapseEmpty
      split_ifs with h
      · exact huniv y
      · exact huniv y
    · intro a b ⟨y₀, hy₀⟩ hab
      have ha : ∃ y, mem y a := by
        by_contra h
        have hca : collapseEmpty mem u a = u := by unfold collapseEmpty; rw [if_neg h]
        exact hy₀ (by change mem y₀ (collapseEmpty mem u a); rw [hca]; exact huniv y₀)
      have hb : ∃ y, mem y b := by
        by_contra h
        have hcb : collapseEmpty mem u b = u := by unfold collapseEmpty; rw [if_neg h]
        have : mem y₀ (collapseEmpty mem u b) := by rw [hcb]; exact huniv y₀
        exact hy₀ ((hab y₀).mpr this)
      apply hnext a b ha
      intro y
      have hca : collapseEmpty mem u a = a := by unfold collapseEmpty; rw [if_pos ha]
      have hcb : collapseEmpty mem u b = b := by unfold collapseEmpty; rw [if_pos hb]
      simpa only [memForward, hca, hcb] using hab y
    · rintro P ⟨y₀, hy₀⟩ ⟨s, hs⟩
      have hne : ∃ y, mem y s := ⟨y₀, (hs y₀).mpr hy₀⟩
      refine ⟨s, fun y => ?_⟩
      have hcs : collapseEmpty mem u s = s := by unfold collapseEmpty; rw [if_pos hne]
      simpa only [memForward, hcs] using hs y
  · intro V mem u hall hnuext huniv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b ⟨y₀, hy₀⟩ hab
      have haS : a = u ∨ ∃ w, ¬ mem w a := hy₀.1
      have hbS : b = u ∨ ∃ w, ¬ mem w b := ((hab y₀).mp hy₀).1
      rcases haS with ha_eq | haN
      · rcases hbS with hb_eq | ⟨w, hw⟩
        · exact ha_eq.trans hb_eq.symm
        · exfalso
          have : memNFUFromNFU0 mem u w a := ⟨Or.inl ha_eq, ha_eq ▸ huniv w⟩
          exact hw ((hab w).mp this).2
      · rcases hbS with hb_eq | hbN
        · exfalso
          rcases haN with ⟨w, hw⟩
          have : memNFUFromNFU0 mem u w b := ⟨Or.inl hb_eq, hb_eq ▸ huniv w⟩
          exact hw ((hab w).mpr this).2
        · apply hnuext a b haN
          intro y
          constructor
          · intro hy
            exact ((hab y).mp ⟨Or.inr haN, hy⟩).2
          · intro hy
            exact ((hab y).mpr ⟨Or.inr hbN, hy⟩).2
    · intro y
      exact ⟨Or.inl rfl, huniv y⟩
    · intro w hwu hwuniv y ⟨hS, _⟩
      rcases hS with rfl | ⟨z, hz⟩
      · exact hwu rfl
      · exact hz (hwuniv z)
    · rintro P ⟨y₀, hy₀⟩ ⟨s, hs⟩
      have hsN : ∃ w, ¬ mem w s := ⟨y₀, fun h => hy₀ ((hs y₀).mp h)⟩
      refine ⟨s, fun y => ?_⟩
      constructor
      · intro h
        exact (hs y).mp h.2
      · intro h
        exact ⟨Or.inr hsN, (hs y).mpr h⟩
