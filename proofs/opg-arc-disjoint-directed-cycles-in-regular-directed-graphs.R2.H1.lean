import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Function
open scoped Nat

theorem OMA.solution : OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H1 := by
  intro V _ _ _ G _ k hk hlo hout hin
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
  · have hnext (v : V) : ∃ w, G.Adj v w := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hout v)
      have hm : w ∈ Finset.univ.filter (fun u => G.Adj v u) := by rw [hw]; simp
      exact ⟨w, (Finset.mem_filter.mp hm).2⟩
    choose f hf using hnext
    have hf_inj : Injective f := by
      intro u v huv
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hin (f v))
      have hu : u ∈ Finset.univ.filter (fun t => G.Adj t (f v)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv ▸ hf u⟩
      have hv : v ∈ Finset.univ.filter (fun t => G.Adj t (f v)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf v⟩
      rw [hw] at hu hv
      exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
    obtain ⟨x⟩ := ‹Nonempty V›
    let m := minimalPeriod f x
    have hmpos : 0 < m := minimalPeriod_pos_of_mem_periodicPts (hf_inj.mem_periodicPts x)
    have hmne : m ≠ 1 := by
      intro h
      have hfix : f x = x := minimalPeriod_eq_one_iff_isFixedPt.mp h
      apply hlo x
      simpa only [hfix] using hf x
    have hm : 2 ≤ m := by omega
    let c (i : Fin m) := f^[i.val] x
    change ∃ (len : Fin 1 → ℕ) (cyc : ∀ j, Fin (len j) → V), _
    refine ⟨fun _ => m, fun _ => c, fun _ => ⟨hm, ?_, ?_⟩, ?_⟩
    · intro i j heq
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt heq)
    · intro i
      have : NeZero m := i.neZero
      have hrot : (finRotate m i).val = (i.val + 1) % m := by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hm]
      change G.Adj (f^[i.val] x) (f^[(finRotate m i).val] x)
      rw [hrot, iterate_mod_minimalPeriod_eq, iterate_succ_apply']
      exact hf _
    · intro i j h
      exact (h (@Subsingleton.elim (Fin 1) _ i j)).elim
