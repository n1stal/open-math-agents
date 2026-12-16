import Mathlib

/-!
# Parallelizability of Lie monoids

Source: https://mathoverflow.net/questions/435410

A Lie monoid is a monoid equipped with a smooth manifold structure (possibly with boundary)
such that the monoid multiplication is smooth. The question asks:

  Do non-parallelizable Lie monoids exist?

We formalize the affirmative answer in its strong form (requiring a connected, Hausdorff,
second-countable smooth manifold without boundary, and ruling out even a global continuous
vector-bundle trivialization of its tangent bundle): there exist `n : ℕ` and a connected,
Hausdorff, second-countable smooth `n`-manifold `M` modeled on `Fin n → ℝ`, equipped with a
monoid structure whose multiplication `M × M → M` is `C^∞` smooth, such that `TangentBundle`
admits no global vector-bundle trivialization over `Set.univ`.

Disclosure: The question's author later posted an accepted answer (answer 516128) noting that
the open Möbius strip `(S¹ × ℝ) / ((z, t) ~ (-z, -t))` (equivalently
`(ℝ × ℝ) / ((x, y) ~ (x + k, (-1)^k y))`) with `[z, t] * [w, s] = [z * w, t * s]` is a
connected smooth non-orientable (hence non-parallelizable) Lie monoid.
-/

namespace OMA.S_mo_435410

open scoped Manifold ContDiff

/-- A smooth manifold `M` modeled on `Fin n → ℝ` is parallelizable if its tangent bundle
admits a global linear trivialization over all of `M`. -/
def IsParallelizable (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (modelWithCornersSelf ℝ (Fin n → ℝ)) ∞ M] : Prop :=
  ∃ (T : Bundle.Trivialization (Fin n → ℝ)
      (Bundle.TotalSpace.proj : TangentBundle (modelWithCornersSelf ℝ (Fin n → ℝ)) M → M)),
    T.baseSet = Set.univ ∧ T.IsLinear ℝ

/-- There exists a connected, Hausdorff, second-countable smooth Lie monoid whose tangent
bundle is not globally trivializable. -/
theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (Fin n → ℝ) M)
      (_ : IsManifold (modelWithCornersSelf ℝ (Fin n → ℝ)) ∞ M)
      (_ : Monoid M),
      ContMDiff
        ((modelWithCornersSelf ℝ (Fin n → ℝ)).prod (modelWithCornersSelf ℝ (Fin n → ℝ)))
        (modelWithCornersSelf ℝ (Fin n → ℝ)) ∞
        (fun p : M × M => p.1 * p.2) ∧
      ¬ IsParallelizable n M := by
  sorry

end OMA.S_mo_435410
