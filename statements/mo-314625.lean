import Mathlib

/-!
# MathOverflow 314625 — spatial realization of the Gelfand spectrum

https://mathoverflow.net/questions/314625

We use spatial isomorphism modulo null sets of the completed probability spaces.
Index the real algebra by I, with representatives f i on X and Gelfand
transforms g i on S. Compatibility is individual almost-everywhere equality
under pullback, equivalently preservation of the corresponding integrals on
all measurable sets. No simultaneous choice of exceptional null set is presumed.

Here is a compact-set criterion. Choose evaluations in the character space
realizing the representatives almost everywhere with the induced law and
separating points on a conull domain. There one needs only the null-image
property and a positive compact subset in the image of each positive measurable
set. The equivalence works for arbitrary families, so no presentation of A
or separability of its spectrum is required.

The second assertion gives the obstruction for the full real L∞ on the
Lebesgue interval, in terms of just the data of its spectrum used in the proof.
The identity coordinate separates points. Its lower-cut indicators are
idempotents, hence their Gelfand transforms are indicators of clopen sets.
The induced measure has full support since a nonnegative nonzero continuous
function represents a nonzero positive L∞ class. This applies to every such
spectral realization, even for an arbitrary diffuse probability space with
an injective real coordinate. Thus point separation does not suffice.
-/

namespace OMA.S_mo_314625

open MeasureTheory Set TopologicalSpace

variable {X S I : Type} [MeasurableSpace X] [TopologicalSpace S] [MeasurableSpace S]

def Evaluations (m : Measure X) (μ : Measure S) (f : I → X → ℝ)
    (g : I → C(S, ℝ)) (D : Set X) (F : X → S) : Prop :=
  MeasurableSet D ∧ (∀ᵐ x ∂m, x ∈ D) ∧ InjOn F D ∧
  Measurable F ∧ (∀ B, MeasurableSet B → m (F ⁻¹' B) = μ B) ∧
  ∀ i, ∀ᵐ x ∂m, g i (F x) = f i x

def Spatial (m : Measure X) (μ : Measure S) (f : I → X → ℝ) (g : I → C(S, ℝ)) : Prop :=
  ∃ D F, Evaluations m μ f g D F ∧
    ∀ E ⊆ D, MeasurableSet E → MeasurableSet (F '' E) ∧ μ (F '' E) = m E

def Criterion (m : Measure X) (μ : Measure S) (f : I → X → ℝ) (g : I → C(S, ℝ)) : Prop :=
  ∃ D F, Evaluations m μ f g D F ∧
    (∀ N ⊆ D, m N = 0 → μ (F '' N) = 0) ∧
    ∀ E ⊆ D, MeasurableSet E → 0 < m E →
      ∃ K ⊆ F '' E, IsCompact K ∧ 0 < μ K

theorem main :
    ∀ (X S I : Type) [MeasurableSpace X] [TopologicalSpace S] [T2Space S]
      [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
      (m : Measure X) (μ : Measure S) [IsProbabilityMeasure m] [IsProbabilityMeasure μ]
      [m.IsComplete] [μ.IsComplete] [μ.InnerRegular] (f : I → X → ℝ) (g : I → C(S, ℝ)),
      (Spatial m μ f g ↔ Criterion m μ f g) ∧
      (∀ [NullSingletonClass m] [μ.IsOpenPosMeasure] (i : I),
        Function.Injective (f i) →
        (∀ r : ℝ, ∃ (j : I) (U : Clopens S),
          (∀ᵐ x ∂m, f j x = 1 ↔ f i x < r) ∧ (∀ s, g j s = 1 ↔ s ∈ U)) →
        ¬ Spatial m μ f g) := by sorry

end OMA.S_mo_314625
