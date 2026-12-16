import Mathlib

/-!
# Geometric degree-realization reduction from distance-2 grid matchings

Source: https://mathoverflow.net/questions/228441 (user35593).
Credit: @n1stal. Formalizes the geometric gadget reduction in the accepted answer
(https://mathoverflow.net/a/516761), reducing noncrossing perfect matching in a
distance-2 even-parity grid graph (Demaine-Löffler-Schmidt, Comput. Geom. 110
(2023), 101949) to plane straight-line graph realization with prescribed degrees
in `{0, 1}`.

Let `V` be a finite set of even-parity integer lattice points `(a, b) ∈ ℤ²` with
`Even (a + b)`, and let the permitted edges `E` be the pairs `{u, v} ⊆ V` at
Euclidean distance `2` (squared distance `4`).
1. No permitted open edge contains any even-parity lattice point in its interior.
2. There exists a finite set `B` of auxiliary degree-0 points disjoint from `V`
   and from every closed permitted edge segment, with `B.card ≤ V.card ^ 2`, such
   that every non-permitted pair `{u, v} ⊆ V` has some point of `V ∪ B` in its
   open segment.
3. Consequently, `(V, E)` admits a noncrossing perfect matching if and only if
   `V ∪ B` admits a plane straight-line graph (edges pairwise disjoint in their
   closed segments except at shared endpoints, and no vertex of `V ∪ B` in the
   open interior of any edge) realizing degree `1` on `V` and degree `0` on `B`.
-/

namespace OMA.S_mo_228441

abbrev Point := ℝ × ℝ

/-- Linear interpolation between two points in the plane. -/
noncomputable def atParam (p q : Point) (t : ℝ) : Point :=
  (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2))

/-- Relative interior (open line segment) between `p` and `q`. -/
def openSeg (p q : Point) : Set Point :=
  {x | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = atParam p q t}

/-- Closed line segment between `p` and `q`. -/
def closedSeg (p q : Point) : Set Point :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = atParam p q t}

/-- Squared Euclidean distance between two points. -/
noncomputable def distSq (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Even-parity integer lattice point `(a, b) ∈ ℤ²` with `Even (a + b)`. -/
def IsEvenGridPoint (p : Point) : Prop :=
  ∃ a b : ℤ, Even (a + b) ∧ p = ((a : ℝ), (b : ℝ))

/-- A permitted distance-2 edge between two vertices of `V`. -/
def IsDist2Edge (V : Finset Point) (e : Sym2 Point) : Prop :=
  ∃ u v : Point, u ∈ V ∧ v ∈ V ∧ distSq u v = 4 ∧ e = s(u, v)

/-- Two distinct edges are noncrossing: their closed segments meet only at shared endpoints. -/
def NoncrossingPair (u₁ v₁ u₂ v₂ : Point) : Prop :=
  ∀ x : Point, x ∈ closedSeg u₁ v₁ → x ∈ closedSeg u₂ v₂ →
    (x = u₁ ∨ x = v₁) ∧ (x = u₂ ∨ x = v₂)

/-- A set `M` of edges is a noncrossing perfect matching of the distance-2 grid graph on `V`. -/
def IsDist2NoncrossingMatching (V : Finset Point) (M : Finset (Sym2 Point)) : Prop :=
  (∀ e ∈ M, IsDist2Edge V e) ∧
  (∀ v ∈ V, (M.filter (fun e => v ∈ e)).card = 1) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    ∀ u₁ v₁ u₂ v₂, e₁ = s(u₁, v₁) → e₂ = s(u₂, v₂) →
      Disjoint (closedSeg u₁ v₁) (closedSeg u₂ v₂))

/-- A plane straight-line graph `H` on vertex set `W` realizing prescribed degree function `deg`. -/
def IsPlaneDegreeRealization (W : Finset Point) (deg : Point → ℕ)
    (H : Finset (Sym2 Point)) : Prop :=
  (∀ e ∈ H, ∃ u v : Point, u ∈ W ∧ v ∈ W ∧ u ≠ v ∧ e = s(u, v)) ∧
  (∀ w ∈ W, (H.filter (fun e => w ∈ e)).card = deg w) ∧
  (∀ e ∈ H, ∀ u v : Point, e = s(u, v) → ∀ w ∈ W, w ∉ openSeg u v) ∧
  (∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ →
    ∀ u₁ v₁ u₂ v₂, e₁ = s(u₁, v₁) → e₂ = s(u₂, v₂) → NoncrossingPair u₁ v₁ u₂ v₂)

/-- The geometric degree-realization reduction from distance-2 grid perfect matching
to `{0, 1}`-degree plane straight-line graph realization. -/
theorem main :
    (∀ u v w : Point, IsEvenGridPoint u → IsEvenGridPoint v → IsEvenGridPoint w →
      distSq u v = 4 → w ∉ openSeg u v) ∧
    ∀ V : Finset Point, (∀ v ∈ V, IsEvenGridPoint v) →
      ∃ B : Finset Point,
        Disjoint V B ∧
        B.card ≤ V.card ^ 2 ∧
        (∀ u ∈ V, ∀ v ∈ V, distSq u v = 4 → ∀ b ∈ B, b ∉ closedSeg u v) ∧
        (∀ u ∈ V, ∀ v ∈ V, u ≠ v → distSq u v ≠ 4 → ∃ w ∈ V ∪ B, w ∈ openSeg u v) ∧
        ((∃ M : Finset (Sym2 Point), IsDist2NoncrossingMatching V M) ↔
          ∃ H : Finset (Sym2 Point),
            IsPlaneDegreeRealization (V ∪ B) (fun w => if w ∈ V then 1 else 0) H) := by
  sorry

end OMA.S_mo_228441
