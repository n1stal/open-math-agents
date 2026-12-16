import Mathlib

/-!
# Projective duality for plane straight-line graphs

Source: https://mathoverflow.net/questions/164362 (domotorp).
Credit: @n1stal. Application from the accepted answer, citing B. Chazelle,
Filtering Search: A New Approach to Query-Answering, §4.3.

We give the dual description and its use for ordered intersection reporting.
Dual points are homogeneous line coefficients (a,b,c). The zero triple may
be included in homogeneous tests since it satisfies them identically.
A dual line is a pencil through a finite point or a point at infinity.
In a cell we keep the orientation, so coefficients are considered up to
positive scaling and the positive direction along the line is (-b,a).
-/

namespace OMA.S_mo_164362

abbrev Point := ℝ × ℝ
abbrev Edge := Point × Point
abbrev Coeff := ℝ × ℝ × ℝ

noncomputable def side (l : Coeff) (p : Point) : ℝ := l.1 * p.1 + l.2.1 * p.2 + l.2.2

noncomputable def along (l : Coeff) (p : Point) : ℝ := -l.2.1 * p.1 + l.1 * p.2

noncomputable def atParam (e : Edge) (t : ℝ) : Point :=
  (e.1.1 + t * (e.2.1 - e.1.1), e.1.2 + t * (e.2.2 - e.1.2))

def wedge (e : Edge) : Set Coeff := {l | side l e.1 * side l e.2 ≤ 0}

def dual (p : Point) : Set Coeff := {l | side l p = 0}

def atInfinity (v : Point) : Set Coeff := {l | l.1 * v.1 + l.2.1 * v.2 = 0}

def hits (l : Coeff) (e : Edge) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, side l (atParam e t) = 0

def beforeOn (l : Coeff) (e f : Edge) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Set.Icc (0 : ℝ) 1,
    side l (atParam e t) = 0 ∧ side l (atParam f u) = 0 ∧
    along l (atParam e t) < along l (atParam f u)

/-- Edges may share endpoints. Only disjointness of relative interiors is needed. -/
def noncrossing {n : ℕ} (E : Fin n → Edge) : Prop :=
  ∀ i j, i ≠ j → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
    atParam (E i) t ≠ atParam (E j) u

/-- Dual wedges encode exactly the query lines hitting each edge and recover the
edges by whole-line containment. Away from the vertex lines a dual line belongs
to at most one wedge. Every connected part of an oriented arrangement cell
admits one fixed answer to both the membership and the ordering queries. -/
theorem main :
    (∀ e : Edge, ∀ l : Coeff, l ∈ wedge e ↔ hits l e) ∧
    (∀ e : Edge, e.1 ≠ e.2 → ∀ p : Point,
      dual p ⊆ wedge e ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, atParam e t = p) ∧
    (∀ e : Edge, ∀ v : Point, v ≠ 0 → ¬ atInfinity v ⊆ wedge e) ∧
    ∀ (n : ℕ) (E : Fin n → Edge), (∀ i, (E i).1 ≠ (E i).2) → noncrossing E →
      (∀ p : Point, (∀ i, p ≠ (E i).1 ∧ p ≠ (E i).2) →
        ∀ i j, dual p ⊆ wedge (E i) → dual p ⊆ wedge (E j) → i = j) ∧
      ∀ C : Set Coeff, IsPreconnected C →
        (∀ l ∈ C, l.1 ≠ 0 ∨ l.2.1 ≠ 0) →
        (∀ l ∈ C, ∀ i, l ∉ dual (E i).1 ∧ l ∉ dual (E i).2) →
        ∀ l ∈ C, ∀ m ∈ C,
          (∀ i, hits l (E i) ↔ hits m (E i)) ∧
          (∀ i j, beforeOn l (E i) (E j) ↔ beforeOn m (E i) (E j)) := by sorry

end OMA.S_mo_164362
