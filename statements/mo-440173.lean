import Mathlib

/-!
# Interpreting NF(U) in NF(U)-0 via permutation and quotient-like membership shifts

Source: https://mathoverflow.net/questions/440173 (Zuhair).
Credit: @n1stal. Follows the accepted answer (https://mathoverflow.net/a/515966).

Given a membership structure `(V, mem)` with an injection `h : V → V` avoiding a
distinguished element `e : V` (as furnished in `NF` and `NF-0` by Quine-Rosser pairs
`x ↦ (x, 1)` or the Frege successor on natural numbers), the minimal `h`-closed subset
containing `e` yields an explicit bijection `j : V ≃ {x : V // x ≠ e}` that shifts
along the orbit `e, h e, h (h e), ...` and fixes all other elements.

Using this bijection:
1. From an `NF` structure `(V, mem)` with empty set `e` and extensionality, the
   shifted membership `y ∈_j x ↔ y ∈ j x` yields a model of `NF-0` (extensional,
   every set nonempty, at least two sets, and every nonempty definable set still
   represented).
2. Conversely, from an `NF-0` structure `(V, mem)` (extensional, every set nonempty)
   with an injection `h` avoiding a chosen element `K`, the back-shifted membership
   `x ∈_{-J} y ↔ ∃ z, J z = y ∧ x ∈ z` interprets `NF`: it is extensional, `K` is an
   empty set, and every predicate (empty or `mem`-represented) is represented.
3. For `NFU`: collapsing all empty objects onto a universal set `u` via `f` gives
   `y ∈_f x ↔ y ∈ f x`, satisfying `NFU-0` (every object nonempty, universal set `u`,
   and extensionality for non-universal objects). Conversely, from an `NFU-0`
   structure with a universal set `u` and extensionality for non-universal objects,
   restricting to `S = {z | z = u ∨ ∃ y, ¬ mem y z}` via
   `x ∈_{-F} y ↔ y ∈ S ∧ x ∈ y` turns every other universal object into an empty
   urelement and yields a model of `NFU` (extensionality for all nonempty objects,
   universal set `u`, and every non-universal `mem`-set preserved).
-/

namespace OMA.S_mo_440173

/-- Extensionality for a membership relation on `V`. -/
def Extensional {V : Type*} (mem : V → V → Prop) : Prop :=
  ∀ a b : V, (∀ y : V, mem y a ↔ mem y b) → a = b

/-- Weakened extensionality for `NFU`: nonempty objects with the same elements are equal. -/
def NonemptyExtensional {V : Type*} (mem : V → V → Prop) : Prop :=
  ∀ a b : V, (∃ y : V, mem y a) → (∀ y : V, mem y a ↔ mem y b) → a = b

/-- Weakened extensionality for `NFU-0`: non-universal objects with the same elements are equal. -/
def NonUnivExtensional {V : Type*} (mem : V → V → Prop) : Prop :=
  ∀ a b : V, (∃ y : V, ¬ mem y a) → (∀ y : V, mem y a ↔ mem y b) → a = b

/-- Every object has at least one element. -/
def AllNonempty {V : Type*} (mem : V → V → Prop) : Prop :=
  ∀ x : V, ∃ y : V, mem y x

/-- `e` is empty under `mem`. -/
def IsEmptySet {V : Type*} (mem : V → V → Prop) (e : V) : Prop :=
  ∀ y : V, ¬ mem y e

/-- `u` is a universal set under `mem`. -/
def IsUnivSet {V : Type*} (mem : V → V → Prop) (u : V) : Prop :=
  ∀ y : V, mem y u

/-- `P` is represented (coded) by some element under `mem`. -/
def Coded {V : Type*} (mem : V → V → Prop) (P : V → Prop) : Prop :=
  ∃ s : V, ∀ y : V, mem y s ↔ P y

/-- Minimal `h`-closed subset containing `e`, i.e., the forward orbit `{h^[n] e | n : ℕ}`. -/
def orbit {V : Type*} (e : V) (h : V → V) : Set V :=
  {x | ∃ n : ℕ, h^[n] e = x}

/-- Forward shift along the orbit of `e` under `h`, fixing all elements outside the orbit. -/
noncomputable def shiftMap {V : Type*} (e : V) (h : V → V) (x : V) : V :=
  open Classical in
  if x ∈ orbit e h then h x else x

/-- Shifted membership `y ∈_j x ↔ y ∈ j x` for `NF → NF-0`. -/
def memForward {V : Type*} (mem : V → V → Prop) (j : V → V) (y x : V) : Prop :=
  mem y (j x)

/-- Back-shifted membership `x ∈_{-J} y ↔ ∃ z, J z = y ∧ x ∈ z` for `NF-0 → NF`. -/
def memBackward {V : Type*} (mem : V → V → Prop) (J : V → V) (x y : V) : Prop :=
  ∃ z : V, J z = y ∧ mem x z

/-- Collapse empty objects onto `u` for `NFU → NFU-0`. -/
noncomputable def collapseEmpty {V : Type*} (mem : V → V → Prop) (u x : V) : V :=
  open Classical in
  if ∃ y : V, mem y x then x else u

/-- Membership for `NFU-0 → NFU`, keeping `u` and all non-universal sets and emptying
all other universal objects. -/
def memNFUFromNFU0 {V : Type*} (mem : V → V → Prop) (u x y : V) : Prop :=
  (y = u ∨ ∃ w : V, ¬ mem w y) ∧ mem x y

/-- Both directions of the permutation interpretation between `NF` and `NF-0` and
the collapse/restriction interpretation between `NFU` and `NFU-0`. -/
theorem main :
    (∀ (V : Type*) (e : V) (h : V → V), Function.Injective h → (∀ x, h x ≠ e) →
      Function.Injective (shiftMap e h) ∧
      Set.range (shiftMap e h) = {x : V | x ≠ e}) ∧
    (∀ (V : Type*) (mem : V → V → Prop) (e : V) (h : V → V),
      Extensional mem → IsEmptySet mem e → Function.Injective h → (∀ x, h x ≠ e) →
      let mem' := memForward mem (shiftMap e h)
      Extensional mem' ∧ AllNonempty mem' ∧ (∃ a b : V, a ≠ b) ∧
      ∀ P : V → Prop, (∃ y, P y) → Coded mem P → Coded mem' P) ∧
    (∀ (V : Type*) (mem : V → V → Prop) (K : V) (h : V → V),
      Extensional mem → AllNonempty mem → Function.Injective h → (∀ x, h x ≠ K) →
      let mem' := memBackward mem (shiftMap K h)
      Extensional mem' ∧ IsEmptySet mem' K ∧
      (∀ P : V → Prop, (∀ y, ¬ P y) → Coded mem' P) ∧
      (∀ P : V → Prop, Coded mem P → Coded mem' P)) ∧
    (∀ (V : Type*) (mem : V → V → Prop) (u : V),
      Nonempty V → NonemptyExtensional mem → IsUnivSet mem u →
      let mem' := memForward mem (collapseEmpty mem u)
      AllNonempty mem' ∧ IsUnivSet mem' u ∧ NonUnivExtensional mem' ∧
      ∀ P : V → Prop, (∃ y, P y) → Coded mem P → Coded mem' P) ∧
    (∀ (V : Type*) (mem : V → V → Prop) (u : V),
      AllNonempty mem → NonUnivExtensional mem → IsUnivSet mem u →
      let mem' := memNFUFromNFU0 mem u
      NonemptyExtensional mem' ∧ IsUnivSet mem' u ∧
      (∀ w : V, w ≠ u → IsUnivSet mem w → IsEmptySet mem' w) ∧
      ∀ P : V → Prop, (∃ y, ¬ P y) → Coded mem P → Coded mem' P) := by
  sorry

end OMA.S_mo_440173
