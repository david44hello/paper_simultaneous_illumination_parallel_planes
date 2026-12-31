-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- A parallel section can be moved piecewise into the interior of a
second section by a finite list of translations. -/
def Slides (A M : Set Plane) (j : ℕ) : Prop :=
  ∃ U : Finset Plane, U.card ≤ j ∧ ∀ x ∈ A, ∃ u ∈ U, x + u ∈ interior M

def Fits (A M : Set Plane) : Prop := ∃ u : Plane, ∀ x ∈ A, x + u ∈ M

def SameShift (A M : Set Plane) : Prop := ∃ u : Plane, (fun x => x + u) '' A = M

/-- Barycentric coordinates adapted to a planar triangle. -/
def TriangleChart (M : Set Plane) : Prop :=
  ∃ (o : Plane) (f g : Plane →ₗ[ℝ] ℝ), (∀ a b : ℝ, ∃ x, f x = a ∧ g x = b) ∧
    ∀ z, z ∈ M ↔ 0 ≤ f (z-o) ∧ 0 ≤ g (z-o) ∧ f (z-o) + g (z-o) ≤ 1

def Straddles (A M W : Set Plane) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = 1 ∧ ∀ x ∈ A, ∀ y ∈ W, a • x + b • y ∈ M

end ParallelPlanes
