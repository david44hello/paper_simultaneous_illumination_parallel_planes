-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arms
public import ParallelPlanes.Dominant

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- The four corners of a rectangle of support values are attained. -/
def RectangleContacts (D : Set Z) :=
  ∃ (f g : Z →ₗ[ℝ] ℝ) (a b c d : ℝ), a < b ∧ c < d ∧
    (∀ z ∈ D, a ≤ f z ∧ f z ≤ b ∧ c ≤ g z ∧ g z ≤ d) ∧
    (∀ x ∈ ({a,b} : Set ℝ), ∀ y ∈ ({c,d} : Set ℝ), ∃ z ∈ D, f z = x ∧ g z = y)

def StripCap (D : Set Z) (X : ℝ) :=
  IsConvexBody D ∧ 1 ≤ X ∧ (0,0) ∈ D ∧ (X,0) ∈ D ∧
  (∀ z ∈ D, z.2 ≤ 0) ∧ (∃ s : ℝ, ∀ z ∈ D, 0 ≤ z.1+s*z.2 ∧ z.1+s*z.2 ≤ X) ∧
    ¬ RectangleContacts D

def chartAt (L : Plane ≃ₗ[ℝ] Z) (p : Plane) : Plane ≃ᵃ[ℝ] Z :=
  (AffineEquiv.constVAdd ℝ Plane (-p)).trans L.toAffineEquiv

end ParallelPlanes
