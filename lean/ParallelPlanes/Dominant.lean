-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Obstruction
public import ParallelPlanes.Sliding

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def ChordBound (A : Set Plane) (f : Plane →ₗ[ℝ] ℝ) (r : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, f y - f x ≤ r

/-- The support slab along a longest exposed end chord controls
the same width in all three sections. -/
def Dominant (A M W : Set Plane) :=
  ∀ x y g, LongEdge A x y g → ∃ f : Plane →ₗ[ℝ] ℝ,
    f x < f y ∧ ChordBound A f (f y-f x) ∧
    ChordBound M f (f y-f x) ∧ ChordBound W f (f y-f x)

structure HardEnd (A M W : Set Plane) : Prop where
  body : IsConvexBody A
  nonbox : ¬ IsParallelotope A
  ob : Obstruction A M
  wide : Dominant A M W

structure HardTriple (A M W : Set Plane) : Prop where
  body : IsConvexBody M
  nonbox : ¬ IsParallelotope M
  left : HardEnd A M W
  right : HardEnd W M A
  mix : Straddles A M W

end ParallelPlanes
