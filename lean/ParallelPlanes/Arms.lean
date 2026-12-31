-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.PairedCaps

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Two coordinate axes chosen along the selected edges,
with the supporting lines at coordinate zero. -/
structure Arms (M : Set Z) (a b : ℝ) : Prop where
  body : IsConvexBody M
  orthant : ∀ z ∈ M, 0 ≤ z.1 ∧ 0 ≤ z.2
  left : (a,0) ∈ M
  right : (a+1,0) ∈ M
  low : (0,b) ∈ M
  high : (0,b+1) ∈ M
  xstrip : ∃ s : ℝ, ∀ z ∈ M, a ≤ z.1+s*z.2 ∧ z.1+s*z.2 ≤ a+1
  ystrip : ∃ t : ℝ, ∀ z ∈ M, b ≤ z.2+t*z.1 ∧ z.2+t*z.1 ≤ b+1
  far : (a+1,b+1) ∉ M

/-- The middle contains a translate of the weighted Minkowski sum. -/
def MixZ (A M W : Set Z) : Prop :=
  ∃ (u v : ℝ) (p : Z), 0 < u ∧ 0 < v ∧ u+v=1 ∧
    ∀ x ∈ A, ∀ y ∈ W, p + u • x + v • y ∈ M

/-- A separated pair of projections onto the two selected supporting lines. -/
def OffsetControl (A : Set Z) (a h l : ℝ) : Prop :=
  l = h → (∀ z ∈ A, 0 ≤ z.1+z.2) → a+1 ≤ h

end ParallelPlanes
