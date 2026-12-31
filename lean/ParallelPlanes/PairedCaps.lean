-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Seven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Linear separation of the two cones in the common planar coordinates. -/
def Blocks (A : Set Z) (x : Z) (M : Set Z) (y : Z) : Prop :=
  ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧
    (∀ z ∈ A, s*z.1+t*z.2 ≤ s*x.1+t*x.2) ∧
    ∀ z ∈ M, s*y.1+t*y.2 ≤ s*z.1+t*z.2

def ThirdCorner (A M : Set Z) (a X h l : ℝ) : Prop :=
  (Blocks A (l,-h) M (a,0) ∧ Blocks A (l,-h) M (a+1,0)) ∨
  (Blocks A (0,0) M (0,a+1) ∧ Blocks A (X,0) M (0,a+1))

def EndShape (A M : Set Z) (a X h l r : ℝ) : Prop :=
  Cap A X h l r ∧ ThirdCorner A M a X h l ∧
    ((a = 0 ∧ h ≤ 1 ∧ ∃ z ∈ M, 1 < z.1 + z.2) ∨
     (0 < a ∧ X = 1 ∧ h ≤ l ∧ (l = h → a+1 ≤ h)))

end ParallelPlanes
