-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def Pole (B : Set Plane) (f : Plane →ₗ[ℝ] ℝ) (p : Plane) : Prop :=
  (∀ q ∈ B, f q ≤ f p) ∨ (∀ q ∈ B, f p ≤ f q)

def otherCorner (c : Z) : Z := (1-c.1,1-c.2)

def cutAcross (K : Set (Space 2)) (c : Z) : Prop :=
  if c.1 = c.2 then Crosses K (fun z => z.1 - z.2)
  else Crosses K (fun z => z.1 + z.2 - 1)

end ParallelPlanes
