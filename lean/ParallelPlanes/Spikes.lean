-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc
public import ParallelPlanes.Triangles

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- A light interval in degrees and the corresponding range of normals. -/
def OpenArc (a b q : ℝ) := ∃ m : ℤ, a < q + m * 360 ∧ q + m * 360 < b

def PlanarUnitSupport (A : Set Plane) (x u : Plane) :=
  ‖u‖ = 1 ∧ ∀ y ∈ A, inner ℝ u y ≤ inner ℝ u x

def spike (a b : ℝ) : Plane :=
  (Real.cos (degToRad ((180-(b-a))/2)))⁻¹ • unitVecDeg ((a+b)/2-180)

def spiked (S : Set Plane) : Set Plane :=
  convexHull ℝ (Metric.closedBall (0 : Plane) 1 ∪ S)

def SeparatedArcs {ι : Type} (a b : ι → ℝ) :=
  (∀ i, a i < b i ∧ b i < a i + 180) ∧
    ∀ i j, i ≠ j → ∀ m : ℤ, a i ≤ b j + m * 360 - 180 ∨ a j + m * 360 ≤ b i - 180

end ParallelPlanes
