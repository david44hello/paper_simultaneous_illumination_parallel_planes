-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.Witnesses

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def leftForm (a : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun x := unitVecDeg a 0 * x 1 - unitVecDeg a 1 * x 0
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

def TriBody (f g : Plane →ₗ[ℝ] ℝ) : Set Plane :=
  {x | 0 ≤ f x ∧ 0 ≤ g x ∧ f x + g x ≤ 1}

def AnglePair (f g : Plane →ₗ[ℝ] ℝ) (a l : ℝ) : Prop :=
  ∀ θ, (0 < f (unitVecDeg θ) ∧ 0 < g (unitVecDeg θ)) ↔
    ∃ m : ℤ, a < θ + m * 360 ∧ θ + m * 360 < a+l

def AngularVertex (K : Set Plane) (a l : ℝ) : Prop :=
  ∃ x ∈ frontier K, ∀ θ, Illuminates K (unitVecDeg θ) x ↔
    ∃ m : ℤ, a < θ + m * 360 ∧ θ + m * 360 < a+l

def Realizes (K : Set Plane) (a p : ℝ) : Prop :=
  IsConvexBody K ∧ HasMinLightAngle K p ∧
    AngularVertex K a p ∧ AngularVertex K (a+180-p) p ∧ AngularVertex K (a+180+p) (180-2*p)

end ParallelPlanes
