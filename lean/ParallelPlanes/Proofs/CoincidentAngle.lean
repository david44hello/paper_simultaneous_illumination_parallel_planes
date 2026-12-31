-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Spikes

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A S : Set Plane} {x u : Plane} {a b q : ℝ}

theorem coincident_angle (he : unitVecDeg a = unitVecDeg b) :
    ∃ m : ℤ, a = b + m * 360 := by
  have hcos : Real.cos (degToRad (a - b)) = 1 := by
    calc
      Real.cos (degToRad (a - b)) = inner ℝ (unitVecDeg a) (unitVecDeg b) :=
        (unitVecDeg_inner a b).symm
      _ = inner ℝ (unitVecDeg b) (unitVecDeg b) := by rw [he]
      _ = Real.cos (degToRad (b - b)) := unitVecDeg_inner b b
      _ = 1 := by simp [degToRad]
  rw [Real.cos_eq_one_iff] at hcos
  obtain ⟨m, hm⟩ := hcos
  rw [degToRad] at hm
  try push_cast at hm
  refine ⟨m, ?_⟩
  have hmul : (a - b - (m : ℝ) * 360) * Real.pi = 0 := by
    first
    | linear_combination (180 : ℝ) * hm
    | linear_combination (-180 : ℝ) * hm
  have hsub : a - b - (m : ℝ) * 360 = 0 :=
    (mul_eq_zero.mp hmul).resolve_right Real.pi_ne_zero
  linarith

end ParallelPlanes
