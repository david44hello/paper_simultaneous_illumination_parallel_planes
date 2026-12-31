-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Polygon

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem support_angle (g : Plane →ₗ[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ q ∈ Ico (0 : ℝ) 360, ∃ r : ℝ, 0 < r ∧ ∀ x, g x = -r * leftForm q x := by
  let e0 : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
  let e1 : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)
  have hdecomp : ∀ x : Plane, x = x 0 • e0 + x 1 • e1 := by
    intro x
    ext i
    fin_cases i <;> simp [e0, e1]
  have hgx : ∀ x : Plane, g x = g e0 * x 0 + g e1 * x 1 := by
    intro x
    conv_lhs => rw [hdecomp x]
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  let v : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -g e1 else g e0)
  have hv : v ≠ 0 := by
    intro hv0
    apply hg
    ext x
    have h0 : g e1 = 0 := by
      have h := congr_arg (fun w : Plane => w 0) hv0
      simp [v] at h
      linarith
    have h1 : g e0 = 0 := by
      have h := congr_arg (fun w : Plane => w 1) hv0
      simpa [v] using h
    rw [hgx x, h1, h0]
    simp
  let r : ℝ := ‖v‖
  have hr : 0 < r := norm_pos_iff.mpr hv
  let u : Plane := r⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨q, hq, huq⟩ := exists_angle_unitVecDeg hu
  refine ⟨q, hq, r, hr, fun x => ?_⟩
  have hu0 : unitVecDeg q 0 = r⁻¹ * (-g e1) := by
    rw [← huq]
    simp [u, v]
  have hu1 : unitVecDeg q 1 = r⁻¹ * g e0 := by
    rw [← huq]
    simp [u, v]
  rw [hgx x]
  change g e0 * x 0 + g e1 * x 1 = -r * (unitVecDeg q 0 * x 1 - unitVecDeg q 1 * x 0)
  rw [hu0, hu1]
  calc g e0 * x 0 + g e1 * x 1
      = (r * r⁻¹) * (g e0 * x 0 + g e1 * x 1) := by rw [mul_inv_cancel₀ hr.ne', one_mul]
    _ = -r * (r⁻¹ * (-g e1) * x 1 - r⁻¹ * g e0 * x 0) := by ring

end ParallelPlanes
