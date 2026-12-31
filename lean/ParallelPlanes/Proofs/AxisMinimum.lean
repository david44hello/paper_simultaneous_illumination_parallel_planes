-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.AngleWedge
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma leftForm_unitVecDeg (p q : ℝ) :
    leftForm p (unitVecDeg q) = Real.sin (degToRad (q - p)) := by
  rw [degToRad_sub, Real.sin_sub]
  simp [leftForm, unitVecDeg]
  ring

private lemma unitVecDeg_add_180 (p : ℝ) :
    unitVecDeg (p + 180) = -unitVecDeg p := by
  ext i
  fin_cases i
  · change unitVecDeg (p + 180) 0 = (-unitVecDeg p) 0
    simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi]
  · change unitVecDeg (p + 180) 1 = (-unitVecDeg p) 1
    simp [unitVecDeg, degToRad_add, degToRad_180, Real.sin_add_pi]

private lemma mem_ker_leftForm_eq_smul (p : ℝ) {v : Plane} (hv : leftForm p v = 0) :
    ∃ t : ℝ, v = t • unitVecDeg p := by
  refine ⟨Real.cos (degToRad p) * v 0 + Real.sin (degToRad p) * v 1, ?_⟩
  have hker : Real.cos (degToRad p) * v 1 - Real.sin (degToRad p) * v 0 = 0 := by
    simpa [leftForm, unitVecDeg] using hv
  have hnorm : Real.cos (degToRad p) ^ 2 + Real.sin (degToRad p) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (degToRad p)
  have h0 : ∀ a : ℝ, (a • unitVecDeg p) 0 = a * Real.cos (degToRad p) := by
    intro a
    simp [unitVecDeg]
  have h1 : ∀ a : ℝ, (a • unitVecDeg p) 1 = a * Real.sin (degToRad p) := by
    intro a
    simp [unitVecDeg]
  ext i
  fin_cases i
  · change v 0 = ((Real.cos (degToRad p) * v 0 + Real.sin (degToRad p) * v 1) • unitVecDeg p) 0
    rw [h0]
    linear_combination -v 0 * hnorm - Real.sin (degToRad p) * hker
  · change v 1 = ((Real.cos (degToRad p) * v 0 + Real.sin (degToRad p) * v 1) • unitVecDeg p) 1
    rw [h1]
    linear_combination -v 1 * hnorm + Real.cos (degToRad p) * hker

theorem axis_minimum {A : Set Plane} (hA : IsConvexBody A) {z : Plane} (hz : z ∈ frontier A)
    {p q : ℝ} (hl : p < q) (hr : q < p+180) (hq : Illuminates A (unitVecDeg q) z)
    (h1 : ¬ Illuminates A (unitVecDeg p) z)
    (h2 : ¬ Illuminates A (unitVecDeg (p+180)) z) :
    ∀ y ∈ A, leftForm p z ≤ leftForm p y := by
  intro y hy
  by_contra hlt
  push_neg at hlt
  have hpos_dir : 0 < leftForm p (unitVecDeg q) := by
    rw [leftForm_unitVecDeg]
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · rw [degToRad]
      exact mul_pos (by linarith) (div_pos Real.pi_pos (by norm_num))
    · rw [degToRad]
      calc (q - p) * (Real.pi / 180)
          < 180 * (Real.pi / 180) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos Real.pi_pos (by norm_num))
        _ = Real.pi := by ring
  have hg : leftForm p ≠ 0 := by
    intro h0
    rw [h0, LinearMap.zero_apply] at hpos_dir
    exact lt_irrefl 0 hpos_dir
  obtain ⟨_, s, hs_pos, has⟩ := hq
  have ha : z + s • unitVecDeg q ∈ A := interior_subset has
  have hza : leftForm p z < leftForm p (z + s • unitVecDeg q) := by
    rw [map_add, map_smul, smul_eq_mul]
    linarith [mul_pos hs_pos hpos_dir]
  obtain ⟨v, hv_ne, hv_ker, hlights⟩ := axis_lights (leftForm p) hg
  have hv_lit : Illuminates A v z ∨ Illuminates A (-v) z :=
    hlights A hA (z + s • unitVecDeg q) ha y hy z hz hlt hza
  obtain ⟨t, rfl⟩ := mem_ker_leftForm_eq_smul p hv_ker
  have ht : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv_ne
    exact hv_ne rfl
  have hno : ∀ c : ℝ, c ≠ 0 → ¬ Illuminates A (c • unitVecDeg p) z := by
    intro c hc hlit
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have h' := illuminates_smul_pos (inv_pos.mpr (neg_pos.mpr hc_neg)) hlit
      have hvec : (-c)⁻¹ • (c • unitVecDeg p) = unitVecDeg (p + 180) := by
        rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_one_smul, unitVecDeg_add_180]
      rw [hvec] at h'
      exact h2 h'
    · have h' := illuminates_smul_pos (inv_pos.mpr hc_pos) hlit
      have hvec : c⁻¹ • (c • unitVecDeg p) = unitVecDeg p := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [hvec] at h'
      exact h1 h'
  rcases hv_lit with hlit | hlit
  · exact hno t ht hlit
  · rw [← neg_smul] at hlit
    exact hno (-t) (neg_ne_zero.mpr ht) hlit

end ParallelPlanes
