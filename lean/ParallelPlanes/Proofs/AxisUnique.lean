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

private lemma leftForm_unitVecDeg (a θ : ℝ) :
    leftForm a (unitVecDeg θ) = Real.sin (degToRad (θ - a)) := by
  have h0 : ∀ t, unitVecDeg t 0 = Real.cos (degToRad t) := fun t => by simp [unitVecDeg]
  have h1 : ∀ t, unitVecDeg t 1 = Real.sin (degToRad t) := fun t => by simp [unitVecDeg]
  rw [degToRad_sub, Real.sin_sub]
  change unitVecDeg a 0 * unitVecDeg θ 1 - unitVecDeg a 1 * unitVecDeg θ 0 = _
  rw [h0 a, h1 θ, h1 a, h0 θ]
  ring

theorem axis_unique {p q : ℝ} (hl : p < q) (hr : q < p+180)
    {x y : Plane} (hp : leftForm p x = leftForm p y) (hq : leftForm q x = leftForm q y) :
    x = y := by
  have hpos : 0 < degToRad (q - p) := by
    unfold degToRad
    exact mul_pos (sub_pos.mpr hl) (div_pos Real.pi_pos (by norm_num))
  have hlt : degToRad (q - p) < Real.pi := by
    unfold degToRad
    have h1 : q - p < 180 := by linarith
    calc (q - p) * (Real.pi / 180)
        < 180 * (Real.pi / 180) := mul_lt_mul_of_pos_right h1 (div_pos Real.pi_pos (by norm_num))
      _ = Real.pi := by ring
  have hsin : Real.sin (degToRad (q - p)) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  have hfp_ne : leftForm p ≠ 0 := by
    intro h0
    have hval : leftForm p (unitVecDeg q) = 0 := by
      rw [h0, LinearMap.zero_apply]
    rw [leftForm_unitVecDeg] at hval
    exact hsin hval
  obtain ⟨v, _, _, hv_span⟩ := axis_kernel_generator (leftForm p) hfp_ne
  have hup_ker : leftForm p (unitVecDeg p) = 0 := by
    rw [leftForm_unitVecDeg, sub_self]
    simp [degToRad]
  obtain ⟨s, hs⟩ := hv_span (unitVecDeg p) hup_ker
  have hqv_ne : leftForm q v ≠ 0 := by
    intro hqv
    have h1 : leftForm q (unitVecDeg p) = 0 := by
      rw [← hs, map_smul, smul_eq_mul, hqv, mul_zero]
    rw [leftForm_unitVecDeg] at h1
    have h2 : degToRad (p - q) = -degToRad (q - p) := by
      unfold degToRad
      ring
    rw [h2, Real.sin_neg, neg_eq_zero] at h1
    exact hsin h1
  have hpz : leftForm p (x - y) = 0 := by
    rw [map_sub, hp, sub_self]
  have hqz : leftForm q (x - y) = 0 := by
    rw [map_sub, hq, sub_self]
  obtain ⟨t, ht⟩ := hv_span (x - y) hpz
  rw [← ht, map_smul, smul_eq_mul] at hqz
  have ht0 : t = 0 := (mul_eq_zero.mp hqz).resolve_right hqv_ne
  have hxy : x - y = 0 := by
    simp [← ht, ht0]
  exact sub_eq_zero.mp hxy

end ParallelPlanes
