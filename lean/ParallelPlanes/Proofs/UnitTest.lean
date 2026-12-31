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

theorem unit_test (ha : IsConvexBody A) (hx : x ∈ frontier A) :
    Illuminates A (unitVecDeg q) x ↔
      ∀ u, PlanarUnitSupport A x u → inner ℝ u (unitVecDeg q) < 0 := by
  have hq : unitVecDeg q ≠ 0 := by
    intro h0
    have h1 := unitVecDeg_norm q
    rw [h0, norm_zero] at h1
    norm_num at h1
  rw [illuminates_iff_forall_outwardNormal_neg ha hx hq]
  constructor
  · intro h u hu
    let N : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun y => inner ℝ u y
        map_add' := fun y z => by rw [inner_add_right]
        map_smul' := fun c y => by simp [inner_smul_right] }
    have hN : IsOutwardNormal A x N := by
      refine ⟨ha.frontier_subset hx, ?_, hu.2⟩
      intro h0
      have hNu : N u = 0 := by rw [h0]; rfl
      have hiu : inner ℝ u u = 0 := hNu
      have hu0 : u = 0 := by
        rw [inner_self_eq_zero] at hiu
        exact hiu
      have h1 := hu.1
      rw [hu0, norm_zero] at h1
      norm_num at h1
    exact h N hN
  · intro h N hN
    let e0 : Plane := unitVecDeg 0
    let e1 : Plane := unitVecDeg 90
    have he0_norm : ‖e0‖ = 1 := unitVecDeg_norm 0
    have he1_norm : ‖e1‖ = 1 := unitVecDeg_norm 90
    have he01 : inner ℝ e0 e1 = 0 := by
      have h90 : degToRad (0 - 90) = -(Real.pi / 2) := by
        rw [degToRad_sub, degToRad_90]
        simp [degToRad]
      dsimp only [e0, e1]
      rw [unitVecDeg_inner, h90, Real.cos_neg]
      simp
    have he10 : inner ℝ e1 e0 = 0 := by
      have h90 : degToRad (90 - 0) = Real.pi / 2 := by
        rw [sub_zero, degToRad_90]
      dsimp only [e0, e1]
      rw [unitVecDeg_inner, h90]
      simp
    have he0_0 : e0 0 = 1 := by
      simp [e0, unitVecDeg, degToRad]
    have he0_1 : e0 1 = 0 := by
      simp [e0, unitVecDeg, degToRad]
    have he1_0 : e1 0 = 0 := by
      simp [e1, unitVecDeg, degToRad_90]
    have he1_1 : e1 1 = 1 := by
      simp [e1, unitVecDeg, degToRad_90]
    have hdecomp : ∀ y : Plane, y = y 0 • e0 + y 1 • e1 := fun y => by
      ext i
      fin_cases i
      · change y 0 = (y 0 • e0 + y 1 • e1) 0
        simp [he0_0, he1_0]
      · change y 1 = (y 0 • e0 + y 1 • e1) 1
        simp [he0_1, he1_1]
    let w : Plane := N e0 • e0 + N e1 • e1
    have hw : ∀ y : Plane, inner ℝ w y = N y := fun y => by
      have hy := hdecomp y
      calc
        inner ℝ w y = inner ℝ (N e0 • e0 + N e1 • e1) (y 0 • e0 + y 1 • e1) := by
          rw [← hy]
        _ = N (y 0 • e0 + y 1 • e1) := by
          simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            he0_norm, he1_norm, he01, he10]
          all_goals ring
        _ = N y := by
          rw [← hy]
    have hw0 : w ≠ 0 := by
      intro h0
      apply hN.2.1
      ext y
      rw [← hw y, h0, inner_zero_left]
      rfl
    have hn : 0 < ‖w‖ := by
      rw [norm_pos_iff]
      exact hw0
    let u : Plane := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hn)]
    have hu_inner : ∀ y : Plane, inner ℝ u y = ‖w‖⁻¹ * N y := fun y => by
      dsimp only [u]
      rw [inner_smul_left, hw y]
      simp
    have hu_supp : PlanarUnitSupport A x u := by
      refine ⟨hu_norm, fun y hy => ?_⟩
      rw [hu_inner y, hu_inner x]
      exact mul_le_mul_of_nonneg_left (hN.2.2 y hy) (inv_nonneg.mpr (le_of_lt hn))
    have hlt : inner ℝ u (unitVecDeg q) < 0 := h u hu_supp
    rw [hu_inner (unitVecDeg q)] at hlt
    have hmul : ‖w‖ * (‖w‖⁻¹ * N (unitVecDeg q)) < ‖w‖ * 0 :=
      mul_lt_mul_of_pos_left hlt hn
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn), one_mul, mul_zero] at hmul
    exact hmul

end ParallelPlanes
