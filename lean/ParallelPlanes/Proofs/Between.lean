-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem angle_periodic (a : ℝ) (m : ℤ) : unitVecDeg (a + m * 360) = unitVecDeg a := by
  have hp : Function.Periodic unitVecDeg 360 := unitVecDeg_periodic
  simpa only [zsmul_eq_mul] using hp.zsmul m a

private lemma sin_deg_pos {d : ℝ} (hd : 0 < d) (hd' : d < 180) :
    0 < Real.sin (degToRad d) := by
  have hp : 0 < Real.pi / 180 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos hd hp
  · calc
      degToRad d < degToRad 180 := mul_lt_mul_of_pos_right hd' hp
      _ = Real.pi := degToRad_180

private lemma sine_interpolation (a b q : ℝ) :
    Real.sin (degToRad (b - q)) • unitVecDeg a +
      Real.sin (degToRad (q - a)) • unitVecDeg b =
      Real.sin (degToRad (b - a)) • unitVecDeg q := by
  ext i
  fin_cases i
  · change Real.sin (degToRad (b - q)) * Real.cos (degToRad a) +
        Real.sin (degToRad (q - a)) * Real.cos (degToRad b) =
        Real.sin (degToRad (b - a)) * Real.cos (degToRad q)
    simp only [degToRad_sub, Real.sin_sub]
    ring
  · change Real.sin (degToRad (b - q)) * Real.sin (degToRad a) +
        Real.sin (degToRad (q - a)) * Real.sin (degToRad b) =
        Real.sin (degToRad (b - a)) * Real.sin (degToRad q)
    simp only [degToRad_sub, Real.sin_sub]
    ring

private lemma illuminating_add {K : Set Plane} (h : IsConvexBody K)
    {z u v : Plane} (hz : z ∈ frontier K)
    (hu : Illuminates K u z) (hv : Illuminates K v z) :
    Illuminates K (u + v) z := by
  have hu' : u ∈ {w : Plane | Illuminates K w z} := hu
  have hv' : v ∈ {w : Plane | Illuminates K w z} := hv
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmid : Illuminates K ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) z :=
    convex_illuminating_dirs h.convex hz h.isClosed hu' hv'
      hhalf hhalf (by norm_num)
  have hsum := illuminates_smul_pos (show (0 : ℝ) < 2 by norm_num) hmid
  rw [← smul_add, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_smul] at hsum
  exact hsum

theorem arc_between {K : Set Plane} (h : IsConvexBody K) {z : Plane} (hz : z ∈ frontier K)
    {a b : ℝ} (ha : Illuminates K (unitVecDeg a) z) (hb : Illuminates K (unitVecDeg b) z)
    (hd : b-a ≤ 180) : ∀ q ∈ Icc a b, Illuminates K (unitVecDeg q) z := by
  intro q hq
  obtain ⟨haq, hqb⟩ := hq
  rcases eq_or_lt_of_le haq with he | haq'
  · subst q
    exact ha
  rcases eq_or_lt_of_le hqb with he | hqb'
  · subst q
    exact hb
  have h₁ : 0 < Real.sin (degToRad (b - q)) :=
    sin_deg_pos (sub_pos.mpr hqb') (by linarith)
  have h₂ : 0 < Real.sin (degToRad (q - a)) :=
    sin_deg_pos (sub_pos.mpr haq') (by linarith)
  have hsum := illuminating_add h hz
    (illuminates_smul_pos h₁ ha) (illuminates_smul_pos h₂ hb)
  rw [sine_interpolation a b q] at hsum
  have hlt : b - a < 180 := by
    refine lt_of_le_of_ne hd ?_
    intro he
    apply hsum.1
    rw [he, degToRad_180, Real.sin_pi, zero_smul]
  have h₃ : 0 < Real.sin (degToRad (b - a)) :=
    sin_deg_pos (sub_pos.mpr (lt_trans haq' hqb')) hlt
  have hres := illuminates_smul_pos (inv_pos.mpr h₃) hsum
  rw [smul_smul, inv_mul_cancel₀ h₃.ne', one_smul] at hres
  exact hres

end ParallelPlanes
