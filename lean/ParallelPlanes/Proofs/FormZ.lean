-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem form_z (f : Z →ₗ[ℝ] ℝ) (w : Z) :
    f w = w.1 * f (1,0) + w.2 * f (0,1) := by
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    apply Prod.ext <;> simp
  calc
    f w = f (w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ))) := congrArg f hw
    _ = w.1 * f (1, 0) + w.2 * f (0, 1) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem cut_height {f : Z →ₗ[ℝ] ℝ} (hf : f ≠ 0) {z : Z} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hne : a ≠ b)
    (h0 : f (a,0) = f z) (h1 : f (b,1) = f z) :
    (∀ E : Set Z, E ⊆ square → Horizontal E → Vertical E → ∃ w ∈ E, f z ≤ f w) ∧
      ∃ w ∈ square, f z < f w := by
  have ha0 : a * f (1, 0) = f z := by
    have h := form_z f (a, 0)
    dsimp at h
    rw [zero_mul, add_zero] at h
    linarith
  have hb1 : b * f (1, 0) + f (0, 1) = f z := by
    have h := form_z f (b, 1)
    dsimp at h
    rw [one_mul] at h
    linarith
  constructor
  · intro E _ hH _
    rcases hH with ⟨h, hh, hmem⟩
    set x : ℝ := (1 - h) * a + h * b
    have hx : x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) ha.1) (mul_nonneg hh.1 hb.1)
      · calc
          (1 - h) * a + h * b ≤ (1 - h) * 1 + h * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hh.2))
              (mul_le_mul_of_nonneg_left hb.2 hh.1)
          _ = 1 := by ring
    refine ⟨(x, h), hmem x hx, ?_⟩
    have hfx : f (x, h) = f z := by
      calc
        f (x, h) = x * f (1, 0) + h * f (0, 1) := form_z f (x, h)
        _ = (1 - h) * (a * f (1, 0)) + h * (b * f (1, 0) + f (0, 1)) := by
          dsimp [x]
          ring
        _ = (1 - h) * f z + h * f z := by rw [ha0, hb1]
        _ = f z := by ring
    exact le_of_eq hfx.symm
  · have hu : f (1, 0) ≠ 0 := by
      intro h10
      apply hf
      apply LinearMap.ext
      intro w
      have ha0' : f z = 0 := by
        rw [← ha0, h10, mul_zero]
      have h01 : f (0, 1) = 0 := by
        have h := hb1
        rw [h10, mul_zero, zero_add] at h
        linarith
      rw [form_z, h10, h01]
      simp
    have hdiff : a * f (1, 0) - b * f (1, 0) ≠ 0 := by
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hne) hu
    rcases lt_or_gt_of_ne hdiff with hlt | hgt
    · refine ⟨(b, 0), ?_, ?_⟩
      · rw [square]
        exact ⟨hb, le_rfl, zero_le_one⟩
      · have hfb : f (b, 0) = b * f (1, 0) := by
          have h := form_z f (b, 0)
          dsimp at h
          rw [zero_mul, add_zero] at h
          linarith
        linarith
    · refine ⟨(a, 1), ?_, ?_⟩
      · rw [square]
        exact ⟨ha, zero_le_one, le_rfl⟩
      · have hfa : f (a, 1) = a * f (1, 0) + f (0, 1) := by
          have h := form_z f (a, 1)
          dsimp at h
          rw [one_mul] at h
          linarith
        linarith

theorem bottom_tie {F : Set Z} (hs : South F)
    {f : Z →ₗ[ℝ] ℝ} (hf : f ≠ 0) {z : Z}
    (hm : ∀ w ∈ F, f w ≤ f z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (he : f (r,0) = f z) (hz : z.2 ≠ 0) : False := by
  have h0 : f (0, 0) ≤ f z := hm (0, 0) (hs 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : f (1, 0) ≤ f z := hm (1, 0) (hs 1 ⟨zero_le_one, le_rfl⟩)
  have h0' : (0 : ℝ) ≤ f z := by
    have h := form_z f (0, 0)
    dsimp at h
    rw [zero_mul, zero_mul, add_zero] at h
    linarith
  have hr' : r * f (1, 0) = f z := by
    have h := form_z f (r, 0)
    dsimp at h
    rw [zero_mul, add_zero] at h
    linarith
  have hu : f (1, 0) = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r * f (1, 0) < 0 := mul_neg_of_pos_of_neg hr.1 hlt
      linarith
    · have : r * f (1, 0) < 1 * f (1, 0) := mul_lt_mul_of_pos_right hr.2 hgt
      linarith
  have hfz : f z = 0 := by
    rw [← hr', hu, mul_zero]
  have hmul : z.2 * f (0, 1) = 0 := by
    have h := form_z f z
    rw [hu, mul_zero, zero_add] at h
    linarith
  have hv : f (0, 1) = 0 := (mul_eq_zero.mp hmul).resolve_left hz
  apply hf
  apply LinearMap.ext
  intro w
  rw [form_z, hu, hv]
  simp

end ParallelPlanes
