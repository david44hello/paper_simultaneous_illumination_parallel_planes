-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.FormZ

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z} {x t r l : ℝ}
theorem south_up_right (hv : Convex ℝ F) (hs : South F)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : (t,1) ∈ F) (hx : x ∈ Ico (0 : ℝ) 1)
    (hr : 0 < r) (hr' : t ≤ r) : Ready F (x,0) (r,1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := congrArg Prod.snd h
    simp at h2
  · obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (1 - x) / (1 + r - t) := ⟨_, rfl⟩
    have hden_pos : 0 < 1 + r - t := by linarith [hr']
    have hs_pos : 0 < s := by
      rw [hs_def]
      exact div_pos (by linarith [hx.2]) hden_pos
    have hs_le : s ≤ 1 := by
      rw [hs_def, div_le_one hden_pos]
      linarith [hx.1, hr']
    have hs_mul : s * (1 + r - t) = 1 - x := by
      rw [hs_def]
      exact div_mul_cancel₀ (1 - x) (ne_of_gt hden_pos)
    have hs_lin : s + s * r - s * t = 1 - x := by
      linarith [show s * (1 + r - t) = s + s * r - s * t by ring, hs_mul]
    refine ⟨s, hs_pos, ?_⟩
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ F := hs 1 ⟨by norm_num, le_rfl⟩
    have hmem : (1 - s) • ((1 : ℝ), (0 : ℝ)) + s • (t, (1 : ℝ)) ∈ F :=
      hv h10 ht' (by linarith) (le_of_lt hs_pos) (by ring)
    have heq : (x, (0 : ℝ)) + s • (r, (1 : ℝ)) =
        (1 - s) • ((1 : ℝ), (0 : ℝ)) + s • (t, (1 : ℝ)) := by
      apply Prod.ext
      · simp
        linarith
      · simp
    rw [heq]
    exact hmem
  · intro f hf hm hd
    have hfr1 : r * f (1, 0) + f (0, 1) = 0 := by
      have h := form_z f (r, 1)
      dsimp at h
      linarith
    have hfx : f (x, 0) = x * f (1, 0) := by
      have h := form_z f (x, 0)
      dsimp at h
      linarith
    have hf00 : f (0, 0) = 0 := by
      have h := form_z f (0, 0)
      dsimp at h
      linarith
    have hft1 : f (t, 1) = t * f (1, 0) + f (0, 1) := by
      have h := form_z f (t, 1)
      dsimp at h
      linarith
    have h10 : f (1, 0) ≤ f (x, 0) := hm (1, 0) (hs 1 ⟨by norm_num, le_rfl⟩)
    have h00 : f (0, 0) ≤ f (x, 0) := hm (0, 0) (hs 0 ⟨le_rfl, by norm_num⟩)
    have ht1 : f (t, 1) ≤ f (x, 0) := hm (t, 1) ht'
    have hA_le : f (1, 0) ≤ 0 := by
      by_contra hA_pos
      have hpos : 0 < f (1, 0) := lt_of_not_ge hA_pos
      have hprod : 0 < (1 - x) * f (1, 0) := mul_pos (by linarith [hx.2]) hpos
      rw [sub_mul, one_mul] at hprod
      linarith [h10, hfx]
    have hA_ne : f (1, 0) ≠ 0 := by
      intro hA0
      have hB0 : f (0, 1) = 0 := by
        rw [hA0, mul_zero, zero_add] at hfr1
        exact hfr1
      apply hf
      apply LinearMap.ext
      intro w
      rw [form_z f w, hA0, hB0]
      simp
    have hA_neg : f (1, 0) < 0 := lt_of_le_of_ne hA_le hA_ne
    have hx0 : x = 0 := by
      by_contra hne
      have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
      have hprod : x * f (1, 0) < 0 := mul_neg_of_pos_of_neg hx_pos hA_neg
      linarith [h00, hf00, hfx]
    have hfx0 : f (x, 0) = 0 := by
      rw [hx0]
      exact hf00
    have htr : t = r := by
      by_contra hne
      have hlt : t < r := lt_of_le_of_ne hr' hne
      have hprod : 0 < (t - r) * f (1, 0) := mul_pos_of_neg_of_neg (by linarith) hA_neg
      rw [sub_mul] at hprod
      linarith [ht1, hft1, hfr1, hfx0]
    refine cut_height hf (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, by norm_num⟩) ht
      (ne_of_lt (by linarith)) ?_ ?_
    · rw [hx0]
    · rw [htr, hd, hfx0]

theorem south_up_left (hv : Convex ℝ F) (hs : South F)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : (t,1) ∈ F) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hl : 0 < l) (hl' : 1-t ≤ l) : Ready F (x,0) (-l,1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := congrArg Prod.snd h
    simp at h2
  · obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = x / (t + l) := ⟨_, rfl⟩
    have hden_pos : 0 < t + l := by linarith [hl']
    have hs_pos : 0 < s := by
      rw [hs_def]
      exact div_pos hx.1 hden_pos
    have hs_le : s ≤ 1 := by
      rw [hs_def, div_le_one hden_pos]
      linarith [hx.2, hl']
    have hs_mul : s * (t + l) = x := by
      rw [hs_def]
      exact div_mul_cancel₀ x (ne_of_gt hden_pos)
    have hs_lin : s * t + s * l = x := by
      linarith [show s * (t + l) = s * t + s * l by ring, hs_mul]
    refine ⟨s, hs_pos, ?_⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ F := hs 0 ⟨le_rfl, by norm_num⟩
    have hmem : (1 - s) • ((0 : ℝ), (0 : ℝ)) + s • (t, (1 : ℝ)) ∈ F :=
      hv h00 ht' (by linarith) (le_of_lt hs_pos) (by ring)
    have heq : (x, (0 : ℝ)) + s • (-l, (1 : ℝ)) =
        (1 - s) • ((0 : ℝ), (0 : ℝ)) + s • (t, (1 : ℝ)) := by
      apply Prod.ext
      · simp
        linarith [show s * (-l) = -(s * l) by ring]
      · simp
    rw [heq]
    exact hmem
  · intro f hf hm hd
    have hfl1 : f (0, 1) = l * f (1, 0) := by
      have h := form_z f (-l, 1)
      dsimp at h
      linarith [hd, h, show (-l) * f (1, 0) = -(l * f (1, 0)) by ring]
    have hfx : f (x, 0) = x * f (1, 0) := by
      have h := form_z f (x, 0)
      dsimp at h
      linarith
    have hf00 : f (0, 0) = 0 := by
      have h := form_z f (0, 0)
      dsimp at h
      linarith
    have hft1 : f (t, 1) = t * f (1, 0) + f (0, 1) := by
      have h := form_z f (t, 1)
      dsimp at h
      linarith
    have h10 : f (1, 0) ≤ f (x, 0) := hm (1, 0) (hs 1 ⟨by norm_num, le_rfl⟩)
    have h00 : f (0, 0) ≤ f (x, 0) := hm (0, 0) (hs 0 ⟨le_rfl, by norm_num⟩)
    have ht1 : f (t, 1) ≤ f (x, 0) := hm (t, 1) ht'
    have hA_ge : 0 ≤ f (1, 0) := by
      by_contra hA_neg
      have hneg : f (1, 0) < 0 := lt_of_not_ge hA_neg
      have hprod : x * f (1, 0) < 0 := mul_neg_of_pos_of_neg hx.1 hneg
      linarith [h00, hf00, hfx]
    have hA_ne : f (1, 0) ≠ 0 := by
      intro hA0
      have hB0 : f (0, 1) = 0 := by
        rw [hA0, mul_zero] at hfl1
        exact hfl1
      apply hf
      apply LinearMap.ext
      intro w
      rw [form_z f w, hA0, hB0]
      simp
    have hA_pos : 0 < f (1, 0) := lt_of_le_of_ne hA_ge (Ne.symm hA_ne)
    have hx1 : x = 1 := by
      by_contra hne
      have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
      have hprod : 0 < (1 - x) * f (1, 0) := mul_pos (by linarith) hA_pos
      rw [sub_mul, one_mul] at hprod
      linarith [h10, hfx]
    have hfx1 : f (x, 0) = f (1, 0) := by
      rw [hx1]
    have htl : t + l = 1 := by
      by_contra hne
      have hgt : 1 < t + l := lt_of_le_of_ne (by linarith [hl']) (Ne.symm hne)
      have hprod : 0 < (t + l - 1) * f (1, 0) := mul_pos (by linarith) hA_pos
      have hexp : (t + l - 1) * f (1, 0) = t * f (1, 0) + l * f (1, 0) - f (1, 0) := by ring
      linarith [ht1, hft1, hfl1, hfx1, hprod, hexp]
    refine cut_height hf (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩) ht
      (ne_of_gt (by linarith)) ?_ ?_
    · rw [hx1]
    · have hlin : (t + l) * f (1, 0) = t * f (1, 0) + l * f (1, 0) := by ring
      rw [htl, one_mul] at hlin
      linarith [hft1, hfl1, hfx1, hlin]

end ParallelPlanes
