-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.FormZ

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z} {x y a b : ℝ}
theorem south_down_left (hs : South F) (hx : x ≤ 1) (hy : 0 < y)
    (ha : 0 < a) (ha' : a ≤ 1) (h : a*y ≤ x) :
    Ready F (x,y) (-a,-1) := by
  have hay : 0 < a * y := mul_pos ha hy
  have hpt : ((x, y) : Z) + y • ((-a, -1) : Z) = (x - a * y, 0) := by
    apply Prod.ext <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h2 : (-1 : ℝ) = 0 := congrArg Prod.snd h0
    linarith
  · refine ⟨y, hy, ?_⟩
    rw [hpt]
    exact hs (x - a * y) ⟨by linarith, by linarith⟩
  · intro f hf hm hfd
    have hfeq : f (x - a * y, 0) = f (x, y) := by
      rw [← hpt, map_add, map_smul, hfd, smul_zero, add_zero]
    rcases lt_or_eq_of_le (show (0 : ℝ) ≤ x - a * y by linarith) with hpos | hzero
    · have hrmem : x - a * y ∈ Ioo (0 : ℝ) 1 := ⟨hpos, by linarith⟩
      exact False.elim (bottom_tie hs hf hm hrmem hfeq (ne_of_gt hy))
    · have hf0 : f (0, 0) = f (x, y) := by
        rw [← hzero] at hfeq
        exact hfeq
      have hsub : ((a, 1) : Z) = ((0, 0) : Z) - ((-a, -1) : Z) := by
        apply Prod.ext <;> simp <;> ring
      have hf1 : f (a, 1) = f (x, y) := by
        rw [hsub, map_sub, hfd, sub_zero, hf0]
      have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hamem : a ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ha, ha'⟩
      exact cut_height hf h0mem hamem (ne_of_lt ha) hf0 hf1

theorem south_down_right (hs : South F) (hx : 0 ≤ x) (hy : 0 < y)
    (hb : 0 < b) (hb' : b ≤ 1) (h : x+b*y ≤ 1) :
    Ready F (x,y) (b,-1) := by
  have hby : 0 < b * y := mul_pos hb hy
  have hpt : ((x, y) : Z) + y • ((b, -1) : Z) = (x + b * y, 0) := by
    apply Prod.ext <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h2 : (-1 : ℝ) = 0 := congrArg Prod.snd h0
    linarith
  · refine ⟨y, hy, ?_⟩
    rw [hpt]
    exact hs (x + b * y) ⟨by linarith, h⟩
  · intro f hf hm hfd
    have hfeq : f (x + b * y, 0) = f (x, y) := by
      rw [← hpt, map_add, map_smul, hfd, smul_zero, add_zero]
    rcases lt_or_eq_of_le h with hlt1 | hone
    · have hrmem : x + b * y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hlt1⟩
      exact False.elim (bottom_tie hs hf hm hrmem hfeq (ne_of_gt hy))
    · have hf10 : f (1, 0) = f (x, y) := by
        rw [hone] at hfeq
        exact hfeq
      have hsub : ((1 - b, 1) : Z) = ((1, 0) : Z) - ((b, -1) : Z) := by
        apply Prod.ext <;> simp <;> ring
      have hf1b : f (1 - b, 1) = f (x, y) := by
        rw [hsub, map_sub, hfd, sub_zero, hf10]
      have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hbmem : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hne : (1 : ℝ) ≠ 1 - b := by intro heq; linarith
      exact cut_height hf h1mem hbmem hne hf10 hf1b

end ParallelPlanes
