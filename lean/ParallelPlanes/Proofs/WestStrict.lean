-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.FormZ

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z} {x y w a : ℝ}
theorem west_bottom (h : GridFiber F) (hs : West F) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hp : (1,w) ∈ F) (hx : x ∈ Ioc (0 : ℝ) 1) (ha : 0 < a) :
    Ready F (x,0) (-a,1) := by
  have hden : 0 < 1 + a * w := by
    have : 0 < a * w := mul_pos ha hw.1
    linarith
  let s : ℝ := x / (1 + a * w)
  let r : ℝ := w * x / (1 + a * w)
  have hs0 : 0 < s := div_pos hx.1 hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith [hx.2, mul_pos ha hw.1])
  have hr0 : 0 < r := div_pos (mul_pos hw.1 hx.1) hden
  have hpt : ((x, (0 : ℝ)) : Z) + r • ((-a, (1 : ℝ)) : Z) =
      (1 - s) • ((0, (0 : ℝ)) : Z) + s • ((1, w) : Z) := by
    refine Prod.ext ?_ ?_
    · have h1 : x + r * (-a) = s := by
        apply mul_right_cancel₀ (ne_of_gt hden)
        dsimp only [r, s]
        rw [add_mul, mul_right_comm (w * x / (1 + a * w)),
            div_mul_cancel₀ (w * x) (ne_of_gt hden), div_mul_cancel₀ x (ne_of_gt hden)]
        ring
      simpa using h1
    · have h2 : r = s * w := by
        dsimp only [r, s]
        ring
      simpa using h2
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ F := hs 0 ⟨le_rfl, zero_le_one⟩
  have hmem : ((x, (0 : ℝ)) : Z) + r • ((-a, (1 : ℝ)) : Z) ∈ F := by
    rw [hpt]
    exact h.convex h00 hp (sub_nonneg.mpr (le_of_lt hs1)) (le_of_lt hs0) (sub_add_cancel 1 s)
  refine ⟨?_, ⟨r, hr0, hmem⟩, ?_⟩
  · intro h0
    have h1 := congrArg Prod.snd h0
    simp at h1
  · intro f hf hmax hfd
    exfalso
    have hfp1 : f (((x, (0 : ℝ)) : Z) + r • ((-a, (1 : ℝ)) : Z)) = f (x, 0) := by
      rw [map_add, map_smul, hfd, smul_zero, add_zero]
    have hfp2 : f (((x, (0 : ℝ)) : Z) + r • ((-a, (1 : ℝ)) : Z)) =
        (1 - s) * f (0, 0) + s * f (1, w) := by
      rw [hpt, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hle00 : f (0, 0) ≤ f (x, 0) := hmax _ h00
    have hle1w : f (1, w) ≤ f (x, 0) := hmax _ hp
    have hmul1 : s * f (1, w) ≤ s * f (x, 0) :=
      mul_le_mul_of_nonneg_left hle1w (le_of_lt hs0)
    have hmul0 : (1 - s) * f (x, 0) ≤ (1 - s) * f (0, 0) := by
      have : (1 - s) * f (x, 0) + s * f (x, 0) = f (x, 0) := by ring
      linarith
    have hge00 : f (x, 0) ≤ f (0, 0) := by
      by_contra hlt
      have hmul : 0 < (1 - s) * (f (x, 0) - f (0, 0)) :=
        mul_pos (sub_pos.mpr hs1) (sub_pos.mpr (not_le.mp hlt))
      rw [mul_sub] at hmul
      linarith
    have heq00 : f (0, 0) = f (x, 0) := le_antisymm hle00 hge00
    have hf00 : f (0, 0) = 0 := by
      rw [form_z f (0, 0)]
      simp
    have hfx0 : f (x, 0) = x * f (1, 0) := by
      rw [form_z f (x, 0)]
      simp
    have hf10 : f (1, 0) = 0 :=
      (mul_eq_zero.mp (by linarith : x * f (1, 0) = 0)).resolve_left (ne_of_gt hx.1)
    have hf01 : f (0, 1) = 0 := by
      have hfa := form_z f (-a, 1)
      dsimp only at hfa
      rw [hf10, mul_zero, zero_add, one_mul] at hfa
      exact hfa.symm.trans hfd
    exact hf (LinearMap.ext fun u => by rw [form_z f u, hf10, hf01]; simp)

theorem west_middle (hs : West F) (hx : 0 < x) (hy : y ∈ Ioo (0 : ℝ) 1) :
    Ready F (x,y) (-1,0) := by
  have h0y : ((0 : ℝ), y) ∈ F := hs y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hpt : ((x, y) : Z) + x • ((-1, (0 : ℝ)) : Z) = (0, y) := by
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  refine ⟨?_, ⟨x, hx, ?_⟩, ?_⟩
  · intro h0
    have h1 := congrArg Prod.fst h0
    simp at h1
  · rw [hpt]
    exact h0y
  · intro f hf hmax hfd
    exfalso
    have hf10 : f (1, 0) = 0 := by
      have h1 := form_z f (-1, 0)
      dsimp only at h1
      linarith
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ F := hs 0 ⟨le_rfl, zero_le_one⟩
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ F := hs 1 ⟨zero_le_one, le_rfl⟩
    have hle0 : f (0, 0) ≤ f (x, y) := hmax _ h00
    have hle1 : f (0, 1) ≤ f (x, y) := hmax _ h01
    have hf00 : f (0, 0) = 0 := by
      rw [form_z f (0, 0)]
      simp
    have hfxy : f (x, y) = y * f (0, 1) := by
      rw [form_z f (x, y), hf10]
      simp
    have hfy_ge : 0 ≤ f (0, 1) := by
      by_contra hlt
      have hmul : 0 < y * -f (0, 1) := mul_pos hy.1 (neg_pos.mpr (not_le.mp hlt))
      rw [mul_neg] at hmul
      linarith
    have hfy_le : f (0, 1) ≤ 0 := by
      by_contra hlt
      have hmul : 0 < (1 - y) * f (0, 1) := mul_pos (sub_pos.mpr hy.2) (not_le.mp hlt)
      rw [sub_mul, one_mul] at hmul
      linarith
    have hf01 : f (0, 1) = 0 := le_antisymm hfy_le hfy_ge
    exact hf (LinearMap.ext fun u => by rw [form_z f u, hf10, hf01]; simp)

end ParallelPlanes
