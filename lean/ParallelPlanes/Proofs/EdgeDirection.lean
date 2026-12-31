-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Facing
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M : Set Plane} {a b c d e : Plane} {g : Plane →ₗ[ℝ] ℝ}

theorem edge_direction (hA : IsConvexBody A) (h : LongEdge A a b g) :
    ∃ u : Plane, 0 < g u ∧ ∀ z ∈ A, g z < g a →
      ∃ t : ℝ, 0 < t ∧ z + t • u ∈ segment ℝ a b := by
  have _ := hA
  obtain ⟨_, _, f, hfab, hf⟩ := h.anti
  have hf_ne : f ≠ 0 := by
    intro hf0
    simp [hf0] at hfab
  obtain ⟨v, _, _, hv_gen⟩ := axis_kernel_generator f hf_ne
  have hfd_pos : 0 < f b - f a := sub_pos.mpr hfab
  have hfd : f b - f a ≠ 0 := ne_of_gt hfd_pos
  have hgv : g v ≠ 0 := by
    intro hgv0
    apply h.nz
    ext x
    simp only [LinearMap.zero_apply]
    set r : ℝ := f x / (f b - f a)
    have hfw : f (x - r • (b - a)) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, r]
      rw [div_mul_cancel₀ (f x) hfd, sub_self]
    obtain ⟨s, hs⟩ := hv_gen (x - r • (b - a)) hfw
    have hx : x = s • v + r • (b - a) := by
      rw [hs]
      abel
    rw [hx]
    simp only [map_add, map_smul, map_sub, smul_eq_mul, hgv0, h.level]
    ring
  have hu_ex : ∃ u : Plane, 0 < g u ∧ ∀ x : Plane, f x = 0 → ∃ s : ℝ, s • u = x := by
    rcases lt_or_gt_of_ne hgv with hneg | hpos
    · refine ⟨-v, by rw [map_neg]; linarith, fun x hfx => ?_⟩
      obtain ⟨s, hs⟩ := hv_gen x hfx
      exact ⟨-s, by rw [neg_smul, smul_neg, neg_neg]; exact hs⟩
    · exact ⟨v, hpos, hv_gen⟩
  obtain ⟨u, hgu, hu_gen⟩ := hu_ex
  refine ⟨u, hgu, fun z hz hgz => ?_⟩
  have hfz : f a ≤ f z ∧ f z ≤ f b := hf z hz
  set l : ℝ := (f z - f a) / (f b - f a)
  have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr hfz.1) hfd_pos.le
  have hl1 : l ≤ 1 := (div_le_one hfd_pos).mpr (by linarith [hfz.2])
  set y : Plane := (1 - l) • a + l • b
  have hy_seg : y ∈ segment ℝ a b :=
    ⟨1 - l, l, sub_nonneg.mpr hl1, hl0, by ring, rfl⟩
  have hfy : f y = f z := by
    simp only [y, map_add, map_smul, smul_eq_mul]
    have hmul : l * (f b - f a) = f z - f a := div_mul_cancel₀ (f z - f a) hfd
    calc (1 - l) * f a + l * f b
        = f a + l * (f b - f a) := by ring
      _ = f a + (f z - f a) := by rw [hmul]
      _ = f z := by ring
  have hgy : g y = g a := by
    simp only [y, map_add, map_smul, smul_eq_mul, h.level]
    ring
  have hfyz : f (y - z) = 0 := by rw [map_sub, hfy, sub_self]
  obtain ⟨t, ht⟩ := hu_gen (y - z) hfyz
  have hgt : t * g u = g a - g z := by
    calc t * g u
        = g (t • u) := by rw [map_smul, smul_eq_mul]
      _ = g (y - z) := by rw [ht]
      _ = g y - g z := map_sub g y z
      _ = g a - g z := by rw [hgy]
  have ht_pos : 0 < t := by
    by_contra hle
    have hle' : t ≤ 0 := not_lt.mp hle
    have hmul : t * g u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hgu.le
    linarith
  refine ⟨t, ht_pos, ?_⟩
  have hzy : z + t • u = y := by
    rw [ht]
    abel
  rw [hzy]
  exact hy_seg

end ParallelPlanes
