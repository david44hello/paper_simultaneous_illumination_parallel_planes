-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem span_ray (h : FiniteProjection P K B) {q : Euc n} (hq : q ∈ B)
    (hs : p ∈ openSegment ℝ v q) :
    fiberDim (r := 2) P K v ≤ fiberDim (r := 2) P K p := by
  obtain ⟨_, hK, hPK, _⟩ := h
  rw [← hPK] at hq
  obtain ⟨w, hwK, hPw⟩ := hq
  obtain ⟨a, b, ha, hb, hab, hp⟩ := hs
  refine Submodule.finrank_mono ?_
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hPx : P x = v := hx.2
  have hPy : P y = v := hy.2
  have hu : a • x + b • w ∈ fiber (r := 2) P K p := by
    refine ⟨hK.convex hx.1 hwK ha.le hb.le hab, ?_⟩
    show P (a • x + b • w) = p
    rw [map_add, map_smul, map_smul, hPx, hPw, hp]
  have hz : a • y + b • w ∈ fiber (r := 2) P K p := by
    refine ⟨hK.convex hy.1 hwK ha.le hb.le hab, ?_⟩
    show P (a • y + b • w) = p
    rw [map_add, map_smul, map_smul, hPy, hPw, hp]
  have huz : (a • x + b • w) - (a • y + b • w) ∈ vectorSpan ℝ (fiber (r := 2) P K p) := by
    rw [vectorSpan_def, ← vsub_eq_sub]
    exact Submodule.subset_span (Set.vsub_mem_vsub hu hz)
  have hdiff : (a • x + b • w) - (a • y + b • w) = a • (x - y) := by
    rw [smul_sub]
    abel
  rw [hdiff] at huz
  have hxy : x - y ∈ vectorSpan ℝ (fiber (r := 2) P K p) := by
    have hsmul := (vectorSpan ℝ (fiber (r := 2) P K p)).smul_mem a⁻¹ huz
    rwa [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at hsmul
  rw [SetLike.mem_coe]
  change x -ᵥ y ∈ vectorSpan ℝ (fiber (r := 2) P K p)
  rw [vsub_eq_sub]
  exact hxy

end ParallelPlanes
