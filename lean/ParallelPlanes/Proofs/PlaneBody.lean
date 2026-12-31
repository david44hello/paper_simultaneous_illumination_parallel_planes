-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Sections

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {a : Euc (n+2)} {p : Euc n}

theorem plane_body (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) (hk : IsConvexBody K)
    (ha : a ∈ fiber (r := 2) P K p) (hd : fiberDim (r := 2) P K p = 2) :
    IsConvexBody (localPlane ι K a) := by
  let L : Plane →ₗ[ℝ] Euc (n+2) := (LinearMap.ker P).subtype.comp ι.toLinearMap
  have hc : Convex ℝ (localPlane ι K a) := by
    intro x hx y hy u v hu hv huv
    change a + L x ∈ K at hx
    change a + L y ∈ K at hy
    change a + L (u • x + v • y) ∈ K
    have he : u • (a + L x) + v • (a + L y) = a + L (u • x + v • y) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, huv, one_smul,
        map_add, map_smul, map_smul]
    rw [← he]
    exact hk.convex hx hy hu hv huv
  have hcompact : IsCompact (localPlane ι K a) := by
    have hi : Isometry (planePoint ι a) := by
      apply Isometry.of_dist_eq
      intro x y
      unfold planePoint
      rw [dist_add_left]
      exact ι.isometry.dist_eq x y
    change IsCompact (planePoint ι a ⁻¹' K)
    exact hi.isClosedEmbedding.isCompact_preimage hk.isCompact
  have hzero : (0 : Plane) ∈ localPlane ι K a := by
    change a + L 0 ∈ K
    rw [map_zero, add_zero]
    exact ha.1
  have hfull : vectorSpan ℝ (localPlane ι K a) = ⊤ := by
    let W := vectorSpan ℝ (localPlane ι K a)
    let F : W →ₗ[ℝ] Euc (n+2) := L.comp W.subtype
    have hle : vectorSpan ℝ (fiber (r := 2) P K p) ≤ LinearMap.range F := by
      rw [← fiber_in_coordinates ι ha]
      unfold vectorSpan
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨⟨x - y, vsub_mem_vectorSpan ℝ hx hy⟩, ?_⟩
      change L (x - y) = (a + L x) - (a + L y)
      rw [map_sub]
      abel
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    calc
      Module.finrank ℝ Plane = 2 := by simp [Plane, Euc]
      _ = Module.finrank ℝ (vectorSpan ℝ (fiber (r := 2) P K p)) := hd.symm
      _ ≤ Module.finrank ℝ (LinearMap.range F) := Submodule.finrank_mono hle
      _ ≤ Module.finrank ℝ W := LinearMap.finrank_range_le F
  have hspan : affineSpan ℝ (localPlane ι K a) = ⊤ := by
    apply top_unique
    intro z _
    have hz : z ∈ (affineSpan ℝ (localPlane ι K a)).direction := by
      rw [direction_affineSpan, hfull]
      simp
    have hbase := subset_affineSpan ℝ (localPlane ι K a) hzero
    simpa only [vadd_eq_add, add_zero] using
      (affineSpan ℝ (localPlane ι K a)).vadd_mem_of_mem_direction hz hbase
  exact ⟨hc, hcompact, hc.interior_nonempty_iff_affineSpan_eq_top.mpr hspan⟩

end ParallelPlanes
