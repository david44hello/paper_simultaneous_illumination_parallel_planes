-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.EdgeDirection
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M : Set Plane} {a b c d e : Plane} {g : Plane →ₗ[ℝ] ℝ}

theorem edge_level (h : LongEdge A a b g) {z : Plane} (hz : z ∈ A) (he : g z = g a) :
    z ∈ segment ℝ a b := by
  obtain ⟨u,_,_,hs⟩ := axis_kernel_generator g h.nz
  obtain ⟨r,hr⟩ := hs (b-a) (by rw [map_sub,h.level,sub_self])
  obtain ⟨t,ht⟩ := hs (z-a) (by rw [map_sub,he,sub_self])
  obtain ⟨_,_,f,hf,hf'⟩ := h.anti
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hr
    exact hf.ne (congrArg f (sub_eq_zero.mp hr.symm).symm)
  let k := t/r
  have hk : k • (b-a) = z-a := by
    rw [← hr,← ht,smul_smul,show k*r=t from div_mul_cancel₀ _ hr0]
  have hk' := congrArg f hk
  rw [map_smul,map_sub,map_sub,smul_eq_mul] at hk'
  obtain ⟨hza,hzb⟩ := hf' z hz
  refine ⟨1-k,k,by nlinarith,by nlinarith,by ring,?_⟩
  calc
    _ = a + k • (b-a) := by module
    _ = z := by rw [hk,add_comm,sub_add_cancel]

theorem edge_exit (hA : IsConvexBody A) (h : LongEdge A a b g) :
    ∃ (u : Plane) (R : ℝ), 0 < R ∧ ∀ z ∈ A,
      z ∈ segment ℝ a b ∨ ∃ t : ℝ, 0 < t ∧ t ≤ R ∧ z + t • u ∈ segment ℝ a b := by
  obtain ⟨u,hgu,hu⟩ := edge_direction hA h
  obtain ⟨w,hw,hm⟩ := hA.isCompact.exists_isMinOn ⟨a,h.anti.1⟩
    g.continuous_of_finiteDimensional.continuousOn
  have hl : 0 ≤ g a - g w := sub_nonneg.mpr (h.top w hw)
  refine ⟨u,(g a - g w) / g u + 1,by positivity,?_⟩
  intro z hz
  rcases (h.top z hz).lt_or_eq with hlt|he
  · obtain ⟨t,ht,hs⟩ := hu z hz hlt
    refine .inr ⟨t,ht,?_,hs⟩
    have hm' : g w ≤ g z := hm hz
    have hle := h.top _ (hA.convex.segment_subset h.anti.1 h.anti.2.1 hs)
    rw [map_add,map_smul,smul_eq_mul] at hle
    exact (le_div_iff₀ hgu |>.mpr (by linarith : t * g u ≤ g a - g w)).trans
      (le_add_of_nonneg_right zero_le_one)
  · exact .inl (edge_level h hz he)

end ParallelPlanes
