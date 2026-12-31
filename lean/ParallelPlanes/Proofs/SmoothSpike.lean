-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Spikes
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A S : Set Plane} {x u : Plane} {a b q : ℝ}

private lemma unitSupport_inner_ge_one {w : Plane} (hw : PlanarUnitSupport (spiked S) x w) :
    1 ≤ inner ℝ w x := by
  have hw_ball : w ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hw.1]
  have hw_mem : w ∈ spiked S :=
    subset_convexHull ℝ (Metric.closedBall (0 : Plane) 1 ∪ S) (Or.inl hw_ball)
  have hle : inner ℝ w w ≤ inner ℝ w x := hw.2 w hw_mem
  rw [real_inner_self_eq_norm_sq, hw.1, one_pow] at hle
  exact hle

private lemma unitSupport_eq_of_norm_le_one {w : Plane}
    (hx : ‖x‖ ≤ 1) (hw : PlanarUnitSupport (spiked S) x w) : w = x := by
  have h1 : 1 ≤ inner ℝ w x := unitSupport_inner_ge_one hw
  have hcomm : inner ℝ x w = inner ℝ w x := by rw [real_inner_comm]
  have h0 : ‖w - x‖ ^ 2 = inner ℝ (w - x) (w - x) := by rw [real_inner_self_eq_norm_sq]
  have hww : ‖w‖ ^ 2 = inner ℝ w w := by rw [real_inner_self_eq_norm_sq]
  have hxx : ‖x‖ ^ 2 = inner ℝ x x := by rw [real_inner_self_eq_norm_sq]
  have hsq : ‖w - x‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w x + ‖x‖ ^ 2 := by
    rw [h0, hww, hxx, inner_sub_left, inner_sub_right, inner_sub_right, hcomm]
    ring
  have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hzero : ‖w - x‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ‖w - x‖ ^ 2 := sq_nonneg ‖w - x‖
    rw [hw.1, one_pow] at hsq
    linarith
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hzero
  exact hzero

private lemma unitSupport_inner_sub_eq_zero {w y z : Plane}
    (hy : y ∈ spiked S) (hz : z ∈ spiked S) (hxyz : x ∈ openSegment ℝ y z)
    (hw : PlanarUnitSupport (spiked S) x w) : inner ℝ w (y - z) = 0 := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxyz
  have hwy : inner ℝ w y ≤ inner ℝ w x := hw.2 y hy
  have hwz : inner ℝ w z ≤ inner ℝ w x := hw.2 z hz
  have hwx : inner ℝ w x = a * inner ℝ w y + b * inner ℝ w z := by
    rw [← hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hsum : a * (inner ℝ w x - inner ℝ w y) + b * (inner ℝ w x - inner ℝ w z) = 0 := by
    calc a * (inner ℝ w x - inner ℝ w y) + b * (inner ℝ w x - inner ℝ w z)
        = (a + b) * inner ℝ w x - (a * inner ℝ w y + b * inner ℝ w z) := by ring
      _ = 1 * inner ℝ w x - inner ℝ w x := by rw [hab, ← hwx]
      _ = 0 := by ring
  have h2 : 0 ≤ a * (inner ℝ w x - inner ℝ w y) := mul_nonneg ha.le (sub_nonneg.mpr hwy)
  have h3 : 0 ≤ b * (inner ℝ w x - inner ℝ w z) := mul_nonneg hb.le (sub_nonneg.mpr hwz)
  have h4 : a * (inner ℝ w x - inner ℝ w y) = 0 := by linarith
  have h5 : b * (inner ℝ w x - inner ℝ w z) = 0 := by linarith
  have hwy_eq : inner ℝ w y = inner ℝ w x := by
    have hsub : inner ℝ w x - inner ℝ w y = 0 := (mul_eq_zero.mp h4).resolve_left ha.ne'
    linarith
  have hwz_eq : inner ℝ w z = inner ℝ w x := by
    have hsub : inner ℝ w x - inner ℝ w z = 0 := (mul_eq_zero.mp h5).resolve_left hb.ne'
    linarith
  rw [inner_sub_right, hwy_eq, hwz_eq, sub_self]

theorem smooth_spike {v : Plane} (hx : x ∈ spiked S) (hs : x ∉ S)
    (hu : PlanarUnitSupport (spiked S) x u) (hv : PlanarUnitSupport (spiked S) x v) : u = v := by
  by_cases hxB : x ∈ Metric.closedBall (0 : Plane) 1
  · have hx_norm : ‖x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hxB
    exact (unitSupport_eq_of_norm_le_one hx_norm hu).trans
      (unitSupport_eq_of_norm_le_one hx_norm hv).symm
  · have hx_not_ext : x ∉ (spiked S).extremePoints ℝ := by
      intro h
      have hmem : x ∈ Metric.closedBall (0 : Plane) 1 ∪ S :=
        extremePoints_convexHull_subset h
      rcases hmem with hB | hS
      · exact hxB hB
      · exact hs hS
    have hseg : ∃ y ∈ spiked S, ∃ z ∈ spiked S, x ∈ openSegment ℝ y z ∧ y ≠ z := by
      by_contra h
      apply hx_not_ext
      refine ⟨hx, ?_⟩
      intro y hy z hz hxyz
      have hyz : y = z := by
        by_contra hne
        exact h ⟨y, hy, z, hz, hxyz, hne⟩
      obtain ⟨a, b, _, _, hab, hcomb⟩ := hxyz
      rw [← hyz] at hcomb
      calc y = (1 : ℝ) • y := (one_smul ℝ y).symm
        _ = (a + b) • y := by rw [hab]
        _ = a • y + b • y := add_smul a b y
        _ = x := hcomb
    obtain ⟨y, hy, z, hz, hxyz, hyz⟩ := hseg
    have hd : y - z ≠ 0 := sub_ne_zero.mpr hyz
    have hud : inner ℝ u (y - z) = 0 := unitSupport_inner_sub_eq_zero hy hz hxyz hu
    have hvd : inner ℝ v (y - z) = 0 := unitSupport_inner_sub_eq_zero hy hz hxyz hv
    let g : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun w => inner ℝ w (y - z)
        map_add' := fun w₁ w₂ => by rw [inner_add_left]
        map_smul' := fun r w => by simp [real_inner_smul_left] }
    have hg : g ≠ 0 := by
      intro h0
      have hgz : inner ℝ (y - z) (y - z) = 0 := by
        change g (y - z) = 0
        rw [h0]
        simp
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hgz
      exact hd hgz
    obtain ⟨w₀, hw₀_ne, _, hw₀_gen⟩ := axis_kernel_generator g hg
    obtain ⟨tu, htu⟩ := hw₀_gen u hud
    obtain ⟨tv, htv⟩ := hw₀_gen v hvd
    have hnorm_u : |tu| * ‖w₀‖ = 1 := by
      have h := hu.1
      rw [← htu, norm_smul, Real.norm_eq_abs] at h
      exact h
    have hnorm_v : |tv| * ‖w₀‖ = 1 := by
      have h := hv.1
      rw [← htv, norm_smul, Real.norm_eq_abs] at h
      exact h
    have habs : |tu| = |tv| :=
      mul_right_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne) (hnorm_u.trans hnorm_v.symm)
    rcases abs_eq_abs.mp habs with heq | hneg
    · rw [← htu, ← htv, heq]
    · exfalso
      have huv : u = -v := by
        rw [← htu, ← htv, hneg, neg_smul]
      have hu1 : 1 ≤ inner ℝ u x := unitSupport_inner_ge_one hu
      have hv1 : 1 ≤ inner ℝ v x := unitSupport_inner_ge_one hv
      rw [huv, inner_neg_left] at hu1
      linarith

end ParallelPlanes
