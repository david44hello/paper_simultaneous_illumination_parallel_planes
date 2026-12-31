-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.FiberTiltBridge

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem line_vertices {B : Set (Euc 1)} (hb : IsConvexBody B) :
    ∃ x y, x ≠ y ∧ vertSet B = {x,y} ∧ B = segment ℝ x y := by
  let f : Euc 1 ≃ₗ[ℝ] ℝ :=
    { toFun := fun z => z 0
      map_add' := fun z w => by simp
      map_smul' := fun c z => by simp
      invFun := fun t => WithLp.toLp 2 (fun _ : Fin 1 => t)
      left_inv := fun z => by
        ext i
        rw [Subsingleton.elim i 0]
      right_inv := fun t => by simp }
  have hf_cont : Continuous (f : Euc 1 → ℝ) :=
    f.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨x, hxB, hxmin⟩ := hb.isCompact.exists_isMinOn hb.nonempty hf_cont.continuousOn
  obtain ⟨y, hyB, hymax⟩ := hb.isCompact.exists_isMaxOn hb.nonempty hf_cont.continuousOn
  obtain ⟨p, hp⟩ := hb.interior_nonempty
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have he_ne : f.symm 1 ≠ 0 := by
    intro h
    have h1 : f (f.symm 1) = f 0 := congrArg f h
    rw [f.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  have he_norm : 0 < ‖f.symm 1‖ := norm_pos_iff.mpr he_ne
  let t : ℝ := (r / 2) / ‖f.symm 1‖
  have ht : 0 < t := div_pos (half_pos hr_pos) he_norm
  have hq_mem : p + t • f.symm 1 ∈ B := by
    apply interior_subset
    apply hr_ball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_cancel₀ (r / 2) he_norm.ne']
    linarith
  have hfp : f x ≤ f p := isMinOn_iff.mp hxmin p (interior_subset hp)
  have hfq : f (p + t • f.symm 1) ≤ f y := isMaxOn_iff.mp hymax _ hq_mem
  have hfpq : f p < f (p + t • f.symm 1) := by
    rw [map_add, map_smul, f.apply_symm_apply, smul_eq_mul, mul_one]
    linarith
  have hfxy : f x < f y := by linarith
  have hxy : x ≠ y := fun h => hfxy.ne (congrArg f h)
  have hden : 0 < f y - f x := by linarith
  have hsum_one : ∀ z : Euc 1,
      (f y - f z) / (f y - f x) + (f z - f x) / (f y - f x) = 1 := by
    intro z
    rw [← add_div]
    have hnum : (f y - f z) + (f z - f x) = f y - f x := by ring
    rw [hnum, div_self hden.ne']
  have hcomb_eq : ∀ z : Euc 1,
      ((f y - f z) / (f y - f x)) • x + ((f z - f x) / (f y - f x)) • y = z := by
    intro z
    apply f.injective
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hnum : (f y - f z) * f x + (f z - f x) * f y = f z * (f y - f x) := by ring
    calc (f y - f z) / (f y - f x) * f x + (f z - f x) / (f y - f x) * f y
        = ((f y - f z) * f x + (f z - f x) * f y) / (f y - f x) := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      _ = (f z * (f y - f x)) / (f y - f x) := by rw [hnum]
      _ = f z := mul_div_cancel_right₀ (f z) hden.ne'
  have hB_seg : B = segment ℝ x y := by
    apply Set.Subset.antisymm
    · intro z hzB
      have hz_min : f x ≤ f z := isMinOn_iff.mp hxmin z hzB
      have hz_max : f z ≤ f y := isMaxOn_iff.mp hymax z hzB
      exact ⟨(f y - f z) / (f y - f x), (f z - f x) / (f y - f x),
        div_nonneg (by linarith) hden.le,
        div_nonneg (by linarith) hden.le,
        hsum_one z, hcomb_eq z⟩
    · exact hb.convex.segment_subset hxB hyB
  have hvert : vertSet B = {x, y} := by
    ext z
    simp only [vertSet, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hz
      by_contra hne
      push_neg at hne
      obtain ⟨hzx, hzy⟩ := hne
      have hzB : z ∈ B := hz.1
      have hfx_lt : f x < f z :=
        lt_of_le_of_ne (isMinOn_iff.mp hxmin z hzB) (fun h => hzx (f.injective h.symm))
      have hfy_lt : f z < f y :=
        lt_of_le_of_ne (isMaxOn_iff.mp hymax z hzB) (fun h => hzy (f.injective h))
      have hz_open : z ∈ openSegment ℝ x y :=
        ⟨(f y - f z) / (f y - f x), (f z - f x) / (f y - f x),
          div_pos (by linarith) hden,
          div_pos (by linarith) hden,
          hsum_one z, hcomb_eq z⟩
      have h := hz.2 hxB hyB hz_open
      first
        | exact hxy h
        | exact hxy h.symm
        | exact hzx h.symm
        | exact hzx h
        | exact hzy h.symm
        | exact hzy h
    · rintro (hz | hz)
      · rw [hz]
        refine ⟨hxB, ?_⟩
        intro x₁ hx₁ x₂ hx₂ hseg
        rcases hseg with ⟨a, b, ha, hb', hab, hcomb⟩
        have hfcomb : a * f x₁ + b * f x₂ = f x := by
          have h := congrArg f hcomb
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
          exact h
        have hx₁_ge : f x ≤ f x₁ := isMinOn_iff.mp hxmin x₁ hx₁
        have hx₂_ge : f x ≤ f x₂ := isMinOn_iff.mp hxmin x₂ hx₂
        have hfx₁ : f x₁ = f x := by
          by_contra hne
          have hlt : f x < f x₁ := lt_of_le_of_ne hx₁_ge (Ne.symm hne)
          have h1 : a * f x < a * f x₁ := mul_lt_mul_of_pos_left hlt ha
          have h2 : b * f x ≤ b * f x₂ := mul_le_mul_of_nonneg_left hx₂_ge hb'.le
          have h3 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
          linarith
        have hfx₂ : f x₂ = f x := by
          by_contra hne
          have hlt : f x < f x₂ := lt_of_le_of_ne hx₂_ge (Ne.symm hne)
          have h1 : a * f x ≤ a * f x₁ := mul_le_mul_of_nonneg_left hx₁_ge ha.le
          have h2 : b * f x < b * f x₂ := mul_lt_mul_of_pos_left hlt hb'
          have h3 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
          linarith
        have hx₁_eq : x₁ = x := f.injective hfx₁
        have hx₂_eq : x₂ = x := f.injective hfx₂
        simp [hx₁_eq, hx₂_eq]
      · rw [hz]
        refine ⟨hyB, ?_⟩
        intro x₁ hx₁ x₂ hx₂ hseg
        rcases hseg with ⟨a, b, ha, hb', hab, hcomb⟩
        have hfcomb : a * f x₁ + b * f x₂ = f y := by
          have h := congrArg f hcomb
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
          exact h
        have hy₁_le : f x₁ ≤ f y := isMaxOn_iff.mp hymax x₁ hx₁
        have hy₂_le : f x₂ ≤ f y := isMaxOn_iff.mp hymax x₂ hx₂
        have hfy₁ : f x₁ = f y := by
          by_contra hne
          have hlt : f x₁ < f y := lt_of_le_of_ne hy₁_le hne
          have h1 : a * f x₁ < a * f y := mul_lt_mul_of_pos_left hlt ha
          have h2 : b * f x₂ ≤ b * f y := mul_le_mul_of_nonneg_left hy₂_le hb'.le
          have h3 : a * f y + b * f y = f y := by rw [← add_mul, hab, one_mul]
          linarith
        have hfy₂ : f x₂ = f y := by
          by_contra hne
          have hlt : f x₂ < f y := lt_of_le_of_ne hy₂_le hne
          have h1 : a * f x₁ ≤ a * f y := mul_le_mul_of_nonneg_left hy₁_le ha.le
          have h2 : b * f x₂ < b * f y := mul_lt_mul_of_pos_left hlt hb'
          have h3 : a * f y + b * f y = f y := by rw [← add_mul, hab, one_mul]
          linarith
        have hy₁_eq : x₁ = y := f.injective hfy₁
        have hy₂_eq : x₂ = y := f.injective hfy₂
        simp [hy₁_eq, hy₂_eq]
  exact ⟨x, y, hxy, hvert, hB_seg⟩

end ParallelPlanes
