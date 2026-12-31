-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Polygon

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem route_interior (hb : IsConvexBody B) {T : Set Plane} (ht : Convex ℝ T)
    (hne : T.Nontrivial) {U : Finset Plane}
    (hc : ∀ p ∈ frontier B, ∃ h ∈ U, OnRoute T h p) :
    ∀ p ∈ B, ∃ h ∈ U, OnRoute T h p := by
  intro p hp
  obtain ⟨x,hx,y,hy,hxy⟩ := hne
  obtain ⟨z,hz,hzp⟩ : ∃ z ∈ T, p ≠ z := by
    by_cases h : p = x
    · exact ⟨y,hy,h.symm ▸ hxy⟩
    exact ⟨x,hx,h⟩
  let d := p-z
  have hd : d ≠ 0 := sub_ne_zero.mpr hzp
  have hdn := norm_pos_iff.mpr hd
  let A := {t : ℝ | 1 ≤ t ∧ z + t • d ∈ B}
  have hA : IsClosed A := isClosed_Ici.inter
    (hb.isClosed.preimage (show Continuous (fun t : ℝ => z + t • d) by fun_prop))
  have h1 : (1 : ℝ) ∈ A := ⟨le_rfl,by simpa [d] using hp⟩
  obtain ⟨b,_,hmax⟩ := hb.isCompact.exists_isMaxOn hb.nonempty
    (show ContinuousOn (fun q : Plane => ‖q-z‖) B by fun_prop)
  have hs : A ⊆ Icc 1 (‖b-z‖/‖d‖) := by
    rintro r ⟨hr,hz'⟩
    have hh : ‖z+r • d-z‖ ≤ ‖b-z‖ := hmax hz'
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ r)] at hh
    exact ⟨hr,(le_div_iff₀ hdn).mpr hh⟩
  obtain ⟨r,hr,hm⟩ := (isCompact_Icc.of_isClosed_subset hA hs).exists_isMaxOn
    ⟨1,h1⟩ continuous_id.continuousOn
  have hr1 := hr.1
  have hrpos : 0 < r := by linarith
  have hf : z + r • d ∈ frontier B := by
    rw [hb.frontier_eq_sdiff]
    refine ⟨hr.2,fun hi => ?_⟩
    obtain ⟨_,s,hs',hs''⟩ := illuminates_of_mem_interior hd hi
    have hle : r+s ≤ r := hm (show r+s ∈ A from
      ⟨by linarith,by rw [add_smul,← add_assoc]; exact interior_subset hs''⟩)
    linarith
  obtain ⟨u,hu,t,ht',ht''⟩ := hc _ hf
  refine ⟨u,hu,r⁻¹*t,mul_pos (inv_pos.mpr hrpos) ht',?_⟩
  have hh := ht hz ht'' (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1))
    (inv_pos.mpr hrpos).le (sub_add_cancel _ _)
  rwa [smul_add,smul_add,smul_smul,inv_mul_cancel₀ hrpos.ne',one_smul,smul_smul,
    ← add_assoc,← add_assoc,← add_smul,sub_add_cancel,one_smul,
    show z+d=p by dsimp [d]; abel] at hh

end ParallelPlanes
