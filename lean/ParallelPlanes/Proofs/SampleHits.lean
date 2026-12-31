-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc
public import ParallelPlanes.Proofs.Pack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t}

theorem finite_angles (h : Bodies C) : ∃ D : Finset ℝ, ∀ x : Boundary C, ∃ q ∈ D, Lit x q := by
  obtain ⟨U, _, hU⟩ := simultaneous_attained h
  have hangle : ∀ u : Plane, ∃ q : ℝ, u ≠ 0 → ‖u‖⁻¹ • u = unitVecDeg q := by
    intro u
    by_cases hu : u = 0
    · exact ⟨0, fun hne => (hne hu).elim⟩
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
          inv_mul_cancel₀ hn.ne']
      obtain ⟨q, _, hq⟩ := exists_angle_unitVecDeg hunit
      exact ⟨q, fun _ => hq⟩
  choose f hf using hangle
  refine ⟨U.image f, ?_⟩
  intro x
  obtain ⟨u, hu, hl⟩ := hU x.val.1 x.val.2 x.property
  refine ⟨f u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
  unfold Lit
  rw [← hf u hl.1]
  exact illuminates_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hl.1)) hl

theorem sample_hits {D : Finset ℝ} {A B : Boundary C → ℝ} (hs : Sample D A B)
    {k : ℕ} (hh : Hits A B k) : simultaneous C ≤ k := by
  obtain ⟨E, hE, hhit⟩ := hh
  unfold simultaneous
  apply Nat.sInf_le
  refine ⟨E.image unitVecDeg, Finset.card_image_le.trans hE, ?_⟩
  intro i z hz
  let x : Boundary C := ⟨(i, z), hz⟩
  obtain ⟨q, hq, hinside⟩ := hhit x
  exact ⟨unitVecDeg q, Finset.mem_image.mpr ⟨q, hq, rfl⟩,
    hs.2.2.2.1 x q hinside⟩

end ParallelPlanes
