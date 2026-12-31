-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Spikes

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A S : Set Plane} {x u : Plane} {a b q : ℝ}

theorem spike_cap (ha : a < b) (hb : b < a+180) (hu : ‖u‖ = 1) :
    (1 ≤ inner ℝ u (spike a b) ↔ ∃ θ ∈ Icc (b-270) (a-90), unitVecDeg θ = u) ∧
    (1 < inner ℝ u (spike a b) → ∃ θ ∈ Ioo (b-270) (a-90), unitVecDeg θ = u) := by
  have hcos_pos : 0 < Real.cos (degToRad ((180 - (b - a)) / 2)) := by
    apply Real.cos_pos_of_mem_Ioo
    rw [degToRad]
    constructor <;> nlinarith [Real.pi_pos]
  have hinner : inner ℝ u (spike a b) =
      (Real.cos (degToRad ((180 - (b - a)) / 2)))⁻¹ *
        inner ℝ u (unitVecDeg ((a + b) / 2 - 180)) := by
    rw [spike, inner_smul_right]
  have h1 : 1 ≤ inner ℝ u (spike a b) ↔ ∃ θ ∈ Icc (b - 270) (a - 90), unitVecDeg θ = u := by
    have hle : 1 ≤ inner ℝ u (spike a b) ↔
        Real.cos (degToRad ((180 - (b - a)) / 2)) ≤ inner ℝ u (unitVecDeg ((a + b) / 2 - 180)) := by
      rw [hinner]
      constructor
      · intro h
        have h' := mul_le_mul_of_nonneg_left h hcos_pos.le
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hcos_pos.ne', one_mul] at h'
        exact h'
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hcos_pos.le)
        rw [inv_mul_cancel₀ hcos_pos.ne'] at h'
        exact h'
    rw [hle]
    have hcap := closedArcDeg_eq_inner_cap ((a + b) / 2 - 180) (180 - (b - a))
      (by linarith) (by linarith)
    have hlo : (a + b) / 2 - 180 - (180 - (b - a)) / 2 = b - 270 := by ring
    have hhi : b - 270 + (180 - (b - a)) = a - 90 := by ring
    rw [hlo] at hcap
    have hmem := Set.ext_iff.mp hcap u
    simp only [closedArcDeg, mem_setOf_eq, hhi] at hmem
    constructor
    · intro h
      obtain ⟨θ, hθ, heq⟩ := hmem.mpr ⟨hu, h⟩
      exact ⟨θ, hθ, heq.symm⟩
    · rintro ⟨θ, hθ, heq⟩
      exact (hmem.mp ⟨θ, hθ, heq.symm⟩).2
  refine ⟨h1, fun hlt => ?_⟩
  obtain ⟨θ, hθ, heq⟩ := h1.mp hlt.le
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, heq⟩
  · intro hθ_lo
    rw [hinner, ← heq, ← hθ_lo, unitVecDeg_inner] at hlt
    have hdeg : degToRad (b - 270 - ((a + b) / 2 - 180)) = -degToRad ((180 - (b - a)) / 2) := by
      simp only [degToRad]
      ring
    rw [hdeg, Real.cos_neg, inv_mul_cancel₀ hcos_pos.ne'] at hlt
    exact lt_irrefl 1 hlt
  · intro hθ_hi
    rw [hinner, ← heq, hθ_hi, unitVecDeg_inner] at hlt
    have hang : a - 90 - ((a + b) / 2 - 180) = (180 - (b - a)) / 2 := by ring
    rw [hang, inv_mul_cancel₀ hcos_pos.ne'] at hlt
    exact lt_irrefl 1 hlt

end ParallelPlanes
