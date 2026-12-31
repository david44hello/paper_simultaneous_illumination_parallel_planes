-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PlanarUpper
public import ParallelPlanes.Proofs.AngleExamples
public import ParallelPlanes.Proofs.ThinBoxes
public import ParallelPlanes.Proofs.OppositeTriangles

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem planar_value (t : ℕ) (ht : 1 ≤ t) : planarNumber t = planarValue t := by
  refine le_antisymm (Nat.sInf_le fun _ => planar_upper ht) ?_
  have lower : ∀ C : Family t, Bodies C → packing C ≤ planarNumber t :=
    fun _ hc => (packing_bound hc).1.trans (planar_bound hc).1
  by_cases h1 : t = 1
  · subst t
    rw [planar_one]
    decide
  by_cases h2 : t = 2
  · subst t
    obtain ⟨C,hc,h⟩ := opposite_triangles
    exact h.trans (lower C hc)
  by_cases h3 : t = 3
  · subst t
    obtain ⟨C,hc,_,h⟩ := example_3
    exact h.trans (lower C hc)
  by_cases h4 : t = 4
  · subst t
    obtain ⟨C,hc,_,h⟩ := example_4
    exact h.trans (lower C hc)
  obtain ⟨C,hc,_,h⟩ := thin_parallelograms t
  simpa [planarValue,h1,h2,h3,h4] using h.trans (lower C hc)

/-- Exact planar simultaneous illumination, including the sharp angular thresholds. -/
theorem planar_b :
    (∀ t : ℕ, 1 ≤ t → planarNumber t = planarValue t) ∧
    (∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      (AttainsAngle 3 7 φ ↔ φ ≤ 45) ∧ (AttainsAngle 4 9 φ ↔ φ ≤ 30)) ∧
    (∀ t : ℕ, 2 ≤ t → ∀ C : Family t, Bodies C → (∃ i, IsParallelotope (C i)) →
       simultaneous C ≤ 2*t) := by
  refine ⟨planar_value,?_,fun _ ht _ => planar_box ht⟩
  intro φ hφ hm
  constructor
  · constructor
    · rintro ⟨C,hc,ha,he⟩
      have h := high_angle (by decide) hc (by rw [he]; decide) hφ hm ha
      norm_num at h
      linarith
    · intro h
      obtain ⟨C,hc,ha,hp⟩ := example_3
      exact ⟨C,hc,fun i => light_mono (ha i) h,le_antisymm
        (planar_upper (by decide) hc) (hp.trans (packing_bound hc).1)⟩
  · constructor
    · rintro ⟨C,hc,ha,he⟩
      have h := high_angle (by decide) hc (by rw [he]; decide) hφ hm ha
      norm_num at h
      linarith
    · intro h
      obtain ⟨C,hc,ha,hp⟩ := example_4
      exact ⟨C,hc,fun i => light_mono (ha i) h,le_antisymm
        (planar_upper (by decide) hc) (hp.trans (packing_bound hc).1)⟩

end ParallelPlanes
