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

theorem opposite_low (hA : IsConvexBody A) (h : LongEdge A a b g) (he : e ∈ frontier A)
    (hu : ∀ z ∈ A, g z = g e → z = e) : ∀ z ∈ A, g e ≤ g z := by
  obtain ⟨ha, hb, f, hfab, _⟩ := h.anti
  have heA : e ∈ A := hA.frontier_subset he
  have hge_le : g e ≤ g a := h.top e heA
  have hge_lt : g e < g a := by
    refine lt_of_le_of_ne hge_le ?_
    intro hga
    have hae : a = e := hu a ha hga.symm
    have hbe : b = e := hu b hb (h.level.trans hga.symm)
    rw [hae, hbe] at hfab
    exact lt_irrefl _ hfab
  have hnot : e ∉ interior A := by
    have he' := he
    rw [hA.frontier_eq_sdiff] at he'
    exact he'.2
  intro z hz
  by_contra hlt
  have hze : g z < g e := not_le.mp hlt
  obtain ⟨v, _, hgv, hlights⟩ := axis_lights g h.nz
  have hstep : ∀ u : Plane, g u = 0 → ¬ Illuminates A u e := by
    intro u hgu hill
    rcases hill with ⟨_, s, _, hmem⟩
    have hgy : g (e + s • u) = g e := by
      simp [hgu]
    have hye : e + s • u = e := hu _ (interior_subset hmem) hgy
    rw [hye] at hmem
    exact hnot hmem
  rcases hlights A hA a ha z hz e he hze hge_lt with hv | hnv
  · exact hstep v hgv hv
  · exact hstep (-v) (by simp [hgv]) hnv

end ParallelPlanes
