-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.SectionChart

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem chart_mix {A M W : Set Plane} (hm : Straddles A M W)
    (e f g : Plane ≃ᵃ[ℝ] Z) (hef : e.linear = f.linear) (heg : e.linear = g.linear) :
    MixZ (e '' A) (f '' M) (g '' W) := by
  obtain ⟨a, b, ha, hb, hab, hM⟩ := hm
  refine ⟨a, b, f 0 - a • e 0 - b • g 0, ha, hb, hab, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine ⟨a • x + b • y, hM x hx y hy, ?_⟩
  have hlin (h : Plane ≃ᵃ[ℝ] Z) (v : Plane) : h v = h.linear v + h 0 := by
    have hv : h (v +ᵥ (0 : Plane)) = h.linear v +ᵥ h 0 := by rw [h.map_vadd]
    simp only [vadd_eq_add, add_zero] at hv
    exact hv
  rw [hlin f (a • x + b • y), hlin e x, hlin g y, map_add, map_smul, map_smul, ← hef, ← heg]
  module

end ParallelPlanes
