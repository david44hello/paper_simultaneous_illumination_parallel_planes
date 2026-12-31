-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Sections

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {a : Euc (n+2)} {p : Euc n}

private theorem planePoint_injective (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    (a : Euc (n+2)) : Function.Injective (planePoint ι a) := by
  intro u v huv
  apply ι.injective
  apply Subtype.ext
  unfold planePoint at huv
  exact add_left_cancel huv

private theorem planePoint_openSegment (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    (a : Euc (n+2)) {u v z : Plane} (hz : z ∈ openSegment ℝ u v) :
    planePoint ι a z ∈ openSegment ℝ (planePoint ι a u) (planePoint ι a v) := by
  rcases hz with ⟨r, s, hr, hs, hrs, rfl⟩
  refine ⟨r, s, hr, hs, hrs, ?_⟩
  unfold planePoint
  rw [map_add, map_smul, map_smul]
  change r • (a + (ι u : Euc (n+2))) + s • (a + (ι v : Euc (n+2))) =
    a + (r • (ι u : Euc (n+2)) + s • (ι v : Euc (n+2)))
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul]

theorem retain_extremes (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    (ha : a ∈ fiber (r := 2) P K p) :
    {x ∈ K.extremePoints ℝ | P x = p} ⊆ planePoint ι a '' (localPlane ι K a).extremePoints ℝ := by
  rintro x ⟨hx, hpx⟩
  have hxf : x ∈ fiber (r := 2) P K p := ⟨hx.1, hpx⟩
  rw [← fiber_in_coordinates ι ha] at hxf
  obtain ⟨z, hz, rfl⟩ := hxf
  have hmaps : MapsTo (planePoint ι a) (localPlane ι K a) K :=
    fun _ hw => hw
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  intro u hu v hv hseg
  apply planePoint_injective ι a
  exact hx.2 (hmaps hu) (hmaps hv) (planePoint_openSegment ι a hseg)

end ParallelPlanes
