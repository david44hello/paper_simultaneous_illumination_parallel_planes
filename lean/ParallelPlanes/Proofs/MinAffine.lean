-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem illuminates_affine (e : E ≃ᵃ[ℝ] F) {K : Set E} {u x : E}
    (h : Illuminates K u x) :
    Illuminates (e '' K) (e.linear u) (e x) := by
  obtain ⟨hu, s, hs, hxs⟩ := h
  refine ⟨?_, s, hs, ?_⟩
  · intro hz
    exact hu (e.linear.injective (hz.trans (map_zero e.linear).symm))
  · change e x + s • e.linear u ∈ interior ((affineEquivHomeo e) '' K)
    rw [← (affineEquivHomeo e).image_interior]
    refine ⟨x + s • u, hxs, ?_⟩
    change e (x + s • u) = e x + s • e.linear u
    rw [add_comm x, add_comm (e x), ← map_smul e.linear]
    change e.toAffineMap ((s • u) +ᵥ x) =
      e.toAffineMap.linear (s • u) +ᵥ e.toAffineMap x
    rw [e.toAffineMap.map_vadd]

private theorem lights_affine_forward (e : E ≃ᵃ[ℝ] F) {K X : Set E} {m : ℕ}
    (h : ∃ U : Finset E, U.card ≤ m ∧ IlluminatesSet K U X) :
    ∃ V : Finset F, V.card ≤ m ∧ IlluminatesSet (e '' K) V (e '' X) := by
  obtain ⟨U, hcard, hU⟩ := h
  refine ⟨U.image e.linear, Finset.card_image_le.trans hcard, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, hux⟩ := hU x hx
  exact ⟨e.linear u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
    illuminates_affine e hux⟩

theorem cost_affine (e : E ≃ᵃ[ℝ] F) (K X : Set E) :
    minLights (e '' K) (e '' X) = minLights K X := by
  have hinv (S : Set E) : e.symm '' (e '' S) = S := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [e.symm_apply_apply] using hy
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  unfold minLights
  apply congrArg (sInf : Set ℕ → ℕ)
  ext m
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    simpa only [hinv] using lights_affine_forward e.symm h
  · exact lights_affine_forward e

theorem cost_inclusion [Nontrivial E] {K L X : Set E} (hl : IsConvexBody L)
    (hs : L ⊆ K) (hx : X ⊆ L) : minLights K X ≤ minLights L X := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hl hx
  rw [← hcard]
  apply minLights_le_of_illuminatesSet
  intro x hxx
  obtain ⟨u, hu, hne, s, hpos, hmem⟩ := hU x hxx
  exact ⟨u, hu, hne, s, hpos, interior_mono hs hmem⟩

end ParallelPlanes
