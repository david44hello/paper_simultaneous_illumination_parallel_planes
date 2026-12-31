-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Sections

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {a : Euc (n+2)} {p : Euc n}

private theorem linear_eq_zero_of_interior_max
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} (hx : x ∈ interior S)
    (f : E →ₗ[ℝ] ℝ) (hmax : ∀ y ∈ S, f y ≤ f x) : f = 0 := by
  have hn : ∀ u : E, f u ≤ 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    obtain ⟨_, t, ht, hxt⟩ := illuminates_of_mem_interior hu hx
    have he := hmax _ (interior_subset hxt)
    rw [map_add, map_smul, smul_eq_mul] at he
    by_contra h
    have hpos : 0 < f u := lt_of_not_ge h
    exact (not_lt_of_ge he) (lt_add_of_pos_right _ (mul_pos ht hpos))
  apply LinearMap.ext
  intro u
  change f u = 0
  have hneg := hn (-u)
  rw [map_neg] at hneg
  exact le_antisymm (hn u) (by linarith only [hneg])

theorem lift_interior (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {B : Set (Euc n)}
    (h : FiniteProjection P K B) (ha : a ∈ fiber (r := 2) P K p)
    {z : Plane} (hz : z ∈ interior (localPlane ι K a))
    {w : Euc (n+2)} (hw : Illuminates B (P w) p) : Illuminates K w (planePoint ι a z) := by
  have hwne : w ≠ 0 := by
    intro he
    apply hw.1
    rw [he, map_zero]
  by_cases hx : planePoint ι a z ∈ interior K
  · exact illuminates_of_mem_interior hwne hx
  have hfront : planePoint ι a z ∈ frontier K := by
    rw [h.2.1.frontier_eq_sdiff]
    have hz' : z ∈ localPlane ι K a := interior_subset hz
    exact ⟨hz', hx⟩
  apply (illuminates_iff_forall_outwardNormal_neg h.2.1 hfront hwne).2
  intro f hf
  have hrest : f.comp ((LinearMap.ker P).subtype.comp ι.toLinearEquiv.toLinearMap) = 0 := by
    apply linear_eq_zero_of_interior_max hz
    intro y hy
    have hle := hf.2.2 (planePoint ι a y) hy
    unfold planePoint at hle
    rw [map_add, map_add] at hle
    exact le_of_add_le_add_left hle
  have hker : ∀ d : Euc (n+2), P d = 0 → f d = 0 := by
    intro d hd
    obtain ⟨u, hu⟩ := ι.surjective (⟨d, hd⟩ : LinearMap.ker P)
    have hzero : f (ι u : Euc (n+2)) = 0 := DFunLike.congr_fun hrest u
    rw [hu] at hzero
    exact hzero
  have hbound : ∀ y ∈ P ⁻¹' B, f y ≤ f (planePoint ι a z) := by
    intro y hy
    change P y ∈ B at hy
    rw [← h.2.2.1] at hy
    obtain ⟨b, hb, hby⟩ := hy
    have hsub := hker (b - y) (by rw [map_sub, hby, sub_self])
    rw [map_sub, sub_eq_zero] at hsub
    rw [← hsub]
    exact hf.2.2 b hb
  obtain ⟨_, s, hs, hstep⟩ := hw
  have hinside : planePoint ι a z + s • w ∈ interior (P ⁻¹' B) := by
    have hopen : IsOpen (P ⁻¹' interior B) :=
      isOpen_interior.preimage P.continuous_of_finiteDimensional
    have hsub : P ⁻¹' interior B ⊆ P ⁻¹' B := by
      intro y hy
      change P y ∈ interior B at hy
      change P y ∈ B
      exact interior_subset hy
    have hmem : planePoint ι a z + s • w ∈ P ⁻¹' interior B := by
      change P (planePoint ι a z + s • w) ∈ interior B
      rw [map_add, map_smul, plane_mem ι ha z]
      exact hstep
    exact interior_maximal hsub hopen hmem
  by_contra hneg
  have hnonneg : 0 ≤ f w := le_of_not_gt hneg
  apply hf.2.1
  apply linear_eq_zero_of_interior_max hinside
  intro y hy
  refine (hbound y hy).trans ?_
  rw [map_add, map_smul, smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg hs.le hnonneg)

end ParallelPlanes
