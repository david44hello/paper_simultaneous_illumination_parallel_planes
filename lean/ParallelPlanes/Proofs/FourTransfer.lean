-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.FourLists
public import ParallelPlanes.Proofs.TwoTransfer

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Pulling back an illuminating direction along an affine equivalence preserves illumination. -/
private lemma illuminates_preimage {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (φ : E ≃ᵃ[ℝ] F)
    {u : F} {x : E} (h : Illuminates (φ '' K) u (φ x)) :
    Illuminates K (φ.linear.symm u) x := by
  rcases h with ⟨hu, s, hs, hmem⟩
  have hne : φ.linear.symm u ≠ 0 := by
    intro h0
    apply hu
    rw [← φ.linear.apply_symm_apply u, h0, map_zero]
  have hmap : φ (x + s • φ.linear.symm u) = φ x + s • u := by
    calc φ (x + s • φ.linear.symm u)
        = φ ((s • φ.linear.symm u) +ᵥ x) := by rw [vadd_eq_add, add_comm]
      _ = φ.linear (s • φ.linear.symm u) +ᵥ φ x := φ.map_vadd _ _
      _ = φ x + s • u := by rw [vadd_eq_add, map_smul, φ.linear.apply_symm_apply, add_comm]
  have hcont : Continuous φ := by
    have heq : (φ : E → F) = fun z => φ.linear.toLinearMap z + φ 0 := by
      funext z
      calc φ z = φ (z +ᵥ (0 : E)) := by rw [vadd_eq_add, add_zero]
        _ = φ.linear z +ᵥ φ 0 := φ.map_vadd _ _
        _ = φ.linear.toLinearMap z + φ 0 := vadd_eq_add _ _
    rw [heq]
    exact (LinearMap.continuous_of_finiteDimensional φ.linear.toLinearMap).add continuous_const
  refine ⟨hne, s, hs, ?_⟩
  rw [mem_interior]
  refine ⟨φ ⁻¹' interior (φ '' K), ?_, hcont.isOpen_preimage _ isOpen_interior, ?_⟩
  · intro z hz
    have hzk : φ z ∈ φ '' K := interior_subset hz
    rcases hzk with ⟨w, hw, hwz⟩
    rw [← φ.injective hwz]
    exact hw
  · show φ (x + s • φ.linear.symm u) ∈ interior (φ '' K)
    rw [hmap]
    exact hmem

/-- Pulling back an illuminating set along an affine equivalence whose linear part equals `L`. -/
private lemma illuminatesSet_preimage_subset {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (φ : E ≃ᵃ[ℝ] F)
    {L : E ≃ₗ[ℝ] F} (hL : L = φ.linear) {S : Finset F} {T : Finset E}
    (hST : ∀ u ∈ S, L.symm u ∈ T)
    (hS : IlluminatesSet (φ '' K) S (φ '' K)) :
    IlluminatesSet K T K := by
  intro x hx
  rcases hS (φ x) ⟨x, hx, rfl⟩ with ⟨u, huS, hu⟩
  refine ⟨L.symm u, hST u huS, ?_⟩
  rw [hL]
  exact illuminates_preimage φ hu

/-- Affine transfer for `FourLists` over abstract normed spaces. -/
private lemma four_transfer_gen {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A M N W : Set E} (e f k g : E ≃ᵃ[ℝ] F)
    (hef : e.linear = f.linear) (hek : e.linear = k.linear) (heg : e.linear = g.linear)
    (h : FourLists (e '' A) (f '' M) (k '' N) (g '' W)) : FourLists A M N W := by
  rcases h with ⟨U, V, hcard, hA, hW, hM, hN⟩
  refine ⟨U.image e.linear.symm, V.image e.linear.symm, ?_, ?_, ?_, ?_, ?_⟩
  · have hU : (U.image e.linear.symm).card ≤ U.card := Finset.card_image_le
    have hV : (V.image e.linear.symm).card ≤ V.card := Finset.card_image_le
    omega
  · exact illuminatesSet_preimage_subset e rfl
      (fun _ hu => Finset.mem_image_of_mem e.linear.symm hu) hA
  · exact illuminatesSet_preimage_subset g heg
      (fun _ hu => Finset.mem_image_of_mem e.linear.symm hu) hW
  · exact illuminatesSet_preimage_subset f hef (fun u hu => by
      rcases Finset.mem_union.mp hu with huU | huV
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem e.linear.symm huU))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem e.linear.symm huV))) hM
  · exact illuminatesSet_preimage_subset k hek (fun u hu => by
      rcases Finset.mem_union.mp hu with huU | huV
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem e.linear.symm huU))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem e.linear.symm huV))) hN

theorem four_transfer {A M N W : Set Plane} (e f k g : Plane ≃ᵃ[ℝ] Z)
    (hef : e.linear = f.linear) (hek : e.linear = k.linear) (heg : e.linear = g.linear)
    (h : FourLists (e '' A) (f '' M) (k '' N) (g '' W)) : FourLists A M N W :=
  four_transfer_gen e f k g hef hek heg h

end ParallelPlanes
