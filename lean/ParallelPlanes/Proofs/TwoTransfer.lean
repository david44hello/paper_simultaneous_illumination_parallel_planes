-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Seven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem two_transfer {A M W : Set Plane} (e f g : Plane ≃ᵃ[ℝ] Z)
    (hef : e.linear = f.linear) (heg : e.linear = g.linear)
    (h : TwoLists (e '' A) (f '' M) (g '' W)) : TwoLists A M W := by
  have hcont : ∀ k : Plane ≃ᵃ[ℝ] Z, Continuous k := by
    intro k
    have hfun : ⇑k = fun x => k.linear.toLinearMap x + k 0 := by
      funext x
      have h0 : k (x +ᵥ (0 : Plane)) = k.linear x +ᵥ k 0 := k.map_vadd _ _
      simpa [vadd_eq_add] using h0
    rw [hfun]
    exact (LinearMap.continuous_of_finiteDimensional k.linear.toLinearMap).add continuous_const
  have hpull : ∀ {K : Set Plane} (k : Plane ≃ᵃ[ℝ] Z) {u : Z} {x : Plane},
      Illuminates (k '' K) u (k x) → Illuminates K (k.linear.symm u) x := by
    intro K k u x hix
    rcases hix with ⟨hu, s, hs, hmem⟩
    refine ⟨?_, s, hs, ?_⟩
    · intro h0
      apply hu
      rw [← k.linear.apply_symm_apply u, h0, map_zero]
    · have hpt : k (x + s • k.linear.symm u) = k x + s • u := by
        have h1 : k (s • k.linear.symm u +ᵥ x) = k.linear (s • k.linear.symm u) +ᵥ k x :=
          k.map_vadd _ _
        simp only [vadd_eq_add, map_smul, LinearEquiv.apply_symm_apply] at h1
        rw [add_comm x, h1, add_comm]
      have hmem' : x + s • k.linear.symm u ∈ k ⁻¹' interior (k '' K) := by
        change k (x + s • k.linear.symm u) ∈ interior (k '' K)
        rwa [hpt]
      have hsub : k ⁻¹' interior (k '' K) ⊆ K := by
        intro z hz
        have hz' : k z ∈ interior (k '' K) := hz
        obtain ⟨w, hwK, hwk⟩ := interior_subset hz'
        rwa [← k.injective hwk]
      exact interior_maximal hsub
        ((hcont k).isOpen_preimage _ isOpen_interior) hmem'
  have hmem_union : ∀ {E : Type} {U V : Finset E} {u : E},
      u ∈ U ∪ V ↔ u ∈ U ∨ u ∈ V := by
    intro E U V u
    exact Finset.mem_union
  rcases h with ⟨U, V, hcard, hA, hW, hM⟩
  refine ⟨U.image (fun u => e.linear.symm u), V.image (fun u => e.linear.symm u), ?_, ?_, ?_, ?_⟩
  · exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans hcard
  · intro x hx
    obtain ⟨u, hu, hiu⟩ := hA (e x) ⟨x, hx, rfl⟩
    exact ⟨e.linear.symm u, Finset.mem_image_of_mem _ hu, hpull e hiu⟩
  · intro x hx
    obtain ⟨u, hu, hiu⟩ := hW (g x) ⟨x, hx, rfl⟩
    refine ⟨e.linear.symm u, Finset.mem_image_of_mem _ hu, ?_⟩
    rw [heg]
    exact hpull g hiu
  · intro x hx
    obtain ⟨u, hu, hiu⟩ := hM (f x) ⟨x, hx, rfl⟩
    refine ⟨e.linear.symm u, ?_, ?_⟩
    · rw [hmem_union]
      rw [hmem_union] at hu
      rcases hu with hu | hu
      · exact Or.inl (Finset.mem_image_of_mem _ hu)
      · exact Or.inr (Finset.mem_image_of_mem _ hu)
    · rw [hef]
      exact hpull f hiu

end ParallelPlanes
