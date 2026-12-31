-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Sliding
public import ParallelPlanes.Proofs.PlanarBasic

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane}

theorem shift_pair (hM : IsConvexBody M) (he : SameShift W M) :
    simultaneous ![W,M] ≤ 4 := by
  obtain ⟨v, hv⟩ := he
  obtain ⟨U, hUcard, hUillum⟩ := exists_minLights_attained hM hM.frontier_subset
  have hUle : U.card ≤ 4 := by
    rw [hUcard]
    exact (levi_planar_illumination hM).1
  have hcont : Continuous (fun z : Plane => z + v) := continuous_id.add continuous_const
  have hInt : ∀ y : Plane, y + v ∈ interior M → y ∈ interior W := by
    intro y hy
    refine interior_maximal ?_ (hcont.isOpen_preimage (interior M) isOpen_interior) hy
    intro z hz
    have hzM : z + v ∈ M := interior_subset hz
    rw [← hv] at hzM
    rcases hzM with ⟨w, hw, hwz⟩
    have hEq : w = z := add_right_cancel hwz
    rw [← hEq]
    exact hw
  have hcl : closure W ⊆ (fun z : Plane => z + v) ⁻¹' closure M :=
    closure_minimal
      (fun w hw => subset_closure (by rw [← hv]; exact ⟨w, hw, rfl⟩))
      ⟨hcont.isOpen_preimage (closure M)ᶜ isClosed_closure.isOpen_compl⟩
  refine Nat.sInf_le ⟨U, hUle, ?_⟩
  intro i
  rcases i with ⟨_ | _ | n, hn⟩
  · change IlluminatesSet W U (frontier W)
    intro x hx
    have hxv : x + v ∈ frontier M :=
      ⟨hcl hx.1, fun h => hx.2 (hInt x h)⟩
    obtain ⟨u, huU, hu0, s, hs, hxs⟩ := hUillum (x + v) hxv
    refine ⟨u, huU, hu0, s, hs, ?_⟩
    exact hInt (x + s • u) (by rw [add_right_comm]; exact hxs)
  · change IlluminatesSet M U (frontier M)
    exact hUillum
  · omega

end ParallelPlanes
