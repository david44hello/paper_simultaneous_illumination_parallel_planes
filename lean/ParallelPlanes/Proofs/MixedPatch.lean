-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.SixPatch
public import ParallelPlanes.Proofs.MixedIncident

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem mixed_patch (h : InSquare B K) (hs : HitsSides B K) (hm : Mixed B K)
    (hcross : Crosses K (fun z => z.1+z.2-1)) {U : Finset (Space 2)}
    {u : Plane} (hl : ∀ x ∈ unlit K U, Illuminates B u x.1) :
    illuminationNumber K ≤ U.card + 6 := by
  let G := Prod.fst '' unlit K U
  have hk := h.1.2.1
  have hg : IsCompact G := (compact_unlit hk.isCompact).image continuous_fst
  have hin : Inward B G := ⟨u,by rintro _ ⟨x,hx,rfl⟩; exact hl x hx⟩
  have h6 := six_patch h hs hcross (fun p hp => mixed_incident (hm p hp)) hg hin
  obtain ⟨V,hv,hV⟩ := exists_minLights_attained hk (show aboveSet K G ⊆ K from inter_subset_left)
  have hall : IlluminatesSet K (U ∪ V) K := by
    intro x hx
    by_cases hy : ∃ d ∈ U, Illuminates K d x
    · obtain ⟨d,hd,hd'⟩ := hy
      exact ⟨d,Finset.mem_union_left _ hd,hd'⟩
    obtain ⟨d,hd,hd'⟩ := hV x ⟨hx,x,⟨hx,hy⟩,rfl⟩
    exact ⟨d,Finset.mem_union_right _ hd,hd'⟩
  rw [← minLights_body hk]
  exact (minLights_le_of_illuminatesSet hall).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hv.le.trans h6) _))

end ParallelPlanes
