-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Pole
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem pole_cover {B : Set Plane} {R : Set Plane}
    (hb : IsConvexBody B) (hr : R ⊆ B) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ p ∈ R, ¬ Pole B f p) : minLights B R ≤ 2 := by
  obtain ⟨u,hu,_,hl⟩ := axis_lights f hf
  suffices IlluminatesSet B {u,-u} R from
    (minLights_le_of_illuminatesSet this).trans
      ((Finset.card_insert_le _ _).trans (by simp))
  intro p hp
  have hp' := hr hp
  by_cases hi : p ∈ interior B
  · exact ⟨u,by simp,illuminates_of_mem_interior hu hi⟩
  have hfro : p ∈ frontier B := by rw [hb.frontier_eq_sdiff]; exact ⟨hp',hi⟩
  have hmax : ¬∀ q ∈ B, f q ≤ f p := fun hq => h p hp (.inl hq)
  have hmin : ¬∀ q ∈ B, f p ≤ f q := fun hq => h p hp (.inr hq)
  push Not at hmax hmin
  obtain ⟨a,ha,ha'⟩ := hmax
  obtain ⟨b,hb',hb''⟩ := hmin
  rcases hl B hb a ha b hb' p hfro hb'' ha' with he|he
  · exact ⟨u,by simp,he⟩
  · exact ⟨-u,by simp,he⟩

theorem pole_costs {B : Set Plane} {K : Set (Space 2)} (h : InSquare B K)
    {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c d : Z}
    (hp : ∀ p ∈ B, Pole B f p → c ∉ slice K p ∧ d ∈ slice K p) :
    minLights B (locus K c) ≤ 2 ∧ outsideCost B (locus K d) ≤ 2 := by
  have hs : locus K c ⊆ B := fun p hpc => (h.2 (show (p,c) ∈ K from hpc)).1
  refine ⟨pole_cover h.1.1 hs f hf (fun p hpc hpol => (hp p (hs hpc) hpol).1 hpc),?_⟩
  apply csSup_le
  · exact ⟨minLights B ∅,∅,empty_subset _,isCompact_empty,rfl⟩
  · rintro _ ⟨R,hR,_,rfl⟩
    exact pole_cover h.1.1 (hR.trans sdiff_subset) f hf
      (fun p hpr hpol => (hR hpr).2 (hp p (hR hpr).1 hpol).2)

end ParallelPlanes
