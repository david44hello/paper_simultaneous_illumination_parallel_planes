-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ArcCover

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Theorem 1.8. Two illuminated arcs and a mixed patch, or three arcs
covering the entire polygon with no assumptions on unit chords. -/
theorem inner_polygon {k : ℕ} (hk : 4 ≤ k) {B : Set Plane} {K : Set (Space 2)}
    (h : InSquare B K) (hp : Paired B k)
    (ho : ∀ L, Edge B L → ∀ c ∈ corners, ∃ p ∈ L, c ∈ slice K p) :
    (HitsSides B K → Mixed B K → illuminationNumber K ≤ 14) ∧
    (8 ≤ k → illuminationNumber K ≤ 12) := by
  obtain ⟨a,v,hv⟩ := make_chain h.1.1 hp (by omega)
  exact ⟨hv.arc_fourteen h ho hk,hv.arc_twelve h ho⟩

end ParallelPlanes
