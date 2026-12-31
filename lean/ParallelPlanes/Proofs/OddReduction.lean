-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.NonisolatedReduction
public import ParallelPlanes.Proofs.CubeLift

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

/-- Under non-isolated corner contacts it suffices to deal with paired
polygons of 2k sides for odd k. The alternating corner and independence
conditions apply to the same cyclic ordering. -/
theorem odd_reduction (h : InSquare B K) (hs : HitsSides B K)
    (hi : ∀ p ∈ B.extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c)
    (hg : 16 < illuminationNumber K) :
    ∃ (k : ℕ) (a : ℕ → ℝ) (v : ℕ → Plane), 3 ≤ k ∧ Odd k ∧ Paired B k ∧ FanChain B k a v ∧
      (LargeMark B K (0,1) ∨ LargeMark B K (1,0)) ∧
      (LargeMark B K (0,0) ∨ LargeMark B K (1,1)) ∧
      ∀ c ∈ corners,
        (∀ i, v i ∈ locus K c → v (i+1) ∉ locus K c ∧ v (i+k) ∉ locus K c) ∧
        (LargeMark B K c → ∀ i, (v i ∈ locus K c ↔ (Even i ↔ v 0 ∈ locus K c))) :=
  nonisolated_reduction h hs hi (fun hb => hg.not_ge (box_base h hs hb)) hg

end ParallelPlanes
