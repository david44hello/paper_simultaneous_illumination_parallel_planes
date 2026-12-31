-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LiftGroup
public import ParallelPlanes.Proofs.ProjectionCost
public import ParallelPlanes.Proofs.Grouping
public import ParallelPlanes.Proofs.AxisBound

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

/-- The first inequality of Theorem 3.2 allows any valid partition. -/
theorem partition_bound (h : FiniteProjection P K B)
    {m : ℕ} {G : Fin m → Finset (Euc n)} (hg : Grouping B (sites P K 2) G) :
    illuminationNumber K ≤ 2 * (sites P K 1).ncard + (sites P K 0).ncard +
      ∑ i, planarNumber (G i).card := by
  apply cover_bound h
  have hs (i : Fin m) : (G i : Set (Euc n)) ⊆ sites P K 2 := by
    rw [← hg.2.2]
    exact Set.subset_iUnion (fun j => (G j : Set (Euc n))) i
  rw [← hg.2.2]
  exact cover_iUnion (G := fun i => (G i : Set (Euc n))) (m := fun i => planarNumber (G i).card)
    (fun i => full_group h _ (hs i) (hg.1 i).1 (hg.1 i).2)

/-- The second inequality of Theorem 3.2 uses a minimum partition. -/
theorem partition_budget {G : Fin (groupCount P K B) → Finset (Euc n)}
    (hg : Grouping B (sites P K 2) G) :
    2 * (sites P K 1).ncard + (sites P K 0).ncard +
      (∑ i, planarNumber (G i).card) ≤ budget P K B := by
  have hu := grouping_estimate hg planar_two_extra
  unfold budget
  omega

theorem projection_bound (hn : 1 ≤ n) (h : FiniteProjection P K B) :
    illuminationNumber K ≤ budget P K B := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hb,hs⟩ := projection_body h
  have hf : (sites P K 2).Finite := h.2.2.2.subset (fun _ ha => ha.1)
  obtain ⟨G,hG⟩ := optimal_grouping hb hf (fun _ ha => hs ha.1)
  exact (partition_bound h hG).trans (partition_budget hG)

theorem small_projection (hn : 1 ≤ n) (h : FiniteProjection P K B)
    (hc : budget P K B ≤ 2^(n+2) ∨ (locations P K).ncard + illuminationNumber B ≤ 2^(n+1)) :
    illuminationNumber K ≤ 2^(n+2) := by
  have : NeZero n := ⟨by omega⟩
  apply (projection_bound hn h).trans
  rcases hc with hb | hb
  · exact hb
  · have hu := budget_le h
    rw [show n+2 = n+1+1 by omega, pow_succ]
    omega

end ParallelPlanes
