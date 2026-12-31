-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FiniteProjection
public import ParallelPlanes.Proofs.Diagonal
public import ParallelPlanes.Proofs.Few
public import ParallelPlanes.Proofs.BeyondOne
public import ParallelPlanes.Proofs.Universal
public import ParallelPlanes.Proofs.TripleBound
public import ParallelPlanes.Proofs.EdgeSave
public import ParallelPlanes.Proofs.CriticalPair
public import ParallelPlanes.Proofs.PlanarExact
public import ParallelPlanes.Proofs.CriticalReduction
public import ParallelPlanes.Proofs.Assigned
public import ParallelPlanes.Proofs.OneExtra
public import ParallelPlanes.Proofs.ThreePlanes
public import ParallelPlanes.Proofs.SpectrumExamples
public import ParallelPlanes.Proofs.Spectrum
public import ParallelPlanes.Proofs.InnerPolygon
public import ParallelPlanes.Proofs.NonisolatedReduction
public import ParallelPlanes.Proofs.OddReduction
public import ParallelPlanes.Proofs.TriangleArcs
public import ParallelPlanes.Proofs.FloorSix
public import ParallelPlanes.Proofs.Nonisolated
public import ParallelPlanes.Proofs.LargeThree
public import ParallelPlanes.Proofs.ThreePositions
public import ParallelPlanes.Proofs.TwoExtraReduction
public import ParallelPlanes.Proofs.OneTurn

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Theorem 3.2. Group cost, equality characterization and rigidity. -/
theorem finite_projection {n : ℕ} (hn : 1 ≤ n) {P : Project n} {K : Set (Euc (n+2))}
    {B : Set (Euc n)} (h : FiniteProjection P K B) :
    (∀ m : ℕ, ∀ G : Fin m → Finset (Euc n), Grouping B (sites P K 2) G →
      illuminationNumber K ≤ 2*(sites P K 1).ncard + (sites P K 0).ncard +
        ∑ i, planarNumber (G i).card) ∧
    (∀ G : Fin (groupCount P K B) → Finset (Euc n), Grouping B (sites P K 2) G →
      2*(sites P K 1).ncard + (sites P K 0).ncard +
        (∑ i, planarNumber (G i).card) ≤ budget P K B) ∧
    illuminationNumber K ≤ budget P K B ∧
    (illuminationNumber K = budget P K B ↔ ∃ X, antipodes K X ∧
      X.card = budget P K B ∧ (X : Set (Euc (n+2))) = K.extremePoints ℝ) ∧
    ((budget P K B ≤ 2^(n+2) ∨ (locations P K).ncard + illuminationNumber B ≤ 2^(n+1)) →
      HadwigerBound K) := by
  exact ⟨fun _ _ hg => partition_bound h hg,fun _ hg => partition_budget hg,
    projection_bound hn h,projection_equivalence hn h,projection_rigidity hn h⟩

end ParallelPlanes
