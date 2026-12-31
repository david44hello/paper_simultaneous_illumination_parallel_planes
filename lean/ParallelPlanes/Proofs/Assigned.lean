-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CriticalReduction
public import ParallelPlanes.Proofs.ParallelSeven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Theorem 3.3. The assignment bound and its equality case. -/
theorem assignment {n : ℕ} (hn : 1 ≤ n) {P : Project n} {K : Set (Euc (n+2))}
    {B : Set (Euc n)} (h : FiniteProjection P K B) (hp : IsPolytope B)
    (ha : Assigned B (locations P K)) :
    illuminationNumber K ≤ 4*(vertSet B).ncard ∧
    (illuminationNumber K = 4*(vertSet B).ncard →
      ∃ X, antipodes K X ∧ X.card = 4*(vertSet B).ncard) ∧
    ((vertSet B).ncard ≤ 2^n → HadwigerBound K) := by
  exact assignment_reduction hn h ha three_sections

end ParallelPlanes
