-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Sharp
public import ParallelPlanes.Proofs.FiniteExtremes
public import ParallelPlanes.Proofs.Rigidity

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

/-- Any saving in a single group reduces the total. With no saving, all
the extreme points together fit within the same finite budget. -/
theorem projection_equivalence (hn : 1 ≤ n) (h : FiniteProjection P K B) :
    illuminationNumber K = budget P K B ↔ ∃ X, antipodes K X ∧
      X.card = budget P K B ∧ (X : Set (Euc (n+2))) = K.extremePoints ℝ := by
  constructor
  · intro heq
    rcases (sharp_projection hn h).2 with ⟨j,hj,U,hU,hl⟩ | ⟨hf,hc⟩
    · have hle := illuminationNumber_le_of_illuminates_extremePoints h.2.1 (U := U)
        (fun x hx => hl x hx ⟨x,hx,rfl⟩)
      omega
    · have he : atSites P K (locations P K) = K.extremePoints ℝ :=
        Set.ext fun x => ⟨fun hx => hx.1,fun hx => ⟨hx,x,hx,rfl⟩⟩
      rw [he] at hf hc
      obtain ⟨hle,ha⟩ := finite_extreme_bound (by omega) h.2.1 hf.coe_toFinset
      have hcard : hf.toFinset.card = budget P K B := by
        have : hf.toFinset.card = (K.extremePoints ℝ).ncard := by
          rw [← Set.ncard_coe_finset,hf.coe_toFinset]
        omega
      exact ⟨hf.toFinset,ha.mp (heq.trans hcard.symm),hcard,hf.coe_toFinset⟩
  · rintro ⟨X,hx,hcard,he⟩
    exact ((finite_extreme_bound (by omega) h.2.1 he).2.mpr hx).trans hcard

theorem projection_rigidity (hn : 1 ≤ n) (h : FiniteProjection P K B)
    (hc : budget P K B ≤ 2^(n+2) ∨ (locations P K).ncard + illuminationNumber B ≤ 2^(n+1)) :
    HadwigerBound K := by
  have : NeZero n := ⟨by omega⟩
  have hm : budget P K B ≤ 2^(n+2) := by
    rcases hc with hb|hb
    · exact hb
    · have hu := budget_le h
      rw [show n+2 = n+1+1 by omega, pow_succ]
      omega
  apply rigid_bound (by omega) h.2.1 _ hm (projection_bound hn h)
  intro heq
  obtain ⟨X,hx,hcard,_⟩ := (projection_equivalence hn h).mp heq
  exact ⟨X,hx,hcard⟩

end ParallelPlanes
