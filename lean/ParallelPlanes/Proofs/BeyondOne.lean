-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.BoxGap
public import ParallelPlanes.Proofs.Few
public import ParallelPlanes.Proofs.FiniteProjection
public import ParallelPlanes.Proofs.ExtremeProduct

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

theorem projected_vertices (h : FiniteProjection P K B) :
    IsPolytope B ∧ vertSet B ⊆ locations P K ∧ (vertSet B).ncard ≤ (locations P K).ncard := by
  have he : B = convexHull ℝ (locations P K) := by
    unfold locations
    rw [← LinearMap.image_convexHull, convexHull_extremePoints_eq h.2.1.isCompact h.2.1.convex]
    exact h.2.2.1.symm
  have hs : vertSet B ⊆ locations P K := by
    rw [he]
    exact extremePoints_convexHull_subset
  refine ⟨⟨h.2.2.2.toFinset,?_⟩,hs,Set.ncard_le_ncard hs h.2.2.2⟩
  rw [h.2.2.2.coe_toFinset]
  exact he

theorem projected_base_bound (hn : 2 ≤ n) (h : FiniteProjection P K B)
    (hc : (locations P K).ncard ≤ 2^n+2) (hnp : ¬IsParallelotope B) :
    illuminationNumber B ≤ 2^n-1 := by
  obtain ⟨hp,_,hle⟩ := projected_vertices h
  exact polytope_few_vertices hn (projection_body h).1 hp hnp (hle.trans hc)

theorem at_most_cube (hn : 2 ≤ n) (h : FiniteProjection P K B)
    (hc : (locations P K).ncard ≤ 2^n) :
    HadwigerBound K ∧ (¬ IsParallelotope B → illuminationNumber K ≤ 4*2^n-1) := by
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hpos : 0 < 2^n := by positivity
  have hu : illuminationNumber B ≤ 2^n := by
    by_cases hp : IsParallelotope B
    · exact (hp.illuminationNumber hn1).le
    · exact (projected_base_bound hn h (by omega) hp).trans (by omega)
  refine ⟨projection_rigidity hn1 h (.inr (by rw [pow_succ]; omega)),?_⟩
  intro hnp
  have hb := projected_base_bound hn h (by omega) hnp
  exact (projection_bound hn1 h).trans ((budget_le h).trans (by omega))

/-- The non-parallelotope-base case of Theorem 1.4(b). A projected cube
cannot have exactly one location more than a basis cube. -/
theorem beyond_one (hn : 2 ≤ n) (h : FiniteProjection P K B)
    (hc : (locations P K).ncard ≤ 2^n+1) (hnp : ¬ IsParallelotope B) :
    HadwigerBound K ∧ illuminationNumber K ≤ 4*2^n-1 := by
  have hn1 : 1 ≤ n := by omega
  have h4 : 4 ≤ 2^n := (show 4 = 2^2 by decide).le.trans (Nat.pow_le_pow_right (by decide) hn)
  have hu := projected_base_bound hn h (by omega) hnp
  have hb := projection_rigidity hn1 h (.inr (by rw [pow_succ]; omega))
  refine ⟨hb,?_⟩
  by_cases hx : (locations P K).ncard ≤ 2^n
  · exact (at_most_cube hn h hx).2 hnp
  have hnk : ¬ IsParallelotope K := by
    intro hk
    have hg := box_gap h hk
    omega
  have hne := hb.2.not.mpr hnk
  have hlt := lt_of_le_of_ne hb.1 hne
  rw [pow_add] at hlt
  norm_num at hlt
  omega

end ParallelPlanes
