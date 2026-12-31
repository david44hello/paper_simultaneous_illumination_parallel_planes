-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FourLine
public import ParallelPlanes.Proofs.OrderedPoints
public import ParallelPlanes.Proofs.OneExtra

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Theorem 1.2. Three levels give the full rigidity assertion, and
four levels admit a cover of size at most nine. -/
theorem three_planes {K : Set (Euc 3)} (hK : IsConvexBody K)
    (P : Project 1) (hp : Function.Surjective P) (hf : (locations P K).Finite) :
    ((locations P K).ncard ≤ 3 → HadwigerBound K) ∧
    ((locations P K).ncard ≤ 4 → illuminationNumber K ≤ 9) := by
  have h3 := three_plane_rigidity hK P hp hf
  refine ⟨h3,?_⟩
  intro hc
  by_cases hsmall : (locations P K).ncard ≤ 3
  · exact (h3 hsmall).1.trans (by decide)
  have h : FiniteProjection P K (P '' K) := ⟨hp,hK,rfl,hf⟩
  obtain ⟨x,y,hxy,hv,hs⟩ := line_vertices (projection_body h).1
  have hx : x ∈ vertSet (P '' K) := by rw [hv]; simp
  have hy : y ∈ vertSet (P '' K) := by rw [hv]; simp
  have hsub := (projected_vertices h).2.1
  have hseg : locations P K ⊆ segment ℝ x y := by rw [← hs]; exact (projection_body h).2
  obtain ⟨p,q,he,_,hs',ht',hp',hq'⟩ :=
    ordered_points hf (by omega) hseg (hsub hx) (hsub hy) hxy
  apply whole_cover (P := P) hK
  have hp0 : p ∈ locations P K := by rw [he]; simp
  have hq0 : q ∈ locations P K := by rw [he]; simp
  rw [he]
  exact four_line h hx hy hp0 hq0 hs' ht' hp' hq'

end ParallelPlanes
