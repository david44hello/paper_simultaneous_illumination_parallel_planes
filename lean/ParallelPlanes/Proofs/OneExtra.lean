-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Assigned
public import ParallelPlanes.Proofs.BeyondOne
public import ParallelPlanes.Proofs.BoxVertices
public import ParallelPlanes.Proofs.LineVertices
public import ParallelPlanes.Proofs.PointFace

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem single_assignment (h : FiniteProjection P K B)
    (hc : (locations P K).ncard ≤ (vertSet B).ncard + 1) :
    Assigned B (locations P K) := by
  obtain ⟨ht,hsub,_⟩ := projected_vertices h
  have hh := ncard_sdiff_add_ncard_of_subset hsub h.2.2.2
  have hs := (Set.ncard_le_one (h.2.2.2.sdiff (t := vertSet B))).mp (by omega)
  choose! F hv hf using fun p (hp : p ∈ locations P K \ vertSet B) =>
    point_face ht ((projection_body h).2 hp.1) hp.2
  exact ⟨F,fun p hp => ⟨hv p hp,hf p hp⟩,fun p hp q hq hn => (hn (hs p hp q hq)).elim⟩

/-- Theorem 1.4(b), including the strict bound for a non-parallelotope base. -/
theorem one_extra (hn : 2 ≤ n) (h : FiniteProjection P K B)
    (hc : (locations P K).ncard ≤ 2^n+1) :
    HadwigerBound K ∧ (¬ IsParallelotope B → illuminationNumber K ≤ 4*2^n-1) := by
  by_cases hb : IsParallelotope B
  · have hv := box_vertices hb
    have ha := single_assignment h (by rwa [hv])
    exact ⟨(assignment (by omega) h hb.isPolytope ha).2.2 hv.le,fun he => (he hb).elim⟩
  obtain ⟨hl,hs⟩ := beyond_one hn h hc hb
  exact ⟨hl,fun _ => hs⟩

/-- Theorem 1.2(a). In dimension one the base has two vertices. -/
theorem three_plane_rigidity {K : Set (Euc 3)} (hK : IsConvexBody K)
    (P : Project 1) (hp : Function.Surjective P) (hf : (locations P K).Finite)
    (hc : (locations P K).ncard ≤ 3) : HadwigerBound K := by
  have h : FiniteProjection P K (P '' K) := ⟨hp,hK,rfl,hf⟩
  obtain ⟨x,y,hxy,hv,_⟩ := line_vertices (projection_body h).1
  have hcard : (vertSet (P '' K)).ncard = 2 := by rw [hv,Set.ncard_pair hxy]
  have ha := single_assignment h (by rw [hcard]; exact hc)
  exact (assignment le_rfl h (projected_vertices h).1 ha).2.2 hcard.le

end ParallelPlanes
