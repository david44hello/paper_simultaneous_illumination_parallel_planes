-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PlanarEquality
public import ParallelPlanes.Proofs.ProjectionBound

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

theorem sharp_group (h : FiniteProjection P K B) (G : Finset (Euc n))
    (hsub : (G : Set (Euc n)) ⊆ sites P K 2) (hne : G.Nonempty)
    (hi : ∃ u, ∀ p ∈ G, Illuminates B u p) :
    SharpCover P K G (2*G.card+2) := by
  obtain ⟨C,hc,hl,f,hf⟩ := full_group_data h G hsub hne hi
  have ht := Finset.card_pos.mpr hne
  have hu := (planar_bound hc).1.trans (planar_two_extra _ ht)
  refine ⟨?_,?_⟩
  · obtain ⟨U,hU,hcover⟩ := hl
    exact ⟨U,hU.trans hu,hcover⟩
  rcases hu.lt_or_eq with hlt|heq
  · exact .inl ⟨_,hlt,hl⟩
  right
  obtain ⟨hfin,hsum⟩ := equality_vertices ht hc heq
  have hi' := Set.finite_iUnion (fun i => (hfin i).image (f i))
  refine ⟨hi'.subset hf,(Set.ncard_le_ncard hf hi').trans ?_⟩
  exact (Set.ncard_iUnion_le_of_fintype _).trans
    ((Finset.sum_le_sum (fun i _ => Set.ncard_image_le (hfin i))).trans hsum)

theorem sharp_small (h : FiniteProjection P K B) (j : ℕ) (hj : j ≤ 1) :
    SharpCover P K (sites P K j) ((j+1)*(sites P K j).ncard) := by
  let S := sites P K j
  have hf : S.Finite := h.2.2.2.subset (fun _ ha => ha.1)
  letI : Fintype S := hf.fintype
  let T (p : S) := {x ∈ K.extremePoints ℝ | P x = p.val}
  have ht (p : S) : (T p).Finite ∧ (T p).ncard ≤ j+1 := by
    have hp : fiberDim (r := 2) P K p.val = j := p.2.2
    obtain ⟨ha,hb⟩ := degenerate_fiber P h.2.1 (hp.le.trans hj)
    exact ⟨ha,hb.trans (by omega)⟩
  have heq : atSites P K S = ⋃ p : S, T p := by
    ext x
    simp [T,atSites]
  refine ⟨small_sites h j hj,.inr ?_⟩
  change (atSites P K S).Finite ∧ (atSites P K S).ncard ≤ (j+1)*S.ncard
  rw [heq]
  refine ⟨Set.finite_iUnion (fun p => (ht p).1), (Set.ncard_iUnion_le_of_fintype T).trans ?_⟩
  exact (Finset.sum_le_sum (fun p _ => (ht p).2)).trans (by simp [Set.fintypeCard_eq_ncard,mul_comm])

theorem sharp_projection (hn : 1 ≤ n) (h : FiniteProjection P K B) :
    SharpCover P K (locations P K) (budget P K B) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hb,hs⟩ := projection_body h
  have hf : (sites P K 2).Finite := h.2.2.2.subset (fun _ ha => ha.1)
  obtain ⟨G,hG⟩ := optimal_grouping hb hf (fun _ ha => hs ha.1)
  have hsub (i : Fin (groupCount P K B)) : (G i : Set (Euc n)) ⊆ sites P K 2 := by
    rw [← hG.2.2]
    exact Set.subset_iUnion (fun j => (G j : Set (Euc n))) i
  have hg := sharp_sum (P := P) (K := K) (fun i => (G i : Set (Euc n)))
    (fun i => 2*(G i).card+2) (fun i => sharp_group h _ (hsub i) (hG.1 i).1 (hG.1 i).2)
  rw [hG.2.2,Finset.sum_add_distrib,← Finset.mul_sum,grouping_card hG,Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hg
  have hsum := sharp_union (sharp_union hg (sharp_small h 1 (by decide))) (sharp_small h 0 (by decide))
  rw [projection_sites_union h] at hsum
  convert hsum using 1
  unfold budget groupCount
  ring

end ParallelPlanes
