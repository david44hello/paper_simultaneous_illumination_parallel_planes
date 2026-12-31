-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AssignmentCases

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

/-- The vertex assignment bound when each used face supplies three
vertices. The assignments need not exhaust all base vertices. -/
theorem triple_bound (hn : 1 ≤ n) (h : FiniteProjection P K B)
    (A : Euc n → Finset (Euc n))
    (ha : ∀ p ∈ locations P K \ vertSet B, (A p).card = 3 ∧
      (A p : Set (Euc n)) ⊆ vertSet B ∩ minExposedFace B p)
    (hd : (locations P K \ vertSet B).Pairwise (fun p q => Disjoint (A p) (A q))) :
    illuminationNumber K ≤ 4*(vertSet B).ncard ∧
    (illuminationNumber K = 4*(vertSet B).ncard →
      ∃ X, antipodes K X ∧ X.card = 4*(vertSet B).ncard) ∧
    ((vertSet B).ncard ≤ 2^n → HadwigerBound K) := by
  apply assignment_cases hn h A _ hd
  · rintro p v w he hh
    have hc := (ha p hh.1).1
    rw [he] at hc
    have hle := Finset.card_insert_le v {w}
    rw [Finset.card_singleton] at hle
    omega
  · intro p hp
    exact ⟨fun _ hx => ((ha p hp).2 hx).1,
      .inr ⟨(ha p hp).1,fun _ hx => ((ha p hp).2 hx).2⟩⟩

/-- For a single extra location it suffices that its smallest face
contain at least three vertices. -/
theorem one_large_face (hn : 1 ≤ n) (h : FiniteProjection P K B)
    (hv : (vertSet B).ncard ≤ 2^n) (hx : locations P K ⊆ insert p (vertSet B))
    (hc : 3 ≤ (vertSet B ∩ minExposedFace B p).ncard) : HadwigerBound K := by
  let F := vertSet B ∩ minExposedFace B p
  have hf : F.Finite := (projected_vertices h).1.extremePoints_finite.subset Set.inter_subset_left
  have ht : 3 ≤ hf.toFinset.card := by rw [← Set.ncard_coe_finset,hf.coe_toFinset]; exact hc
  obtain ⟨A,hA,hc'⟩ := Finset.exists_subset_card_eq ht
  have he (q) (hq : q ∈ locations P K \ vertSet B) : q = p :=
    (Set.mem_insert_iff.mp (hx hq.1)).resolve_right hq.2
  refine (triple_bound hn h (fun _ => A) ?_ ?_).2.2 hv
  · intro q hq
    rw [he q hq]
    exact ⟨hc',fun _ hz => hf.mem_toFinset.mp (hA hz)⟩
  · exact fun q hq r hr hne => (hne ((he q hq).trans (he r hr).symm)).elim

end ParallelPlanes
