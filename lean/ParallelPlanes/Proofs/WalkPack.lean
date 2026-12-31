-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Greedy
public import ParallelPlanes.Proofs.WalkStep
public import ParallelPlanes.Proofs.WalkCount
public import ParallelPlanes.Proofs.WalkRepeat

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- A finite collection of intervals on the circle. If only m labels miss
a fixed pair of points, the first 2k greedy steps cannot all have distinct
labels once 2k ≥ m + 4, starting at the first marked point. A repeat then supplies a packing of size k + 1. -/
theorem walk_packing {α : Type} [Nonempty α] {A B : α → ℝ}
    (ha : (range A).Finite) (hb : (range B).Finite) (hab : ∀ x, A x ≤ B x)
    {u v : ℝ} (hf : (Missed A B u v).Finite) {k : ℕ}
    (hk : (Missed A B u v).ncard + 4 ≤ 2*k) (hh : ¬ Hits A B k) :
    ∃ S : Finset α, S.card = k+1 ∧ DisjointFamily A B S := by
  obtain ⟨w,hw⟩ := greedy_exists ha hb u
  have hm := walk_strict w hab
  have hshort := walk_short w hh
  by_cases hrep : ∃ i j, i < j ∧ j < 2*k ∧ w.label i = w.label j
  · obtain ⟨i,j,hij,hj,he⟩ := hrep
    exact walk_repeat w hab hm hshort hij hj he
  have inj : Set.InjOn w.label (↑(Finset.range (2*k)) : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hrep ⟨i,j,hij,Finset.mem_range.mp hj,he⟩).elim
    · exact hij
    · exact (hrep ⟨j,i,hij,Finset.mem_range.mp hi,he.symm⟩).elim
  have hspan : w.r (2*k) < w.r 0 + 720 := by
    rw [two_mul]
    have h0 := hshort 0
    rw [zero_add] at h0
    linarith [hshort k]
  let T := Finset.range (2*k)
  let L (q : ℝ) := T.filter fun i => Inside (A (w.label i)) (B (w.label i)) q
  have cont : T.image w.label ⊆ hf.toFinset ∪ ((L u).image w.label ∪ (L v).image w.label) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    by_cases hu : Inside (A (w.label i)) (B (w.label i)) u
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hu⟩)))
    by_cases hv : Inside (A (w.label i)) (B (w.label i)) v
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hv⟩)))
    exact Finset.mem_union_left _ (hf.mem_toFinset.mpr ⟨hu,hv⟩)
  have hcount := (Finset.card_le_card cont).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (walk_count_start w hm hspan u hw))
        (Finset.card_image_le.trans (walk_count w hm hspan v)))) _))
  rw [Finset.card_image_of_injOn inj, Finset.card_range, ← Set.ncard_coe_finset, hf.coe_toFinset] at hcount
  omega

end ParallelPlanes
