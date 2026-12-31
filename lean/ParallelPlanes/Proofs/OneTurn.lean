-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PlanarEquality

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- The first k greedy steps already give a packing if they take less than one turn. -/
theorem walk_one_turn {α : Type} [Nonempty α] {A B : α → ℝ}
    (ha : (range A).Finite) (hb : (range B).Finite) (hab : ∀ x, A x ≤ B x)
    {k : ℕ} (hh : ¬ Hits A B k) :
    ∃ S : Finset α, S.card = k ∧ DisjointFamily A B S := by
  obtain ⟨w,_⟩ := greedy_exists ha hb 0
  have hm := walk_strict w hab
  have hend : w.r k < w.r 0 + 360 := by simpa using walk_short w hh 0
  have step {a b : ℕ} (hab : a < b) (hb : b < k) :
      w.r (b+1) ≤ w.r a + 360 :=
    (hm.monotone (show b + 1 ≤ k from hb)).trans
      (hend.le.trans (add_le_add_left (hm.monotone (Nat.zero_le a)) _))
  have eq : ∀ a ∈ Finset.range k, ∀ b ∈ Finset.range k, ∀ q,
      Inside (A (w.label a)) (B (w.label a)) q →
      Inside (A (w.label b)) (B (w.label b)) q → a = b := by
    intro a ha b hb q hq hq'
    rcases lt_trichotomy a b with h|h|h
    · exact (walk_separate_steps w hm h (step h (Finset.mem_range.mp hb)) hq hq').elim
    · exact h
    · exact (walk_separate_steps w hm h (step h (Finset.mem_range.mp ha)) hq' hq).elim
  have inj : Set.InjOn w.label (↑(Finset.range k) : Set ℕ) := by
    intro a ha b hb he
    have hq : Inside (A (w.label a)) (B (w.label a)) (A (w.label a)) :=
      ⟨0,by simp,by simpa using hab (w.label a)⟩
    exact eq a ha b hb _ hq (by rw [← he]; exact hq)
  refine ⟨(Finset.range k).image w.label,
    (Finset.card_image_of_injOn inj).trans (Finset.card_range _),?_⟩
  rintro x hx y hy hne ⟨q,hxq,hyq⟩
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact hne (congrArg w.label (eq a ha b hb q hxq hyq))

theorem one_gap {t : ℕ} {C : Family t} (hc : Bodies C) :
    packing C ≤ simultaneous C ∧ simultaneous C ≤ packing C + 1 := by
  refine ⟨(packing_bound hc).1,?_⟩
  by_contra! h
  haveI : Nonempty (Boundary C) := by
    by_contra hn
    apply h.not_ge
    apply Nat.sInf_le
    refine ⟨∅,by simp,?_⟩
    exact fun i x hx => (hn ⟨⟨(i,x),hx⟩⟩).elim
  suffices packing C + 1 ≤ packing C by omega
  apply Exists.elim (compact_pack hc (packing C+1) ?_) (packing_tuple hc _)
  intro D
  obtain ⟨A,B,hs⟩ := make_sample hc D
  obtain ⟨S,hS,hD⟩ := walk_one_turn hs.1 hs.2.1 hs.2.2.1
    (fun hh => h.not_ge (sample_hits hs hh))
  refine ⟨S,hS,?_⟩
  rintro x hx y hy hne ⟨q,hq,hxq,hyq⟩
  exact hD x hx y hy hne ⟨q,hs.2.2.2.2 x q hq hxq,hs.2.2.2.2 y q hq hyq⟩

end ParallelPlanes
