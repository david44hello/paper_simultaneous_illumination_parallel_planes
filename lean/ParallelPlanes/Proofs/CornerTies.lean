-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ}

theorem corner_ties {B : Set (Euc n)} {K : Set (Space n)}
    (h : InSquare B K) (hs : ∀ p ∈ B, FourSides (slice K p))
    (hc : Crosses K (fun z => z.1 + z.2 - 1))
    {x : Space n} {f : Dual n} (hu : UnitSupport K x f)
    (hz : x.2.1 + x.2.2 = 1) (a : ℝ) (he : ∀ y : Space n, f y = f (y.1,0) + a * y.2.1 + a * y.2.2) :
    (∀ q ∈ B, f (q,0) ≤ f (x.1,0)) ∧ ∃ q : Euc n, f (q,0) ≠ 0 := by
  have hx : f x = f (x.1,0) + a := by
    rw [he x, add_assoc, ← mul_add, hz, mul_one]
  have hbound (y : Space n) (hy : y ∈ K) :
      f (y.1,0) + a * (y.2.1 + y.2.2 - 1) ≤ f (x.1,0) := by
    have hm := hu.2.2 y hy
    rw [he y, add_assoc, ← mul_add, hx] at hm
    rw [mul_sub, mul_one, ← add_sub_assoc, sub_le_iff_le_add]
    exact hm
  constructor
  · intro q hq
    obtain ⟨z, hzk, haz⟩ :
        ∃ z ∈ slice K q, 0 ≤ a * (z.1 + z.2 - 1) := by
      rcases le_or_gt 0 a with ha | ha
      · obtain ⟨t, ht⟩ := (hs q hq).2.1
        have ht0 : 0 ≤ t :=
          (h.2 (show (q,(1,t)) ∈ K from ht)).2.2.1
        refine ⟨(1,t), ht, mul_nonneg ha ?_⟩
        change 0 ≤ 1 + t - 1
        linarith only [ht0]
      · obtain ⟨t, ht⟩ := (hs q hq).1
        have ht1 : t ≤ 1 :=
          (h.2 (show (q,(0,t)) ∈ K from ht)).2.2.2
        refine ⟨(0,t), ht, mul_nonneg_of_nonpos_of_nonpos ha.le ?_⟩
        change 0 + t - 1 ≤ 0
        linarith only [ht1]
    exact (le_add_of_nonneg_right haz).trans (hbound (q,z) hzk)
  · by_contra hnone
    have hzero (q : Euc n) : f (q,0) = 0 := by
      by_contra hq
      exact hnone ⟨q, hq⟩
    have ha : a ≠ 0 := by
      intro ha0
      have hf : f = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        change f y = 0
        rw [he y, hzero y.1, ha0]
        simp
      have hn := hu.2.1
      rw [hf, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨y, hy, hpos⟩ :
        ∃ y ∈ K, 0 < a * (y.2.1 + y.2.2 - 1) := by
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · obtain ⟨y, hy, hlt⟩ := hc.1
        exact ⟨y, hy, mul_pos_of_neg_of_neg hneg hlt⟩
      · obtain ⟨y, hy, hgt⟩ := hc.2
        exact ⟨y, hy, mul_pos hpos hgt⟩
    have hm := hbound y hy
    rw [hzero y.1, hzero x.1, zero_add] at hm
    exact (not_lt_of_ge hm) hpos

end ParallelPlanes
