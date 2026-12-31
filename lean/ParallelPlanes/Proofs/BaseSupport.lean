-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ}

theorem split_eval (f : Dual n) (x : Space n) :
    f x = f (x.1,0) + f (0,1,0) * x.2.1 + f (0,0,1) * x.2.2 := by
  have hx : x = (x.1, (0 : Z)) + x.2.1 • ((0,1,0) : Space n) +
      x.2.2 • ((0,0,1) : Space n) := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [smul_eq_mul]
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, mul_comm]

private lemma nonpos_of_interior_max {B : Set (Euc n)} {y : Euc n}
    (g : Euc n →L[ℝ] ℝ) (hy : y ∈ interior B)
    (hm : ∀ q ∈ B, g q ≤ g y) (q : Euc n) : g q ≤ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨_, t, ht, hyt⟩ := illuminates_of_mem_interior hq hy
  have hle := hm _ (interior_subset hyt)
  rw [map_add, map_smul, smul_eq_mul] at hle
  apply le_of_not_gt
  intro hpos
  exact (not_lt_of_ge hle) (lt_add_of_pos_right _ (mul_pos ht hpos))

theorem base_negative {B : Set (Euc n)} {p h : Euc n} (f : Dual n)
    (hm : ∀ q ∈ B, f (q,0) ≤ f (p,0)) (hne : ∃ q : Euc n, f (q,0) ≠ 0)
    (hl : Illuminates B h p) : f (h,0) < 0 := by
  let g : Euc n →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inl ℝ (Euc n) Z)
  change ∀ q ∈ B, g q ≤ g p at hm
  change ∃ q : Euc n, g q ≠ 0 at hne
  change g h < 0
  apply lt_of_not_ge
  intro hn
  obtain ⟨_, s, hs, hy⟩ := hl
  have hpy : g p ≤ g (p + s • h) := by
    rw [map_add, map_smul, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg hs.le hn)
  have hmax : ∀ q ∈ B, g q ≤ g (p + s • h) :=
    fun q hq => (hm q hq).trans hpy
  obtain ⟨q, hq⟩ := hne
  have hle := nonpos_of_interior_max g hy hmax q
  have hneg := nonpos_of_interior_max g hy hmax (-q)
  rw [map_neg] at hneg
  exact hq (le_antisymm hle (neg_nonpos.mp hneg))

end ParallelPlanes
