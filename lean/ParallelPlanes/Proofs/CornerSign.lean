-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma contact_bound {u v r b : ℝ} (hr : 0 ≤ r) (hb : b ∈ Icc (0 : ℝ) 1)
    (h₁ : u * (1 - 0) + v * (r - 1) ≤ 0)
    (h₂ : u * (b - 0) + v * (0 - 1) ≤ 0) : u ≤ v := by
  rcases le_or_gt 0 v with hv | hv
  · linarith only [h₁, mul_nonneg hv hr]
  · have hub : u * b ≤ v := by linarith only [h₂]
    have hu : u ≤ 0 := by
      by_contra! hu
      exact (not_lt_of_ge (mul_nonneg hu.le hb.1)) (hub.trans_lt hv)
    calc
      u = u * 1 := (mul_one u).symm
      _ ≤ u * b := mul_le_mul_of_nonpos_left hb.2 hu
      _ ≤ v := hub

theorem corner_sign {F : Set Z} (hs : FourSides F) (hf : F ⊆ square) (u v : ℝ) :
    (PlanarSupport F (0,1) u v → u ≤ v) ∧ (PlanarSupport F (1,0) u v → v ≤ u) := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩, ⟨b, hb⟩, ⟨t, ht⟩⟩ := hs
  constructor
  · intro h
    exact contact_bound (r := r) (b := b) (hf hr).2.1 (hf hb).1
      (h _ hr) (h _ hb)
  · intro h
    refine contact_bound (r := t) (b := l) (hf ht).1.1 (hf hl).2 ?_ ?_
    · rw [add_comm]
      exact h _ ht
    · rw [add_comm]
      exact h _ hl

end ParallelPlanes
