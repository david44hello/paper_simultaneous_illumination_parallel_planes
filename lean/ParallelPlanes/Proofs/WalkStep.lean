-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {α : Type} {A B : α → ℝ}

theorem walk_strict (w : Walk A B) (hab : ∀ x, A x ≤ B x) : StrictMono w.r := by
  apply strictMono_nat_of_lt_succ
  intro i
  linarith only [w.sep i, w.stop i, hab (w.label i)]

private lemma exists_angle_shift (a r : ℝ) :
    ∃ m : ℤ, r < a + m * 360 ∧ a + m * 360 ≤ r + 360 := by
  have h₁ := Int.floor_le ((r - a) / 360)
  have h₂ := Int.lt_floor_add_one ((r - a) / 360)
  refine ⟨⌊(r - a) / 360⌋ + 1, ?_⟩
  simp only [Int.cast_add, Int.cast_one]
  constructor <;> linarith only [h₁, h₂]

private lemma exists_walk_crossing (r : ℕ → ℝ) (i : ℕ) {a : ℝ}
    (h₀ : r i < a) (k : ℕ) (hk : a ≤ r (i+k)) :
    ∃ j < k, r (i+j) < a ∧ a ≤ r (i+j+1) := by
  induction k with
  | zero =>
    exact (not_le.mpr h₀ hk).elim
  | succ k ih =>
    by_cases h : a ≤ r (i+k)
    · obtain ⟨j, hj, hlo, hhi⟩ := ih h
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), hlo, hhi⟩
    · exact ⟨k, Nat.lt_succ_self k, lt_of_not_ge h, hk⟩

theorem walk_short (w : Walk A B) {k : ℕ} (h : ¬ Hits A B k) (i : ℕ) :
    w.r (i+k) < w.r i + 360 := by
  by_contra hle
  have hk : w.r i + 360 ≤ w.r (i+k) := le_of_not_gt hle
  apply h
  refine ⟨(Finset.range k).image (fun j => w.r (i+j+1)), ?_, ?_⟩
  · apply le_trans Finset.card_image_le
    exact (Finset.card_range k).le
  · intro x
    obtain ⟨m, hmlo, hmhi⟩ := exists_angle_shift (A x) (w.r i)
    obtain ⟨j, hj, hbefore, hstart⟩ :=
      exists_walk_crossing w.r i hmlo k (hmhi.trans hk)
    have hend := w.first (i+j) x m hbefore
    refine ⟨w.r (i+j+1), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · refine ⟨-m, ?_⟩
      rw [Int.cast_neg]
      constructor <;> linarith only [hstart, hend]

end ParallelPlanes
