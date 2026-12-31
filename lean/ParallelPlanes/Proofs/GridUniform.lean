-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Grid

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n t : ℕ} {x : ℤ → ℝ} {y : Fin n → ℕ}

theorem grid_uniform {s k : ℕ} (hn : 3 ≤ n) (hs : 2*s ≤ n) (hs' : n ≤ 2*s+1)
    (ht : n ≤ t+s) (hk : 1 ≤ k) (hk' : 2*k < n)
    (hx : ∀ i : ℤ, x i = (i : ℝ)*360/n) :
    ∃ c : Fin n → Fin t, ArcColors (gridStart n x) (gridStop n x k) c := by
  let c : Fin n → Fin t := fun i =>
    if h1 : i.val < s then ⟨i.val, by have := i.isLt; omega⟩
    else if h2 : i.val < 2 * s then ⟨i.val - s, by have := i.isLt; omega⟩
    else ⟨s, by have := i.isLt; omega⟩
  have hval : ∀ i : Fin n,
      (c i).val = if i.val < s then i.val else if i.val < 2 * s then i.val - s else s := by
    intro i
    by_cases h1 : i.val < s
    · simp [c, h1]
    · by_cases h2 : i.val < 2 * s
      · simp [c, h1, h2]
      · simp [c, h1, h2]
  have hdiff : ∀ i j : Fin n, i ≠ j → c i = c j →
      j.val = i.val + s ∨ i.val = j.val + s := by
    intro i j hij hcij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have heq : (c i).val = (c j).val := congrArg Fin.val hcij
    rw [hval i, hval j] at heq
    have hi := i.isLt
    have hj := j.isLt
    split_ifs at heq <;> omega
  have hstart : ∀ i : Fin n, gridStart n x i = (i.val : ℝ) * 360 / (n : ℝ) := by
    intro i
    rw [gridStart, hx]
    push_cast
    rfl
  have hstop : ∀ i : Fin n, gridStop n x k i = ((i.val : ℝ) + (k : ℝ)) * 360 / (n : ℝ) := by
    intro i
    rw [gridStop, hx]
    push_cast
    rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ i j : Fin n, j.val = i.val + s → ∀ m : ℤ,
      gridStart n x i ≤ gridStop n x k j + (m : ℝ) * 360 - 180 ∨
      gridStart n x j + (m : ℝ) * 360 ≤ gridStop n x k i - 180 := by
    intro i j hji m
    simp only [hstart, hstop]
    have hj_eq : (j.val : ℝ) = (i.val : ℝ) + (s : ℝ) := by exact_mod_cast hji
    have hs_le : 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs
    have hn_le : (n : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast hs'
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    by_cases hm : (0 : ℤ) ≤ m
    · left
      have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmn : (0 : ℝ) ≤ (m : ℝ) * 360 * (n : ℝ) :=
        mul_nonneg (by linarith) hn_pos.le
      have h1 : (i.val : ℝ) * 360 ≤
          ((j.val : ℝ) + (k : ℝ)) * 360 + (m : ℝ) * 360 * (n : ℝ) - 180 * (n : ℝ) := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
      rwa [sub_div, add_div, mul_div_cancel_right₀ _ hn_pos.ne',
        mul_div_cancel_right₀ _ hn_pos.ne'] at h2
    · right
      have hm1 : (m : ℝ) ≤ -1 := by
        have : m ≤ -1 := by omega
        exact_mod_cast this
      have hmn : (m : ℝ) * 360 * (n : ℝ) ≤ -360 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      have h1 : (j.val : ℝ) * 360 + (m : ℝ) * 360 * (n : ℝ) ≤
          ((i.val : ℝ) + (k : ℝ)) * 360 - 180 * (n : ℝ) := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hn_pos.le
      rwa [add_div, sub_div, mul_div_cancel_right₀ _ hn_pos.ne',
        mul_div_cancel_right₀ _ hn_pos.ne'] at h2
  refine ⟨c, ?_⟩
  constructor
  · intro i
    simp only [hstart, hstop]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkn : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hk'
    constructor
    · exact div_lt_div_of_pos_right (by linarith) hn_pos
    · have h1 : ((i.val : ℝ) + (k : ℝ)) * 360 < (i.val : ℝ) * 360 + 180 * (n : ℝ) := by
        linarith
      have h2 := div_lt_div_of_pos_right h1 hn_pos
      rwa [add_div, mul_div_cancel_right₀ _ hn_pos.ne'] at h2
  · intro i j hij hcij m
    rcases hdiff i j hij hcij with hji | hij'
    · exact hstep i j hji m
    · rcases hstep j i hij' (-m) with h1 | h2
      · right
        rw [Int.cast_neg] at h1
        linarith
      · left
        rw [Int.cast_neg] at h2
        linarith

end ParallelPlanes
