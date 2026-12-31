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

private lemma int_cases_nat (j : ℤ) :
    (∃ k : ℕ, (k : ℤ) = j) ∨ (∃ k : ℕ, (k : ℤ) = -j) := by
  cases j with
  | ofNat k => exact Or.inl ⟨k, rfl⟩
  | negSucc k => exact Or.inr ⟨k + 1, rfl⟩

private lemma exists_bracket_nat (f : ℤ → ℝ) (r : ℝ) (a : ℤ) :
    ∀ m : ℕ, f a ≤ r → r < f (a + (m : ℤ)) →
      ∃ i : ℤ, f i ≤ r ∧ r < f (i + 1) := by
  intro m
  induction m with
  | zero =>
    intro hle hlt
    simp at hlt
    linarith
  | succ m ih =>
    intro hle hlt
    by_cases h : r < f (a + (m : ℤ))
    · exact ih hle h
    · refine ⟨a + (m : ℤ), by linarith, ?_⟩
      have h1 : a + (m : ℤ) + 1 = a + ((m + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h1]
      exact hlt

theorem grid_exists (hn : 2 ≤ n) (hm : StrictMono x)
    (hs : ∀ z : ℤ, x (z+n) = x z + 360) : CyclicGrid n x := by
  have hnat : ∀ (k : ℕ) (i : ℤ), x (i + (k : ℤ) * (n : ℤ)) = x i + (k : ℝ) * 360 := by
    intro k
    induction k with
    | zero =>
      intro i
      simp
    | succ k ih =>
      intro i
      have h1 : i + ((k + 1 : ℕ) : ℤ) * (n : ℤ) = (i + (k : ℤ) * (n : ℤ)) + (n : ℤ) := by
        push_cast
        ring
      rw [h1, hs, ih]
      push_cast
      ring
  have hshift : ∀ i j : ℤ, x (i + j * n) = x i + j * 360 := by
    intro i j
    rcases int_cases_nat j with ⟨k, rfl⟩ | ⟨k, hk⟩
    · simpa using hnat k i
    · have h := hnat k (i + j * (n : ℤ))
      have h1 : i + j * (n : ℤ) + (k : ℤ) * (n : ℤ) = i := by
        rw [hk]
        ring
      have h2 : (k : ℝ) = -(j : ℝ) := by
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) hk
        simpa using hcast
      rw [h1, h2] at h
      linarith
  refine ⟨hn, hm, hshift, ?_⟩
  intro r
  let j : ℤ := ⌊(r - x 0) / 360⌋
  let a : ℤ := j * (n : ℤ)
  have ha_eq : x a = x 0 + (j : ℝ) * 360 := by
    simpa [a] using hshift 0 j
  have hj_le : (j : ℝ) ≤ (r - x 0) / 360 := Int.floor_le ((r - x 0) / 360)
  have hj_lt : (r - x 0) / 360 < (j : ℝ) + 1 := Int.lt_floor_add_one ((r - x 0) / 360)
  have ha_le : x a ≤ r := by linarith
  have hb_lt : r < x (a + (n : ℤ)) := by
    have hstep := hs a
    linarith
  exact exists_bracket_nat x r a n ha_le hb_lt

end ParallelPlanes
