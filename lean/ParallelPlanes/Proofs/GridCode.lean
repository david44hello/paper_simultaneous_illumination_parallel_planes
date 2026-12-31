-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.GridAttain
public import ParallelPlanes.Proofs.GridExist
public import ParallelPlanes.Proofs.GridReduce
public import ParallelPlanes.Proofs.GridUniform

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n t : ℕ} {x : ℤ → ℝ} {y : Fin n → ℕ}

def GridCode (n k u : ℕ) (y color : Fin n → ℕ) :=
  (∀ i, color i < u ∧ y i < afterStep n y i 1 ∧
    y i < afterStep n y i k ∧ afterStep n y i k < y i + 180) ∧
  ∀ i j, i < j → color i = color j →
    y i + 180 ≤ afterStep n y j k ∧ y j ≤ afterStep n y i k + 180

instance {n k u : ℕ} {y color : Fin n → ℕ} : Decidable (GridCode n k u y color) := by
  unfold GridCode
  infer_instance

theorem color_bound {p q r s : ℝ} (h₁ : p+180 ≤ s) (h₂ : r ≤ q+180) (m : ℤ) :
    p ≤ s + m*360 - 180 ∨ r + m*360 ≤ q - 180 := by
  rcases le_or_gt 0 m with h|h
  · have hh : 0 ≤ (m : ℝ) := by exact_mod_cast h
    exact .inl (by linarith)
  · have hh : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact .inr (by linarith)

theorem grid_code {k u : ℕ} {color : Fin n → ℕ} (hn : 2 ≤ n) (ht : u ≤ t)
    (h : GridCode n k u y color) : CyclicGrid n (gridLift n y) ∧
      ∃ c : Fin n → Fin t, ArcColors (gridStart n (gridLift n y)) (gridStop n (gridLift n y) k) c := by
  obtain ⟨hm,hs,hafter,hzero⟩ := grid_reduce hn (fun i => (h.1 i).2.1)
  let c : Fin n → Fin t := fun i => ⟨color i,lt_of_lt_of_le (h.1 i).1 ht⟩
  refine ⟨grid_exists hn hm hs,c,?_,?_⟩
  · intro i
    rw [gridStart,gridStop,hzero,hafter]
    exact_mod_cast (h.1 i).2.2
  intro i j hne he m
  have he' : color i = color j := congrArg Fin.val he
  simp only [gridStart,gridStop,hzero,hafter]
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · obtain ⟨hl,hr⟩ := h.2 i j hlt he'
    exact color_bound (by exact_mod_cast hl) (by exact_mod_cast hr) m
  · obtain ⟨hl,hr⟩ := h.2 j i hlt he'.symm
    have hl' : (y j : ℝ)+180 ≤ afterStep n y i k := by exact_mod_cast hl
    have hr' : (y i : ℝ) ≤ (afterStep n y j k : ℝ)+180 := by exact_mod_cast hr
    have hh := color_bound hl' hr' (-m)
    rw [Int.cast_neg] at hh
    rcases hh with h1|h1
    · exact .inr (by linarith)
    · exact .inl (by linarith)

theorem code_gap {s u : ℕ} (y color : Fin n → ℕ) (hn : 2 ≤ n) (he : n = 2*s+1)
    (ht : u ≤ t) (h : GridCode n 2 u y color) : Occurs t s (s+1) := by
  obtain ⟨hx,c,hc⟩ := grid_code hn ht h
  exact grid_gap hx he hc

theorem code_equal {u : ℕ} (y color : Fin n → ℕ) (hn : 2 ≤ n)
    (ht : u ≤ t) (h : GridCode n 1 u y color) : Occurs t n n := by
  obtain ⟨hx,c,hc⟩ := grid_code hn ht h
  exact grid_equal hx hc

theorem regular_grid {k : ℕ} (hn : 3 ≤ n) (ht : n ≤ t+n/2)
    (hk : 1 ≤ k) (hk' : 2*k < n) : ∃ x, CyclicGrid n x ∧
      ∃ c : Fin n → Fin t, ArcColors (gridStart n x) (gridStop n x k) c := by
  let x (i : ℤ) := (i : ℝ) * 360/n
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨x,grid_exists (by omega) ?_ ?_,grid_uniform hn (by omega) (by omega) ht hk hk' (fun _ => rfl)⟩
  · intro i j hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by norm_num)) hpos
  · intro z
    simp only [x,Int.cast_add,Int.cast_natCast]
    field_simp

end ParallelPlanes
