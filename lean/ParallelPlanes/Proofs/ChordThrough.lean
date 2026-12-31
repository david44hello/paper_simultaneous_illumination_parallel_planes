-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Seven
public import ParallelPlanes.Proofs.CapThrough

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

theorem chord_through (ha : IsConvexBody A) {z : Z} (hz : z ∈ A) {T c : ℝ}
    (hl : (0,T) ∈ A) (hr : (1,T) ∈ A) (ht : z.2 ≠ T)
    (hc : 0 < c) (hc' : c < 1) : Illuminates A (c-z.1,T-z.2) z := by
  have hv : ((c - z.1, T - z.2) : Z) ≠ 0 := by
    intro h
    have h2 : T - z.2 = 0 := by simpa using congrArg Prod.snd h
    exact ht (sub_eq_zero.mp h2).symm
  by_cases hzi : z ∈ interior A
  · exact illuminates_of_mem_interior hv hzi
  · have hzf : z ∈ frontier A := by
      rw [ha.frontier_eq_sdiff]
      exact ⟨hz, hzi⟩
    rw [illuminates_iff_forall_outwardNormal_neg ha hzf hv]
    intro N hN
    have hN_pair : ∀ x y : ℝ, N (x, y) = x * N (1, 0) + y * N (0, 1) := by
      intro x y
      have hxy : ((x, y) : Z) = x • ((1, 0) : Z) + y • ((0, 1) : Z) := by
        apply Prod.ext <;> simp
      calc
        N (x, y) = N (x • ((1, 0) : Z) + y • ((0, 1) : Z)) := congrArg N hxy
        _ = x * N (1, 0) + y * N (0, 1) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hNz : N z = z.1 * N (1, 0) + z.2 * N (0, 1) := hN_pair z.1 z.2
    have h0T : N (0, T) = 0 * N (1, 0) + T * N (0, 1) := hN_pair 0 T
    have h1T : N (1, T) = 1 * N (1, 0) + T * N (0, 1) := hN_pair 1 T
    have hlin : N (c - z.1, T - z.2) =
        (1 - c) * (N (0, T) - N z) + c * (N (1, T) - N z) := by
      rw [hN_pair (c - z.1) (T - z.2), h0T, h1T, hNz]
      ring
    have hNl : N (0, T) ≤ N z := hN.2.2 (0, T) hl
    have hNr : N (1, T) ≤ N z := hN.2.2 (1, T) hr
    by_cases h1 : N (0, T) < N z
    · have hterm1 : (1 - c) * (N (0, T) - N z) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hterm2 : c * (N (1, T) - N z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    · by_cases h2 : N (1, T) < N z
      · have hterm1 : (1 - c) * (N (0, T) - N z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have hterm2 : c * (N (1, T) - N z) < 0 :=
          mul_neg_of_pos_of_neg hc (by linarith)
        linarith
      · have heq1 : N (0, T) = N z := le_antisymm hNl (not_lt.mp h1)
        have heq2 : N (1, T) = N z := le_antisymm hNr (not_lt.mp h2)
        have h10 : N (1, 0) = 0 := by
          have h : N (1, T) - N (0, T) = N (1, 0) := by rw [h1T, h0T]; ring
          linarith
        have hmul : (z.2 - T) * N (0, 1) = 0 := by
          rw [h10, mul_zero, zero_add] at hNz h0T
          rw [sub_mul, sub_eq_zero]
          exact hNz.symm.trans (heq1.symm.trans h0T)
        have h01 : N (0, 1) = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht)
        exfalso
        apply hN.2.1
        apply LinearMap.ext
        intro w
        have hw : N w = w.1 * N (1, 0) + w.2 * N (0, 1) := hN_pair w.1 w.2
        simp [hw, h10, h01]

end ParallelPlanes
