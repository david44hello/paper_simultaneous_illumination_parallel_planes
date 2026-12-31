-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Seven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

theorem cap_through (ha : Cap A X h l r) {z : Z} (hz : z ∈ A) (hb : z.2 = -h)
    {c : ℝ} (hc : 0 < c) (hc' : c < X) : Illuminates A (c-z.1,h) z := by
  have hv : ((c - z.1, h) : Z) ≠ 0 := by
    intro h0
    have h2 : h = 0 := by simpa using congrArg Prod.snd h0
    linarith [ha.height]
  by_cases hzi : z ∈ interior A
  · exact illuminates_of_mem_interior hv hzi
  have hzf : z ∈ frontier A := by
    rw [ha.body.frontier_eq_sdiff]
    exact ⟨hz, hzi⟩
  rw [illuminates_iff_forall_outwardNormal_neg ha.body hzf hv]
  intro N hN
  rcases hN with ⟨_, hNne, hNmax⟩
  have hlin : ∀ p : Z, N p = p.1 * N (1, 0) + p.2 * N (0, 1) := by
    intro p
    have hp : p = p.1 • ((1, 0) : Z) + p.2 • ((0, 1) : Z) := by
      apply Prod.ext <;> simp [smul_eq_mul]
    calc N p = N (p.1 • ((1, 0) : Z) + p.2 • ((0, 1) : Z)) := congrArg N hp
      _ = p.1 * N (1, 0) + p.2 * N (0, 1) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hNz : N z = z.1 * N (1, 0) - h * N (0, 1) := by
    rw [hlin z, hb]
    ring
  have hN0 : N (0, 0) = 0 := by
    rw [hlin (0, 0)]
    simp
  have hNX : N (X, 0) = X * N (1, 0) := by
    rw [hlin (X, 0)]
    simp
  have hNv : N (c - z.1, h) = c * N (1, 0) - N z := by
    rw [hlin (c - z.1, h), hNz]
    dsimp only
    ring
  have h0le : 0 ≤ N z := by
    have h1 := hNmax (0, 0) ha.origin
    linarith [hN0]
  have hXle : X * N (1, 0) ≤ N z := by
    have h1 := hNmax (X, 0) ha.endPt
    linarith [hNX]
  by_contra hnot
  have hcle : N z ≤ c * N (1, 0) := by
    linarith [hNv]
  have h1 : 0 ≤ (X - c) * N z := mul_nonneg (by linarith) h0le
  have h2 : 0 ≤ c * (N z - X * N (1, 0)) := mul_nonneg (by linarith) (by linarith)
  have h3 : X * (N z - c * N (1, 0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hid : (X - c) * N z + c * (N z - X * N (1, 0)) = X * (N z - c * N (1, 0)) := by ring
  have h1eq : (X - c) * N z = 0 := by linarith
  have h2eq : c * (N z - X * N (1, 0)) = 0 := by linarith
  have hNzeq : N z = 0 := (mul_eq_zero.mp h1eq).resolve_left (ne_of_gt (by linarith))
  have hXaeq : X * N (1, 0) = 0 := by
    have hsub : N z - X * N (1, 0) = 0 :=
      (mul_eq_zero.mp h2eq).resolve_left (ne_of_gt hc)
    linarith
  have ha0 : N (1, 0) = 0 := (mul_eq_zero.mp hXaeq).resolve_left (ne_of_gt (by linarith))
  have hhb0 : h * N (0, 1) = 0 := by
    rw [hNzeq, ha0, mul_zero, zero_sub] at hNz
    linarith
  have hb0 : N (0, 1) = 0 := (mul_eq_zero.mp hhb0).resolve_left (ne_of_gt ha.height)
  apply hNne
  apply LinearMap.ext
  intro p
  rw [hlin p, ha0, hb0]
  simp

end ParallelPlanes
