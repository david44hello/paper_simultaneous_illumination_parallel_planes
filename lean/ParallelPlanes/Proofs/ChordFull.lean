-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.AlignChart

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem chord_full {A : Set Plane} {x y : Plane} (ha : AreAntipodal A x y)
    (e : Plane ≃ᵃ[ℝ] Z) (hb : ∀ z ∈ e '' A, 0 ≤ z.1 ∧ z.1 ≤ 1)
    {T : ℝ} (hl : (0,T) ∈ e '' A) (hr : (1,T) ∈ e '' A)
    (hv : (e y).2 = (e x).2) (hp : (e x).1 < (e y).1) :
    (e x).1 = 0 ∧ (e y).1 = 1 := by
  rcases ha with ⟨hx, hy, f, hfxy, hf⟩
  rcases hl with ⟨p, hpA, hep⟩
  rcases hr with ⟨q, hqA, heq⟩
  have hbx : 0 ≤ (e x).1 ∧ (e x).1 ≤ 1 := hb (e x) ⟨x, hx, rfl⟩
  have hby : 0 ≤ (e y).1 ∧ (e y).1 ≤ 1 := hb (e y) ⟨y, hy, rfl⟩
  let d : ℝ := (e y).1 - (e x).1
  have hd0 : 0 < d := sub_pos.mpr hp
  have h1 : e.linear (y - x) = (d, 0) := by
    rw [chart_diff]
    exact Prod.ext (by simp [d]) (by simp [hv])
  have h2 : e.linear (q - p) = (1, 0) := by
    rw [chart_diff, heq, hep]
    exact Prod.ext (by simp) (by simp)
  have h3 : e.linear (d • (q - p)) = (d, 0) := by
    rw [map_smul, h2]
    exact Prod.ext (by simp) (by simp)
  have hvec : y - x = d • (q - p) := e.linear.injective (h1.trans h3.symm)
  have hfeq : f y - f x = d * (f q - f p) := by
    have h := congrArg f hvec
    rw [map_sub, map_smul, map_sub, smul_eq_mul] at h
    exact h
  have hfp : f x ≤ f p := (hf p hpA).1
  have hfq : f q ≤ f y := (hf q hqA).2
  have hmul : f y - f x ≤ d * (f y - f x) := by
    rw [hfeq]
    exact mul_le_mul_of_nonneg_left (by linarith) hd0.le
  have hd1 : 1 ≤ d := by nlinarith
  have hd1' : 1 ≤ (e y).1 - (e x).1 := hd1
  exact ⟨by linarith [hbx.1, hby.2, hd1'], by linarith [hbx.1, hby.2, hd1']⟩

end ParallelPlanes
