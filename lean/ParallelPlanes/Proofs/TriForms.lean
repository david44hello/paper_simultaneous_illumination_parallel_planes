-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Triangles

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma leftForm_eval (a : ℝ) (x : Plane) :
    leftForm a x =
      Real.cos (degToRad a) * x 1 - Real.sin (degToRad a) * x 0 := by
  rfl

private lemma leftForm_unit_eval (b t : ℝ) :
    leftForm b (unitVecDeg t) = Real.sin (degToRad t - degToRad b) := by
  change Real.cos (degToRad b) * Real.sin (degToRad t) -
    Real.sin (degToRad b) * Real.cos (degToRad t) =
      Real.sin (degToRad t - degToRad b)
  rw [Real.sin_sub]
  ring

private lemma leftForm_pair_onto (b d : ℝ)
    (h : 0 < Real.sin (degToRad d - degToRad b)) :
    ∀ s r : ℝ, ∃ x : Plane, leftForm b x = s ∧ leftForm d x = r := by
  intro s r
  let D := Real.sin (degToRad d - degToRad b)
  have hD : D ≠ 0 := ne_of_gt h
  have hbd : leftForm b (unitVecDeg d) = D := leftForm_unit_eval b d
  have hdb : leftForm d (unitVecDeg b) = -D := by
    rw [leftForm_unit_eval, ← neg_sub, Real.sin_neg]
  have hself (t : ℝ) : leftForm t (unitVecDeg t) = 0 := by
    rw [leftForm_unit_eval, sub_self, Real.sin_zero]
  refine ⟨(s / D) • unitVecDeg d - (r / D) • unitVecDeg b, ?_, ?_⟩
  · simp only [map_sub, map_smul, smul_eq_mul, hbd, hself, mul_zero,
      sub_zero, div_mul_cancel₀ s hD]
  · simp only [map_sub, map_smul, smul_eq_mul, hdb, hself, mul_zero,
      zero_sub, mul_neg, neg_neg, div_mul_cancel₀ r hD]

private lemma leftForm_sum_identity (a p : ℝ) :
    -(leftForm (a+180-p) + leftForm (a+180+p)) =
      (2 * Real.cos (degToRad p)) • leftForm a := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, leftForm_eval, degToRad_sub, degToRad_add, degToRad_180,
    Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add,
    Real.cos_pi, Real.sin_pi]
  ring

theorem tri_forms (a p : ℝ) (hp : 0 < p) (hp' : p ≤ 60) :
    (∀ s r : ℝ, ∃ x : Plane, leftForm (a+180-p) x = s ∧ leftForm (a+180+p) x = r) ∧
    ∃ c : ℝ, 0 < c ∧ -(leftForm (a+180-p) + leftForm (a+180+p)) = c • leftForm a := by
  have hscale : 0 < Real.pi / 180 := div_pos Real.pi_pos (by norm_num)
  have hp0 : 0 < degToRad p := mul_pos hp hscale
  have hp90 : degToRad p < Real.pi / 2 := by
    rw [← degToRad_90]
    exact mul_lt_mul_of_pos_right (by linarith : p < 90) hscale
  constructor
  · apply leftForm_pair_onto
    rw [← degToRad_sub,
      show a + 180 + p - (a + 180 - p) = p + p by ring, degToRad_add]
    exact Real.sin_pos_of_pos_of_lt_pi (add_pos hp0 hp0) (by linarith)
  · have hcos : 0 < Real.cos (degToRad p) := by
      have hs : 0 < Real.sin (Real.pi / 2 - degToRad p) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      simpa only [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two,
        one_mul, zero_mul, sub_zero] using hs
    exact ⟨2 * Real.cos (degToRad p), mul_pos (by norm_num) hcos,
      leftForm_sum_identity a p⟩

end ParallelPlanes
