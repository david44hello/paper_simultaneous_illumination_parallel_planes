-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Spikes
public import ParallelPlanes.Proofs.AngleWedge

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A S : Set Plane} {x u : Plane} {a b q : ℝ}

private lemma arc_cos_add_90 (t : ℝ) :
    Real.cos (degToRad (t + 90)) = -Real.sin (degToRad t) := by
  have h : degToRad (t + 90) = degToRad t + Real.pi / 2 := by
    unfold degToRad
    ring
  rw [h, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma arc_cos_sub_270 (t : ℝ) :
    Real.cos (degToRad (t - 270)) = -Real.sin (degToRad t) := by
  have h : degToRad (t - 270) = (degToRad t - Real.pi / 2) - Real.pi := by
    unfold degToRad
    ring
  rw [h, Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_sub,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma arc_sin_pos {d : ℝ} (hd0 : 0 < d) (hd180 : d < 180) :
    0 < Real.sin (degToRad d) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold degToRad
    nlinarith [Real.pi_pos]
  · unfold degToRad
    nlinarith [Real.pi_pos]

private lemma arc_sin_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd180 : d ≤ 180) :
    0 ≤ Real.sin (degToRad d) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · unfold degToRad
    nlinarith [Real.pi_pos]
  · unfold degToRad
    nlinarith [Real.pi_pos]

private lemma arc_pos_of_sin_pos {d : ℝ} (hlo : -180 ≤ d) (hsin : 0 < Real.sin (degToRad d)) :
    0 < d := by
  by_contra h
  have hd : d ≤ 0 := not_lt.mp h
  have hnn : 0 ≤ Real.sin (degToRad (-d)) := arc_sin_nonneg (by linarith) (by linarith)
  have hneg : degToRad (-d) = -degToRad d := by
    unfold degToRad
    ring
  rw [hneg, Real.sin_neg] at hnn
  linarith

private lemma arc_lt_180_of_sin_pos {d : ℝ} (hhi : d ≤ 360) (hsin : 0 < Real.sin (degToRad d)) :
    d < 180 := by
  by_contra h
  have hd : 180 ≤ d := not_lt.mp h
  have hnn : 0 ≤ Real.sin (degToRad (d - 180)) := arc_sin_nonneg (by linarith) (by linarith)
  have hshift : degToRad d = degToRad (d - 180) + Real.pi := by
    unfold degToRad
    ring
  rw [hshift, Real.sin_add, Real.cos_pi, Real.sin_pi] at hsin
  linarith

theorem arc_dual (ha : a < b) (hb : b ≤ a+180) :
    OpenArc a b q ↔ ∀ θ ∈ Icc (b-270) (a-90),
      inner ℝ (unitVecDeg θ) (unitVecDeg q) < 0 := by
  constructor
  · rintro ⟨m, hm1, hm2⟩ θ ⟨hθ1, hθ2⟩
    rw [← angle_periodic q m, unitVecDeg_inner]
    have hdeg : degToRad (θ - (q + (m : ℝ) * 360)) =
        -degToRad ((q + (m : ℝ) * 360 - θ - 90) + 90) := by
      unfold degToRad
      ring
    rw [hdeg, Real.cos_neg, arc_cos_add_90]
    have hpos : 0 < Real.sin (degToRad (q + (m : ℝ) * 360 - θ - 90)) :=
      arc_sin_pos (by linarith) (by linarith)
    linarith
  · intro h
    let m : ℤ := -Int.floor ((q - a) / 360)
    have hfl : (Int.floor ((q - a) / 360) : ℝ) ≤ (q - a) / 360 := Int.floor_le _
    have hlt : (q - a) / 360 < (Int.floor ((q - a) / 360) : ℝ) + 1 := Int.lt_floor_add_one _
    have hm_cast : (m : ℝ) = -(Int.floor ((q - a) / 360) : ℝ) := Int.cast_neg _
    have hq1 : a ≤ q + (m : ℝ) * 360 := by linarith
    have hq2 : q + (m : ℝ) * 360 < a + 360 := by linarith
    have h1 : inner ℝ (unitVecDeg (a - 90)) (unitVecDeg q) < 0 :=
      h (a - 90) ⟨by linarith, le_rfl⟩
    have h2 : inner ℝ (unitVecDeg (b - 270)) (unitVecDeg q) < 0 :=
      h (b - 270) ⟨le_rfl, by linarith⟩
    rw [← angle_periodic q m, unitVecDeg_inner] at h1 h2
    have hdeg1 : degToRad (a - 90 - (q + (m : ℝ) * 360)) =
        -degToRad ((q + (m : ℝ) * 360 - a) + 90) := by
      unfold degToRad
      ring
    rw [hdeg1, Real.cos_neg, arc_cos_add_90] at h1
    have hsin1 : 0 < Real.sin (degToRad (q + (m : ℝ) * 360 - a)) := by linarith
    have hqa_pos : 0 < q + (m : ℝ) * 360 - a := arc_pos_of_sin_pos (by linarith) hsin1
    have hqa_lt : q + (m : ℝ) * 360 - a < 180 := arc_lt_180_of_sin_pos (by linarith) hsin1
    have hdeg2 : b - 270 - (q + (m : ℝ) * 360) = (b - (q + (m : ℝ) * 360)) - 270 := by ring
    rw [hdeg2, arc_cos_sub_270] at h2
    have hsin2 : 0 < Real.sin (degToRad (b - (q + (m : ℝ) * 360))) := by linarith
    have hbq_pos : 0 < b - (q + (m : ℝ) * 360) := arc_pos_of_sin_pos (by linarith) hsin2
    exact ⟨m, by linarith, by linarith⟩

end ParallelPlanes
