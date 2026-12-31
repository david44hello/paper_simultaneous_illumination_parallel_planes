-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Triangles
public import ParallelPlanes.Proofs.Between

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma wedge_leftForm (a θ : ℝ) :
    leftForm a (unitVecDeg θ) = Real.sin (degToRad (θ - a)) := by
  change Real.cos (degToRad a) * Real.sin (degToRad θ) -
    Real.sin (degToRad a) * Real.cos (degToRad θ) = _
  rw [degToRad_sub, Real.sin_sub]
  ring

private lemma wedge_sin_pos {d : ℝ} (hd : 0 < d) (hd' : d < 180) :
    0 < Real.sin (degToRad d) := by
  have hp : 0 < Real.pi / 180 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos hd hp
  · rw [← degToRad_180]
    exact mul_lt_mul_of_pos_right hd' hp

private lemma wedge_sin_nonneg {d : ℝ} (hd : 0 ≤ d) (hd' : d < 180) :
    0 ≤ Real.sin (degToRad d) := by
  rcases eq_or_lt_of_le hd with he | hp
  · rw [← he]
    simp [degToRad]
  · exact (wedge_sin_pos hp hd').le

private lemma wedge_sin_pos_iff {d : ℝ} (hd : -180 < d) (hd' : d < 360) :
    0 < Real.sin (degToRad d) ↔ 0 < d ∧ d < 180 := by
  constructor
  · intro hs
    constructor
    · by_contra! h
      have hn := wedge_sin_nonneg (d := -d) (by linarith) (by linarith)
      have he : degToRad (-d) = -degToRad d := by
        simp [degToRad]
      rw [he, Real.sin_neg] at hn
      linarith
    · by_contra! h
      have hn := wedge_sin_nonneg (d := d - 180) (by linarith) (by linarith)
      rw [degToRad_sub, degToRad_180, Real.sin_sub, Real.cos_pi, Real.sin_pi] at hn
      linarith
  · rintro ⟨h₀, h₁⟩
    exact wedge_sin_pos h₀ h₁

private lemma wedge_wrap (a θ : ℝ) :
    ∃ m : ℤ, a ≤ θ + m * 360 ∧ θ + m * 360 < a + 360 := by
  refine ⟨-⌊(θ - a) / 360⌋, ?_⟩
  rw [Int.cast_neg]
  constructor
  · linarith [Int.floor_le ((θ - a) / 360)]
  · linarith [Int.lt_floor_add_one ((θ - a) / 360)]

theorem angle_wedge (a l : ℝ) (hl : 0 < l) (hb : l < 180) :
    AnglePair (leftForm a) (leftForm (a+180-l)) (a+180-l) l := by
  intro θ
  constructor
  · rintro ⟨hf, hg⟩
    obtain ⟨m, hm, hm'⟩ := wedge_wrap a θ
    rw [← angle_periodic θ m, wedge_leftForm] at hf hg
    obtain ⟨hf₀, hf₁⟩ :=
      (wedge_sin_pos_iff (d := θ + m * 360 - a)
        (by linarith) (by linarith)).mp hf
    obtain ⟨hg₀, hg₁⟩ :=
      (wedge_sin_pos_iff (d := θ + m * 360 - (a + 180 - l))
        (by linarith) (by linarith)).mp hg
    refine ⟨m, ?_, ?_⟩ <;> linarith
  · rintro ⟨m, hm, hm'⟩
    rw [← angle_periodic θ m, wedge_leftForm, wedge_leftForm]
    constructor <;> apply wedge_sin_pos <;> linarith

end ParallelPlanes
