-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TriBasics

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma tri_unit_ne_zero (θ : ℝ) : unitVecDeg θ ≠ 0 := by
  intro he
  have hn := unitVecDeg_norm θ
  rw [he, norm_zero] at hn
  exact zero_ne_one hn

private lemma tri_subarc {F G : Plane →ₗ[ℝ] ℝ} {b l p : ℝ}
    {K : Set Plane} {z : Plane}
    (ha : AnglePair F G b l) (hlen : p ≤ l)
    (hi : ∀ v : Plane, v ≠ 0 → 0 < F v → 0 < G v → Illuminates K v z) :
    ∃ a : ℝ, openArcDeg a p ⊆ {u : Plane | ‖u‖ = 1 ∧ Illuminates K u z} := by
  refine ⟨b, ?_⟩
  rintro u ⟨θ, ⟨hlo, hhi⟩, rfl⟩
  have hpair : 0 < F (unitVecDeg θ) ∧ 0 < G (unitVecDeg θ) := by
    refine (ha θ).mpr ⟨0, ?_, ?_⟩
    · simpa only [Int.cast_zero, zero_mul, add_zero] using hlo
    · simp only [Int.cast_zero, zero_mul, add_zero]
      linarith
  exact ⟨unitVecDeg_norm θ, hi _ (tri_unit_ne_zero θ) hpair.1 hpair.2⟩

theorem realize_forms {f g : Plane →ₗ[ℝ] ℝ} {a p : ℝ} (hp : 0 < p) (hp' : p ≤ 60)
    (h : ∀ s r : ℝ, ∃ x, f x = s ∧ g x = r)
    (hl : AnglePair (-(f+g)) g a p)
    (hr : AnglePair (-(f+g)) f (a+180-p) p)
    (ht : AnglePair f g (a+180+p) (180-2*p)) :
    Realizes (TriBody f g) a p := by
  obtain ⟨hK, hI⟩ := tri_body h
  obtain ⟨x, hfx, hgx⟩ := h 1 0
  obtain ⟨y, hfy, hgy⟩ := h 0 1
  have hx : x ∈ frontier (TriBody f g) := by
    rw [hK.frontier_eq_sdiff, hI]
    simp [TriBody, hfx, hgx]
  have hy : y ∈ frontier (TriBody f g) := by
    rw [hK.frontier_eq_sdiff, hI]
    simp [TriBody, hfy, hgy]
  have hz : (0 : Plane) ∈ frontier (TriBody f g) := by
    rw [hK.frontier_eq_sdiff, hI]
    simp [TriBody]
  refine ⟨hK, ?_, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩, ⟨0, hz, ?_⟩⟩
  · intro w hw
    have hwK := hK.frontier_subset hw
    by_cases hf : f w = 0
    · by_cases hg : g w = 0
      · refine tri_subarc ht (show p ≤ 180 - 2 * p by linarith) ?_
        intro v hv hvf hvg
        apply (tri_illuminates h hwK hv).mpr
        exact ⟨fun _ => hvf, fun _ => hvg, by simp [hf, hg]⟩
      · refine tri_subarc hr le_rfl ?_
        intro v hv hsum hvf
        apply (tri_illuminates h hwK hv).mpr
        refine ⟨fun _ => hvf, fun he => (hg he).elim, fun _ => ?_⟩
        simpa only [LinearMap.neg_apply, LinearMap.add_apply, neg_pos] using hsum
    · refine tri_subarc hl le_rfl ?_
      intro v hv hsum hvg
      apply (tri_illuminates h hwK hv).mpr
      refine ⟨fun he => (hf he).elim, fun _ => hvg, fun _ => ?_⟩
      simpa only [LinearMap.neg_apply, LinearMap.add_apply, neg_pos] using hsum
  · intro θ
    rw [tri_illuminates h (hK.frontier_subset hx) (tri_unit_ne_zero θ), ← hl θ]
    simp only [LinearMap.neg_apply, LinearMap.add_apply, neg_pos]
    simp [hfx, hgx, and_comm]
  · intro θ
    rw [tri_illuminates h (hK.frontier_subset hy) (tri_unit_ne_zero θ), ← hr θ]
    simp only [LinearMap.neg_apply, LinearMap.add_apply, neg_pos]
    simp [hfy, hgy, and_comm]
  · intro θ
    rw [tri_illuminates h (hK.frontier_subset hz) (tri_unit_ne_zero θ), ← ht θ]
    simp

end ParallelPlanes
