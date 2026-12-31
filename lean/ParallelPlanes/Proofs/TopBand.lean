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

theorem top_band (ha : IsConvexBody A) (ht : ∀ z ∈ A, z.2 ≤ 0)
    (ho : (0,0) ∈ A) (he : (X,0) ∈ A) {c : ℝ} (hc : 0 < c) (hc' : c < X) :
    ∃ q : ℝ, q < 0 ∧ ∀ t ∈ Ioo q 0, (c,t) ∈ interior A := by
  have hX : 0 < X := lt_trans hc hc'
  -- Any strict convex combination of a point in `A` and an interior point of `A` lies in `interior A`.
  have convex_comb_mem_interior :
      ∀ {y w : Z}, y ∈ A → w ∈ interior A → ∀ {lam : ℝ}, 0 < lam → lam < 1 →
        (1 - lam) • y + lam • w ∈ interior A := by
    intro y w hy hw lam h0 h1
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw ⊢
    obtain ⟨ε, hε, hball⟩ := hw
    refine ⟨lam * ε, mul_pos h0 hε, fun z hz => ?_⟩
    set p : Z := (1 - lam) • y + lam • w
    rw [Metric.mem_ball, dist_eq_norm] at hz
    set w' : Z := w + lam⁻¹ • (z - p)
    have hw' : w' ∈ A := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w' - w = lam⁻¹ • (z - p) := by
        dsimp only [w']
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)]
      have hlt : lam⁻¹ * ‖z - p‖ < lam⁻¹ * (lam * ε) :=
        mul_lt_mul_of_pos_left hz (inv_pos.mpr h0)
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h0), one_mul] at hlt
      exact hlt
    have hcomb : (1 - lam) • y + lam • w' = z := by
      dsimp only [w']
      rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt h0), one_smul]
      dsimp only [p]
      abel
    rw [← hcomb]
    exact ha.convex hy hw' (by linarith : (0 : ℝ) ≤ 1 - lam) (le_of_lt h0) (by ring)
  -- The top chord `[(0, 0), (X, 0)]` lies in `A`.
  have top_segment_mem : ∀ {x : ℝ}, 0 ≤ x → x ≤ X → (x, (0 : ℝ)) ∈ A := by
    intro x hx0 hxX
    have h1 : 0 ≤ 1 - x / X := by
      have hle : x / X ≤ 1 := (div_le_iff₀ hX).mpr (by linarith)
      linarith
    have h2 : 0 ≤ x / X := div_nonneg hx0 (le_of_lt hX)
    have hcomb : (1 - x / X) • ((0 : ℝ), (0 : ℝ)) + (x / X) • (X, (0 : ℝ)) = (x, (0 : ℝ)) := by
      apply Prod.ext
      · change (1 - x / X) * 0 + (x / X) * X = x
        rw [mul_zero, zero_add, div_mul_cancel₀ x (ne_of_gt hX)]
      · change (1 - x / X) * 0 + (x / X) * 0 = 0
        ring
    rw [← hcomb]
    exact ha.convex ho he h1 h2 (by ring)
  -- Pick an interior point `w` of `A`; its second coordinate must be strictly negative.
  obtain ⟨w, hw⟩ := ha.interior_nonempty
  have hv : w.2 < 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
    have hw' : (w.1, w.2 + ε / 2) ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only
      rw [dist_self, Real.dist_eq]
      have hsub : w.2 + ε / 2 - w.2 = ε / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hε)]
      exact max_lt hε (by linarith)
    have hle : w.2 + ε / 2 ≤ 0 := ht _ (hball hw')
    linarith
  -- Choose `lam ∈ (0, 1)` small enough that `s = (c - lam * w.1) / (1 - lam)` lies in `[0, X]`.
  let M : ℝ := max |w.1| |X - w.1| + 1
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ max |w.1| |X - w.1| := le_trans (abs_nonneg w.1) (le_max_left _ _)
    dsimp only [M]
    linarith
  have hM1 : w.1 ≤ M := by
    have h1 : w.1 ≤ |w.1| := le_abs_self w.1
    have h2 : |w.1| ≤ max |w.1| |X - w.1| := le_max_left _ _
    dsimp only [M]
    linarith
  have hM2 : X - w.1 ≤ M := by
    have h1 : X - w.1 ≤ |X - w.1| := le_abs_self (X - w.1)
    have h2 : |X - w.1| ≤ max |w.1| |X - w.1| := le_max_right _ _
    dsimp only [M]
    linarith
  let δ : ℝ := min c (X - c)
  have hδ_pos : 0 < δ := lt_min hc (by linarith)
  let lam : ℝ := min (1 / 2) (δ / (2 * M))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
  have hlam_lt : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_le : lam ≤ δ / (2 * M) := min_le_right _ _
  have hlam_M : lam * M ≤ δ / 2 := by
    have hmul : lam * (2 * M) ≤ (δ / (2 * M)) * (2 * M) :=
      mul_le_mul_of_nonneg_right hlam_le (by linarith)
    rw [div_mul_cancel₀ δ (by linarith : (2 : ℝ) * M ≠ 0)] at hmul
    have h2 : lam * (2 * M) = 2 * (lam * M) := by ring
    linarith
  have hw1 : lam * w.1 ≤ c := by
    have h1 : lam * w.1 ≤ lam * M := mul_le_mul_of_nonneg_left hM1 (le_of_lt hlam_pos)
    have h2 : δ ≤ c := min_le_left _ _
    linarith
  have hw2 : lam * (X - w.1) ≤ X - c := by
    have h1 : lam * (X - w.1) ≤ lam * M := mul_le_mul_of_nonneg_left hM2 (le_of_lt hlam_pos)
    have h2 : δ ≤ X - c := min_le_right _ _
    linarith
  let s : ℝ := (c - lam * w.1) / (1 - lam)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hsX : s ≤ X := by
    refine (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - lam)).mpr ?_
    have he1 : lam * (X - w.1) = lam * X - lam * w.1 := by ring
    have he2 : X * (1 - lam) = X - lam * X := by ring
    linarith
  have hy : (s, (0 : ℝ)) ∈ A := top_segment_mem hs0 hsX
  have hs_mul : (1 - lam) * s = c - lam * w.1 := by
    rw [mul_comm]
    exact div_mul_cancel₀ (c - lam * w.1) (by linarith : (1 : ℝ) - lam ≠ 0)
  let q : ℝ := lam * w.2
  have hp_eq : (1 - lam) • (s, (0 : ℝ)) + lam • w = (c, q) := by
    apply Prod.ext
    · change (1 - lam) * s + lam * w.1 = c
      linarith
    · change (1 - lam) * 0 + lam * w.2 = q
      dsimp only [q]
      ring
  have hp : (c, q) ∈ interior A := by
    rw [← hp_eq]
    exact convex_comb_mem_interior hy hw hlam_pos hlam_lt
  have hq : q < 0 := mul_neg_of_pos_of_neg hlam_pos hv
  -- Every point `(c, t)` with `q < t < 0` lies on the open segment from `(c, 0) ∈ A` to `(c, q) ∈ interior A`.
  refine ⟨q, hq, fun t ht_mem => ?_⟩
  have hc_mem : (c, (0 : ℝ)) ∈ A := top_segment_mem (le_of_lt hc) (le_of_lt hc')
  let μ : ℝ := t / q
  have hμ0 : 0 < μ := div_pos_of_neg_of_neg ht_mem.2 hq
  have hμ1 : μ < 1 := lt_of_not_ge fun h => by
    have hmul : μ * q ≤ 1 * q := mul_le_mul_of_nonpos_right h (le_of_lt hq)
    have hcancel : μ * q = t := div_mul_cancel₀ t (ne_of_lt hq)
    linarith [ht_mem.1]
  have ht_eq : (1 - μ) • (c, (0 : ℝ)) + μ • (c, q) = (c, t) := by
    apply Prod.ext
    · change (1 - μ) * c + μ * c = c
      ring
    · change (1 - μ) * 0 + μ * q = t
      have hcancel : μ * q = t := div_mul_cancel₀ t (ne_of_lt hq)
      linarith
  rw [← ht_eq]
  exact convex_comb_mem_interior hc_mem hp hμ0 hμ1

end ParallelPlanes
