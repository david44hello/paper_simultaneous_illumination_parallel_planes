-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open scoped RealInnerProductSpace
theorem closest_face {n : ℕ} {B : Set (Euc n)} (hb : IsConvexBody B) {x : Euc n}
    (hx : x ∉ B) :
    ∃ q ∈ B, (∀ z ∈ B, dist x q ≤ dist x z) ∧ ∃ f : Euc n →ₗ[ℝ] ℝ,
      (∀ z ∈ B, f z ≤ f q) ∧ f q < f x := by
  have hcont : ContinuousOn (fun z : Euc n => dist x z) B :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨q, hqB, hqmin⟩ := hb.isCompact.exists_isMinOn hb.nonempty hcont
  have hqdist : ∀ z ∈ B, dist x q ≤ dist x z := fun z hz => hqmin hz
  let f : Euc n →ₗ[ℝ] ℝ :=
    { toFun := fun y => ⟪x - q, y⟫
      map_add' := fun _ _ => by
        rw [inner_add_right]
      map_smul' := fun _ _ => by
        rw [inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hxq : x - q ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [h] at hx
    exact hx hqB
  have hfx : f q < f x := by
    have hne : ⟪x - q, x - q⟫ ≠ 0 := inner_self_eq_zero.not.mpr hxq
    have hpos : 0 < ⟪x - q, x - q⟫ := lt_of_le_of_ne real_inner_self_nonneg hne.symm
    have hsub : ⟪x - q, x - q⟫ = f x - f q := by
      change ⟪x - q, x - q⟫ = ⟪x - q, x⟫ - ⟪x - q, q⟫
      rw [inner_sub_right]
    linarith
  have hfz : ∀ z ∈ B, f z ≤ f q := by
    intro z hz
    change ⟪x - q, z⟫ ≤ ⟪x - q, q⟫
    by_contra h
    have hlt : ⟪x - q, q⟫ < ⟪x - q, z⟫ := lt_of_not_ge h
    let a : ℝ := ⟪x - q, z - q⟫
    have ha : 0 < a := by
      change 0 < ⟪x - q, z - q⟫
      rw [inner_sub_right]
      linarith
    let b : ℝ := ‖z - q‖ ^ 2
    have hb0 : 0 ≤ b := sq_nonneg _
    let t : ℝ := min 1 (a / (b + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos ha (by linarith))
    have ht1 : t ≤ 1 := min_le_left 1 (a / (b + 1))
    have htb : t * (b + 1) ≤ a :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < b + 1)).mp (min_le_right 1 (a / (b + 1)))
    have hwB : (1 - t) • q + t • z ∈ B :=
      hb.convex hqB hz (by linarith) (by linarith) (by ring)
    have hdist : dist x q ≤ dist x ((1 - t) • q + t • z) := hqdist _ hwB
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hvec : x - ((1 - t) • q + t • z) = (x - q) - t • (z - q) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hvec] at hdist
    have hsq : ‖x - q‖ ^ 2 ≤ ‖(x - q) - t • (z - q)‖ ^ 2 := by
      nlinarith [norm_nonneg (x - q), norm_nonneg ((x - q) - t • (z - q))]
    have hexp : ‖(x - q) - t • (z - q)‖ ^ 2 =
        ‖x - q‖ ^ 2 - 2 * (t * a) + t ^ 2 * b := by
      calc ‖(x - q) - t • (z - q)‖ ^ 2
          = ‖x - q‖ ^ 2 - 2 * ⟪x - q, t • (z - q)⟫ + ‖t • (z - q)‖ ^ 2 := by
            rw [norm_sub_sq_real]
        _ = ‖x - q‖ ^ 2 - 2 * (t * ⟪x - q, z - q⟫) + (|t| * ‖z - q‖) ^ 2 := by
            rw [inner_smul_right, norm_smul, Real.norm_eq_abs]
        _ = ‖x - q‖ ^ 2 - 2 * (t * a) + t ^ 2 * b := by
            rw [mul_pow, sq_abs]
    rw [hexp] at hsq
    have htb' : t * (t * (b + 1)) ≤ t * a := mul_le_mul_of_nonneg_left htb ht0.le
    nlinarith [mul_pos ht0 ha, sq_nonneg t]
  exact ⟨q, hqB, hqdist, f, hfz, hfx⟩

end ParallelPlanes
