-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.ExtremeProduct

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane}

private lemma not_extremePoints_subset_pair (hM : IsConvexBody M) (a b : Plane) :
    ¬ M.extremePoints ℝ ⊆ {a, b} := by
  intro hsub
  let v : Plane := b - a
  let L : Set Plane := {x | ∃ t : ℝ, x = a + t • v}
  have hconvL : Convex ℝ L := by
    rintro x ⟨t₁, rfl⟩ y ⟨t₂, rfl⟩ c d _ _ hcd
    refine ⟨c * t₁ + d * t₂, ?_⟩
    have h1 : c • (a + t₁ • v) + d • (a + t₂ • v) = (c + d) • a + (c * t₁ + d * t₂) • v := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]
      abel
    rw [h1, hcd, one_smul]
  have hpairL : ({a, b} : Set Plane) ⊆ L := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · exact ⟨0, by simp [hx]⟩
    · refine ⟨1, ?_⟩
      rw [hx, one_smul]
      dsimp only [v]
      abel
  have hML : M ⊆ L := by
    rw [← convexHull_extremePoints_eq hM.isCompact hM.convex]
    exact convexHull_min (hsub.trans hpairL) hconvL
  obtain ⟨x₀, hx₀⟩ := hM.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hballL : Metric.ball x₀ r ⊆ L := hball.trans (interior_subset.trans hML)
  let e₀ : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
  let e₁ : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)
  let D : ℝ := 2 * (‖e₀‖ + ‖e₁‖ + 1)
  have hD : 0 < D := by
    dsimp [D]
    linarith [norm_nonneg e₀, norm_nonneg e₁]
  let δ : ℝ := r / D
  have hδ : 0 < δ := div_pos hr hD
  have hδD : δ * D = r := by
    dsimp [δ]
    have hD0 : D ≠ 0 := hD.ne'
    field_simp
  have hmem₀ : x₀ + δ • e₀ ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
    have hlt : ‖e₀‖ < D := by
      dsimp [D]
      linarith [norm_nonneg e₀, norm_nonneg e₁]
    calc δ * ‖e₀‖ < δ * D := mul_lt_mul_of_pos_left hlt hδ
      _ = r := hδD
  have hmem₁ : x₀ + δ • e₁ ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
    have hlt : ‖e₁‖ < D := by
      dsimp [D]
      linarith [norm_nonneg e₀, norm_nonneg e₁]
    calc δ * ‖e₁‖ < δ * D := mul_lt_mul_of_pos_left hlt hδ
      _ = r := hδD
  obtain ⟨t₀, ht₀⟩ := hballL (Metric.mem_ball_self hr)
  obtain ⟨t₁, ht₁⟩ := hballL hmem₀
  obtain ⟨t₂, ht₂⟩ := hballL hmem₁
  have h_e₀ : δ • e₀ = (t₁ - t₀) • v := by
    rw [sub_smul]
    calc δ • e₀ = (x₀ + δ • e₀) - x₀ := by abel
      _ = (a + t₁ • v) - (a + t₀ • v) := by rw [ht₁, ht₀]
      _ = t₁ • v - t₀ • v := by abel
  have h_e₁ : δ • e₁ = (t₂ - t₀) • v := by
    rw [sub_smul]
    calc δ • e₁ = (x₀ + δ • e₁) - x₀ := by abel
      _ = (a + t₂ • v) - (a + t₀ • v) := by rw [ht₂, ht₀]
      _ = t₂ • v - t₀ • v := by abel
  have h00 : δ = (t₁ - t₀) * v 0 := by
    have h := congrArg (fun z : Plane => z 0) h_e₀
    simpa [e₀] using h
  have h01 : (t₁ - t₀) * v 1 = 0 := by
    have h := congrArg (fun z : Plane => z 1) h_e₀
    simpa [e₀] using h.symm
  have h11 : δ = (t₂ - t₀) * v 1 := by
    have h := congrArg (fun z : Plane => z 1) h_e₁
    simpa [e₁] using h
  rcases mul_eq_zero.mp h01 with ht1 | hv1
  · rw [ht1, zero_mul] at h00
    linarith
  · rw [hv1, mul_zero] at h11
    linarith

theorem plane_vertices (hM : IsConvexBody M) (hf : (M.extremePoints ℝ).Finite) :
    3 ≤ (M.extremePoints ℝ).ncard := by
  let S : Finset Plane := hf.toFinset
  have hS : (S : Set Plane) = M.extremePoints ℝ := hf.coe_toFinset
  have hcard : (M.extremePoints ℝ).ncard = S.card := by
    rw [← hS]
    simp
  have hnot : ∀ a b : Plane, ¬ (S : Set Plane) ⊆ {a, b} := by
    intro a b hsub
    rw [hS] at hsub
    exact not_extremePoints_subset_pair hM a b hsub
  obtain ⟨x₁, hx₁, -⟩ := Set.not_subset.mp (hnot 0 0)
  obtain ⟨x₂, hx₂, hx₂_not⟩ := Set.not_subset.mp (hnot x₁ x₁)
  obtain ⟨x₃, hx₃, hx₃_not⟩ := Set.not_subset.mp (hnot x₁ x₂)
  have h12 : x₁ ≠ x₂ := fun h => hx₂_not (by simp [h])
  have h13 : x₁ ≠ x₃ := fun h => hx₃_not (by simp [h])
  have h23 : x₂ ≠ x₃ := fun h => hx₃_not (by simp [h])
  let f : Fin 3 → Plane := fun i =>
    if i.val = 0 then x₁ else if i.val = 1 then x₂ else x₃
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, h12, h13, h23, h12.symm, h13.symm, h23.symm] at hij ⊢
  have hsub : Finset.univ.image f ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
    fin_cases i
    · simpa [f] using Finset.mem_coe.mp hx₁
    · simpa [f] using Finset.mem_coe.mp hx₂
    · simpa [f] using Finset.mem_coe.mp hx₃
  calc 3 = (Finset.univ : Finset (Fin 3)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ S.card := Finset.card_le_card hsub
    _ = (M.extremePoints ℝ).ncard := hcard.symm

end ParallelPlanes
