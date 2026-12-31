-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.Pack
public import ParallelPlanes.Proofs.PackTuple
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private def coord (i : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def linForm (a b : ℝ) : Plane →ₗ[ℝ] ℝ :=
  a • coord 0 + b • coord 1

private lemma linForm_apply (a b : ℝ) (v : Plane) :
    linForm a b v = a * v 0 + b * v 1 := by
  simp only [linForm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

private def mkPlane (a b : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => match i.1 with | 0 => a | _ => b)

private lemma linForm_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : linForm a b ≠ 0 := by
  intro h0
  have hw := congrArg (fun L : Plane →ₗ[ℝ] ℝ => L (mkPlane a b)) h0
  rw [linForm_apply, LinearMap.zero_apply] at hw
  change a * a + b * b = 0 at hw
  rcases h with ha | hb
  · rcases lt_or_gt_of_ne ha with h1 | h1 <;> nlinarith [sq_nonneg b]
  · rcases lt_or_gt_of_ne hb with h1 | h1 <;> nlinarith [sq_nonneg a]

private lemma exists_gt_of_mem_interior {K : Set Plane} {f : Plane →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) {p : Plane} (hp : p ∈ interior K) :
    ∃ q ∈ K, f p < f q := by
  have hv : ∃ v : Plane, 0 < f v := by
    by_contra h
    push_neg at h
    apply hf
    ext v
    have h1 : f v ≤ 0 := h v
    have h2 : f (-v) ≤ 0 := h (-v)
    rw [map_neg] at h2
    rw [LinearMap.zero_apply]
    linarith
  obtain ⟨v, hfv⟩ := hv
  have hvne : v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hfv
    exact lt_irrefl 0 hfv
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let δ : ℝ := ε / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos hε (by linarith)
  refine ⟨p + δ • v, interior_subset (hball ?_), ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
    have hmul : δ * ‖v‖ = ε / 2 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hvnorm.ne']
    linarith
  · rw [map_add, map_smul, smul_eq_mul]
    have hpos : 0 < δ * f v := mul_pos hδ hfv
    linarith

private lemma max_mem_frontier {K : Set Plane} (hK : IsConvexBody K)
    {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) {y : Plane} (hyK : y ∈ K) (hymax : IsMaxOn f K y) :
    y ∈ frontier K := by
  rw [hK.frontier_eq_sdiff]
  refine ⟨hyK, fun hyint => ?_⟩
  obtain ⟨q, hqK, hlt⟩ := exists_gt_of_mem_interior hf hyint
  have hle : f q ≤ f y := hymax hqK
  linarith

private lemma min_mem_frontier {K : Set Plane} (hK : IsConvexBody K)
    {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) {x : Plane} (hxK : x ∈ K) (hxmin : IsMinOn f K x) :
    x ∈ frontier K := by
  rw [hK.frontier_eq_sdiff]
  refine ⟨hxK, fun hxint => ?_⟩
  obtain ⟨q, hqK, hlt⟩ := exists_gt_of_mem_interior (neg_ne_zero.mpr hf) hxint
  rw [LinearMap.neg_apply, LinearMap.neg_apply] at hlt
  have hle : f x ≤ f q := hxmin hqK
  linarith

private lemma not_illuminates_of_isMaxOn {K : Set Plane}
    {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) {y u : Plane}
    (hymax : IsMaxOn f K y) (hfu : 0 ≤ f u) :
    ¬ Illuminates K u y := by
  rintro ⟨_, s, hs, hyu⟩
  obtain ⟨q, hqK, hlt⟩ := exists_gt_of_mem_interior hf hyu
  rw [map_add, map_smul, smul_eq_mul] at hlt
  have hsfu : 0 ≤ s * f u := mul_nonneg hs.le hfu
  have hle : f q ≤ f y := hymax hqK
  linarith

private lemma exists_nonneg_form_two (u₁ u₂ : Plane) :
    ∃ f : Plane →ₗ[ℝ] ℝ, f ≠ 0 ∧ 0 ≤ f u₁ ∧ 0 ≤ f u₂ := by
  by_cases h1 : u₁ 0 = 0 ∧ u₁ 1 = 0
  · let f := linForm 1 0
    have hf : f ≠ 0 := linForm_ne_zero (Or.inl one_ne_zero)
    have hf1 : f u₁ = 0 := by
      rw [linForm_apply, h1.1, h1.2]
      ring
    by_cases h2 : 0 ≤ f u₂
    · exact ⟨f, hf, by linarith, h2⟩
    · push_neg at h2
      refine ⟨-f, neg_ne_zero.mpr hf, ?_, ?_⟩
      · rw [LinearMap.neg_apply]; linarith
      · rw [LinearMap.neg_apply]; linarith
  · have hne : -(u₁ 1) ≠ 0 ∨ u₁ 0 ≠ 0 := by
      by_contra h
      push_neg at h
      exact h1 ⟨h.2, by linarith⟩
    let f := linForm (-(u₁ 1)) (u₁ 0)
    have hf : f ≠ 0 := linForm_ne_zero hne
    have hf1 : f u₁ = 0 := by
      rw [linForm_apply]
      ring
    by_cases h2 : 0 ≤ f u₂
    · exact ⟨f, hf, by linarith, h2⟩
    · push_neg at h2
      refine ⟨-f, neg_ne_zero.mpr hf, ?_, ?_⟩
      · rw [LinearMap.neg_apply]; linarith
      · rw [LinearMap.neg_apply]; linarith

private lemma exists_nonneg_form_of_card_le_two (U : Finset Plane) (hU : U.card ≤ 2) :
    ∃ f : Plane →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ u ∈ U, 0 ≤ f u := by
  have hcov : ∃ u₁ u₂ : Plane, ∀ u ∈ U, u = u₁ ∨ u = u₂ := by
    by_cases h0 : U = ∅
    · exact ⟨0, 0, by simp [h0]⟩
    · obtain ⟨u₁, hu₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hcard : (U.erase u₁).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hu₁]
        omega
      by_cases h1 : U.erase u₁ = ∅
      · refine ⟨u₁, u₁, fun u hu => Or.inl ?_⟩
        by_contra hne
        have hmem : u ∈ U.erase u₁ := Finset.mem_erase.mpr ⟨hne, hu⟩
        simp [h1] at hmem
      · have hpos : 0 < (U.erase u₁).card := (Finset.nonempty_iff_ne_empty.mpr h1).card_pos
        have hcard1 : (U.erase u₁).card = 1 := by omega
        obtain ⟨u₂, hu₂⟩ := Finset.card_eq_one.mp hcard1
        refine ⟨u₁, u₂, fun u hu => ?_⟩
        by_cases hEq : u = u₁
        · exact Or.inl hEq
        · right
          have hmem : u ∈ U.erase u₁ := Finset.mem_erase.mpr ⟨hEq, hu⟩
          rw [hu₂, Finset.mem_singleton] at hmem
          exact hmem
  obtain ⟨u₁, u₂, hcov⟩ := hcov
  obtain ⟨f, hf, hf1, hf2⟩ := exists_nonneg_form_two u₁ u₂
  refine ⟨f, hf, fun u hu => ?_⟩
  rcases hcov u hu with rfl | rfl
  · exact hf1
  · exact hf2

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

theorem lit_floor (ht : 1 ≤ t) (hc : Bodies C) :
    2 ≤ packing C ∧ 3 ≤ simultaneous C := by
  let i₀ : Fin t := ⟨0, by omega⟩
  have hK : IsConvexBody (C i₀) := hc i₀
  constructor
  · let f : Plane →ₗ[ℝ] ℝ := linForm 1 0
    have hf : f ≠ 0 := linForm_ne_zero (Or.inl one_ne_zero)
    have hcont : ContinuousOn f (C i₀) := f.continuous_of_finiteDimensional.continuousOn
    obtain ⟨p, hpK, hpmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty hcont
    obtain ⟨q, hqK, hqmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hcont
    have hpfr : p ∈ frontier (C i₀) := min_mem_frontier hK hf hpK hpmin
    have hqfr : q ∈ frontier (C i₀) := max_mem_frontier hK hf hqK hqmax
    have hlt : f p < f q := by
      obtain ⟨c, hcint⟩ := hK.interior_nonempty
      obtain ⟨r, hrK, hcr⟩ := exists_gt_of_mem_interior hf hcint
      have hpc : f p ≤ f c := hpmin (interior_subset hcint)
      have hrq : f r ≤ f q := hqmax hrK
      linarith
    have hanti : AreAntipodal (C i₀) p q :=
      ⟨hpK, hqK, f, hlt, fun r hr => ⟨hpmin hr, hqmax hr⟩⟩
    have hnc : ¬ AreCompatible (C i₀) p q :=
      not_areCompatible_of_areAntipodal hanti
    let pts : Fin 2 → Boundary C := fun j =>
      match j.1 with | 0 => ⟨(i₀, p), hpfr⟩ | _ => ⟨(i₀, q), hqfr⟩
    apply packing_tuple hc 2 pts
    intro a b hab
    rintro ⟨θ, h1, h2⟩
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    have ha' : a = 0 ∨ a = 1 := by omega
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact hab rfl
    · exact hnc ⟨unitVecDeg θ, h1, h2⟩
    · exact hnc ⟨unitVecDeg θ, h2, h1⟩
    · exact hab rfl
  · by_contra hlt
    have hle : simultaneous C ≤ 2 := by omega
    obtain ⟨U, hUcard, hUserves⟩ := simultaneous_attained hc
    have hU2 : U.card ≤ 2 := by omega
    obtain ⟨f, hf, hfU⟩ := exists_nonneg_form_of_card_le_two U hU2
    have hcont : ContinuousOn f (C i₀) := f.continuous_of_finiteDimensional.continuousOn
    obtain ⟨y, hyK, hymax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty hcont
    have hyfr : y ∈ frontier (C i₀) := max_mem_frontier hK hf hyK hymax
    obtain ⟨u, huU, hullum⟩ := hUserves i₀ y hyfr
    exact not_illuminates_of_isMaxOn hf hymax (hfU u huU) hullum

end ParallelPlanes
