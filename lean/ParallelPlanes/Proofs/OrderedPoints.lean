-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w q : Euc n}
theorem ordered_points {X : Set (Euc n)} (h : X.Finite) (hc : X.ncard = 4)
    (hs : X ⊆ segment ℝ v w) (hv : v ∈ X) (hw : w ∈ X) (hne : v ≠ w) :
    ∃ p q, X = {p,q,v,w} ∧ p ≠ q ∧ p ∈ openSegment ℝ v w ∧ q ∈ openSegment ℝ v w ∧
      p ∈ openSegment ℝ v q ∧ q ∈ openSegment ℝ p w := by
  have hvw : ({v, w} : Set (Euc n)) ⊆ X := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hw
  have hvw_card : ({v, w} : Set (Euc n)).ncard = 2 :=
    Set.ncard_eq_two.mpr ⟨v, w, hne, rfl⟩
  have hdiff_add := Set.ncard_sdiff_add_ncard_of_subset hvw h
  have hdiff_card : (X \ {v, w}).ncard = 2 := by omega
  obtain ⟨a, b, hab, hdiff_eq⟩ := Set.ncard_eq_two.mp hdiff_card
  have ha_diff : a ∈ X \ {v, w} := by rw [hdiff_eq]; simp
  have hb_diff : b ∈ X \ {v, w} := by rw [hdiff_eq]; simp
  have hmem_open : ∀ x ∈ X \ {v, w}, x ∈ openSegment ℝ v w := by
    intro x hx
    have hxv : x ≠ v := fun h1 => hx.2 (by simp [h1])
    have hxw : x ≠ w := fun h1 => hx.2 (by simp [h1])
    rcases hs hx.1 with ⟨α, β, hα, hβ, hsum, hcomb⟩
    refine ⟨α, β, ?_, ?_, hsum, hcomb⟩
    · refine lt_of_le_of_ne hα (fun h0 => ?_)
      have hβ1 : β = 1 := by linarith
      rw [← h0, hβ1] at hcomb
      simp only [zero_smul, one_smul, zero_add] at hcomb
      exact hxw hcomb.symm
    · refine lt_of_le_of_ne hβ (fun h0 => ?_)
      have hα1 : α = 1 := by linarith
      rw [← h0, hα1] at hcomb
      simp only [zero_smul, one_smul, add_zero] at hcomb
      exact hxv hcomb.symm
  have ha_open : a ∈ openSegment ℝ v w := hmem_open a ha_diff
  have hb_open : b ∈ openSegment ℝ v w := hmem_open b hb_diff
  have hX_ab : X = {a, b, v, w} := by
    ext x
    by_cases hxv : x = v
    · subst hxv; simp [hv]
    · by_cases hxw : x = w
      · subst hxw; simp [hw]
      · have h1 : x ∈ X ↔ x ∈ X \ {v, w} := by simp [hxv, hxw]
        rw [h1, hdiff_eq]
        simp [hxv, hxw]
  have horder : ∀ {x y : Euc n} {s₁ t₁ s₂ t₂ : ℝ},
      0 < s₁ → 0 < t₁ → s₁ + t₁ = 1 → s₁ • v + t₁ • w = x →
      0 < s₂ → 0 < t₂ → s₂ + t₂ = 1 → s₂ • v + t₂ • w = y →
      t₁ < t₂ → x ∈ openSegment ℝ v y ∧ y ∈ openSegment ℝ x w := by
    intro x y s₁ t₁ s₂ t₂ hs₁ ht₁ hsum₁ hx hs₂ ht₂ hsum₂ hy ht
    have ht₂_ne : t₂ ≠ 0 := ne_of_gt ht₂
    have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁
    constructor
    · refine ⟨(t₂ - t₁) / t₂, t₁ / t₂, div_pos (sub_pos.mpr ht) ht₂, div_pos ht₁ ht₂, ?_, ?_⟩
      · rw [← add_div, sub_add_cancel, div_self ht₂_ne]
      · have hs₁_eq : s₁ = 1 - t₁ := by linarith
        have hs₂_eq : s₂ = 1 - t₂ := by linarith
        have hcv : (t₂ - t₁) / t₂ + t₁ / t₂ * s₂ = s₁ := by
          apply mul_right_cancel₀ ht₂_ne
          have h1 : ((t₂ - t₁) / t₂ + t₁ / t₂ * s₂) * t₂ = (t₂ - t₁) + t₁ * s₂ := by
            rw [add_mul, div_mul_cancel₀ _ ht₂_ne, mul_right_comm, div_mul_cancel₀ _ ht₂_ne]
          rw [h1, hs₁_eq, hs₂_eq]
          ring
        have hcw : t₁ / t₂ * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_ne
        rw [← hy, ← hx, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hcv, hcw]
    · refine ⟨s₂ / s₁, (s₁ - s₂) / s₁, div_pos hs₂ hs₁, div_pos (by linarith) hs₁, ?_, ?_⟩
      · rw [← add_div, show s₂ + (s₁ - s₂) = s₁ by ring, div_self hs₁_ne]
      · have ht₁_eq : t₁ = 1 - s₁ := by linarith
        have ht₂_eq : t₂ = 1 - s₂ := by linarith
        have hdv : s₂ / s₁ * s₁ = s₂ := div_mul_cancel₀ s₂ hs₁_ne
        have hdw : s₂ / s₁ * t₁ + (s₁ - s₂) / s₁ = t₂ := by
          apply mul_right_cancel₀ hs₁_ne
          have h1 : (s₂ / s₁ * t₁ + (s₁ - s₂) / s₁) * s₁ = s₂ * t₁ + (s₁ - s₂) := by
            rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hs₁_ne, div_mul_cancel₀ _ hs₁_ne]
          rw [h1, ht₁_eq, ht₂_eq]
          ring
        rw [← hx, ← hy, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, hdv, hdw]
  obtain ⟨s₁, t₁, hs₁, ht₁, hsum₁, ha_comb⟩ := hmem_open a ha_diff
  obtain ⟨s₂, t₂, hs₂, ht₂, hsum₂, hb_comb⟩ := hmem_open b hb_diff
  have ht_ne : t₁ ≠ t₂ := by
    intro hteq
    have hseq : s₁ = s₂ := by linarith
    exact hab (by rw [← ha_comb, ← hb_comb, hseq, hteq])
  rcases lt_or_gt_of_ne ht_ne with ht | ht
  · obtain ⟨h1, h2⟩ := horder hs₁ ht₁ hsum₁ ha_comb hs₂ ht₂ hsum₂ hb_comb ht
    exact ⟨a, b, hX_ab, hab, ha_open, hb_open, h1, h2⟩
  · obtain ⟨h1, h2⟩ := horder hs₂ ht₂ hsum₂ hb_comb hs₁ ht₁ hsum₁ ha_comb ht
    have hX_ba : X = {b, a, v, w} := by
      ext x
      rw [hX_ab]
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    exact ⟨b, a, hX_ba, hab.symm, hb_open, ha_open, h1, h2⟩

end ParallelPlanes
