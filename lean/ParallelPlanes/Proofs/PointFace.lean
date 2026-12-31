-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.FiberTiltBridge

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem point_face (hb : IsPolytope B) (hp : p ∈ B) (hn : p ∉ vertSet B) :
    ∃ F : Finset (Euc n), (F : Set (Euc n)) ⊆ vertSet B ∧
      ((∃ v w, v ≠ w ∧ F = {v, w} ∧ p ∈ openSegment ℝ v w) ∨
       (F.card = 3 ∧ (F : Set (Euc n)) ⊆ minExposedFace B p)) := by
  have hface : IsExposedFace B (minExposedFace B p) :=
    minExposedFace_isExposedFace hb hp
  have hhull : minExposedFace B p = convexHull ℝ (vertSet B ∩ minExposedFace B p) :=
    (exposedFace_isPolytope_and_verts hb hface).1
  have hp_min : p ∈ minExposedFace B p :=
    Set.mem_sInter.mpr fun _ h => h.2
  have hp_hull : p ∈ convexHull ℝ (vertSet B ∩ minExposedFace B p) := by
    rw [← hhull]
    exact hp_min
  have hV_fin : (vertSet B ∩ minExposedFace B p).Finite :=
    hb.extremePoints_finite.subset Set.inter_subset_left
  let V : Finset (Euc n) := hV_fin.toFinset
  have hV_coe : (V : Set (Euc n)) = vertSet B ∩ minExposedFace B p := hV_fin.coe_toFinset
  have hV_sub_vert : (V : Set (Euc n)) ⊆ vertSet B := by
    rw [hV_coe]
    exact Set.inter_subset_left
  have hV_sub_min : (V : Set (Euc n)) ⊆ minExposedFace B p := by
    rw [hV_coe]
    exact Set.inter_subset_right
  have hp_V : p ∈ convexHull ℝ (V : Set (Euc n)) := by
    rw [hV_coe]
    exact hp_hull
  by_cases h3 : 3 ≤ V.card
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
    have hcard_a : (V.erase a).card + 1 = V.card := Finset.card_erase_add_one ha
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp (show 0 < (V.erase a).card by omega)
    have hba : b ≠ a := (Finset.mem_erase.mp hb').1
    have hbV : b ∈ V := (Finset.mem_erase.mp hb').2
    have hcard_b : ((V.erase a).erase b).card + 1 = (V.erase a).card :=
      Finset.card_erase_add_one hb'
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((V.erase a).erase b).card by omega)
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    let F : Finset (Euc n) := {a, b, c}
    have hFV : (F : Set (Euc n)) ⊆ (V : Set (Euc n)) := by
      intro x hx
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_coe.mpr ha
      · exact Finset.mem_coe.mpr hbV
      · exact Finset.mem_coe.mpr hcV
    have haF : a ∈ F := by simp [F]
    have herase : F.erase a = {b, c} := by
      ext x
      simp only [F, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, rfl | rfl | rfl⟩
        · exact (hxa rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hba, Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl)⟩
    have hFcard : F.card = 3 := by
      have h := Finset.card_erase_add_one haF
      rw [herase, Finset.card_pair hcb.symm] at h
      omega
    exact ⟨F, hFV.trans hV_sub_vert, Or.inr ⟨hFcard, hFV.trans hV_sub_min⟩⟩
  · have h012 : V.card = 0 ∨ V.card = 1 ∨ V.card = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · have hV0 : V = ∅ := Finset.card_eq_zero.mp h0
      rw [hV0, Finset.coe_empty] at hp_V
      have hconv_empty : Convex ℝ (∅ : Set (Euc n)) := fun _ hx => hx.elim
      exact (convexHull_min (Set.Subset.refl _) hconv_empty hp_V).elim
    · obtain ⟨u, hVu⟩ := Finset.card_eq_one.mp h1
      rw [hVu, Finset.coe_singleton] at hp_V
      have hsing_conv : Convex ℝ ({u} : Set (Euc n)) := by
        rintro x hx y hy a b _ _ hab
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, ← add_smul, hab, one_smul]
      have hpu : p = u :=
        Set.mem_singleton_iff.mp (convexHull_min (Set.Subset.refl _) hsing_conv hp_V)
      have hu_vert : u ∈ vertSet B :=
        hV_sub_vert (by rw [hVu, Finset.coe_singleton]; exact Set.mem_singleton u)
      exact False.elim (hn (by rw [hpu]; exact hu_vert))
    · obtain ⟨u, w, huw, hVuw⟩ := Finset.card_eq_two.mp h2
      have hVset : (V : Set (Euc n)) = {u, w} := by
        rw [hVuw, Finset.coe_insert, Finset.coe_singleton]
      rw [hVset] at hp_V
      have hseg_conv : Convex ℝ (segment ℝ u w) := by
        rintro x ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ y ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ s t hs ht hst
        refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂,
          add_nonneg (mul_nonneg hs ha₁) (mul_nonneg ht ha₂),
          add_nonneg (mul_nonneg hs hb₁) (mul_nonneg ht hb₂), ?_, ?_⟩
        · calc s * a₁ + t * a₂ + (s * b₁ + t * b₂)
              = s * (a₁ + b₁) + t * (a₂ + b₂) := by ring
            _ = s * 1 + t * 1 := by rw [hab₁, hab₂]
            _ = 1 := by linarith
        · simp only [smul_add, smul_smul, add_smul]
          abel
      have hpair_sub : ({u, w} : Set (Euc n)) ⊆ segment ℝ u w := by
        rintro x (rfl | rfl)
        · exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp⟩
        · exact ⟨0, 1, le_rfl, zero_le_one, zero_add 1, by simp⟩
      have hp_seg : p ∈ segment ℝ u w :=
        convexHull_min hpair_sub hseg_conv hp_V
      obtain ⟨a, b, ha, hb0, hab, hp_eq⟩ := hp_seg
      have hu_vert : u ∈ vertSet B := hV_sub_vert (by rw [hVset]; exact Or.inl rfl)
      have hw_vert : w ∈ vertSet B := hV_sub_vert (by rw [hVset]; exact Or.inr rfl)
      have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 => by
        have hb1 : b = 1 := by linarith
        have hpw : p = w := by
          rw [← hp_eq, ← ha0, hb1]
          simp
        exact hn (by rw [hpw]; exact hw_vert)
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 fun hb0' => by
        have ha1 : a = 1 := by linarith
        have hpu : p = u := by
          rw [← hp_eq, ha1, ← hb0']
          simp
        exact hn (by rw [hpu]; exact hu_vert)
      exact ⟨V, hV_sub_vert, Or.inl ⟨u, w, huw, hVuw, ⟨a, b, ha_pos, hb_pos, hab, hp_eq⟩⟩⟩

end ParallelPlanes
