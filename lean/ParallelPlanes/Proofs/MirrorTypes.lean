-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Mirrors

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma one_sub_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 := by
  rcases mem_Icc.mp hx with ⟨h0, h1⟩
  exact mem_Icc.mpr ⟨by linarith, by linarith⟩

private lemma one_sub_mem_zero_one {a : ℝ} (ha : a ∈ ({0, 1} : Set ℝ)) :
    1 - a ∈ ({0, 1} : Set ℝ) := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha ⊢
  rcases ha with rfl | rfl
  · right; ring
  · left; ring

theorem mirror_v : Mirror verM revV := by
  refine
    { inv := by
        intro z
        apply Prod.ext <;> dsimp only [verM] <;> ring
      linv := by
        intro d
        apply Prod.ext <;> dsimp only [revV] <;> ring
      add := by
        intro x y
        apply Prod.ext <;> simp [revV] <;> ring
      smul := by
        intro r x
        apply Prod.ext <;> simp [revV, smul_eq_mul] <;> ring
      trans := by
        intro x y
        apply Prod.ext <;> simp [verM, revV] <;> ring
      sq := by
        intro z hz
        rw [square, mem_prod] at hz ⊢
        dsimp only [verM]
        exact ⟨hz.1, one_sub_mem_Icc hz.2⟩
      grid := by
        rintro F _ ⟨a, ha01, ha⟩ ⟨b, hb01, hb⟩
        refine ⟨⟨1 - a, one_sub_mem_Icc ha01, fun x hx => ?_⟩,
          ⟨b, hb01, fun y hy => ?_⟩⟩
        · change (x, 1 - (1 - a)) ∈ F
          have h : 1 - (1 - a) = a := by ring
          rw [h]
          exact ha x hx
        · change (b, 1 - y) ∈ F
          exact hb (1 - y) (one_sub_mem_Icc hy)
      side := by
        rintro F ⟨a, ha, h | h⟩
        · refine ⟨1 - a, one_sub_mem_zero_one ha, Or.inl fun x hx => ?_⟩
          change (x, 1 - (1 - a)) ∈ F
          have h1 : 1 - (1 - a) = a := by ring
          rw [h1]
          exact h x hx
        · refine ⟨a, ha, Or.inr fun y hy => ?_⟩
          change (a, 1 - y) ∈ F
          exact h (1 - y) (one_sub_mem_Icc hy) }

theorem mirror_h : Mirror horM revH := by
  refine
    { inv := by
        intro z
        apply Prod.ext <;> dsimp only [horM] <;> ring
      linv := by
        intro d
        apply Prod.ext <;> dsimp only [revH] <;> ring
      add := by
        intro x y
        apply Prod.ext <;> simp [revH] <;> ring
      smul := by
        intro r x
        apply Prod.ext <;> simp [revH, smul_eq_mul] <;> ring
      trans := by
        intro x y
        apply Prod.ext <;> simp [horM, revH] <;> ring
      sq := by
        intro z hz
        rw [square, mem_prod] at hz ⊢
        dsimp only [horM]
        exact ⟨one_sub_mem_Icc hz.1, hz.2⟩
      grid := by
        rintro F _ ⟨a, ha01, ha⟩ ⟨b, hb01, hb⟩
        refine ⟨⟨a, ha01, fun x hx => ?_⟩,
          ⟨1 - b, one_sub_mem_Icc hb01, fun y hy => ?_⟩⟩
        · change (1 - x, a) ∈ F
          exact ha (1 - x) (one_sub_mem_Icc hx)
        · change (1 - (1 - b), y) ∈ F
          have h : 1 - (1 - b) = b := by ring
          rw [h]
          exact hb y hy
      side := by
        rintro F ⟨a, ha, h | h⟩
        · refine ⟨a, ha, Or.inl fun x hx => ?_⟩
          change (1 - x, a) ∈ F
          exact h (1 - x) (one_sub_mem_Icc hx)
        · refine ⟨1 - a, one_sub_mem_zero_one ha, Or.inr fun y hy => ?_⟩
          change (1 - (1 - a), y) ∈ F
          have h1 : 1 - (1 - a) = a := by ring
          rw [h1]
          exact h y hy }

theorem mirror_swap : Mirror swapD swapD := by
  refine
    { inv := fun z => Prod.ext rfl rfl
      linv := fun d => Prod.ext rfl rfl
      add := by
        intro x y
        apply Prod.ext <;> simp [swapD]
      smul := by
        intro r x
        apply Prod.ext <;> simp [swapD]
      trans := by
        intro x y
        apply Prod.ext <;> simp [swapD]
      sq := by
        intro z hz
        rw [square, mem_prod] at hz ⊢
        dsimp only [swapD]
        exact ⟨hz.2, hz.1⟩
      grid := by
        rintro F _ ⟨a, ha01, ha⟩ ⟨b, hb01, hb⟩
        exact ⟨⟨b, hb01, fun x hx => hb x hx⟩, ⟨a, ha01, fun y hy => ha y hy⟩⟩
      side := by
        rintro F ⟨a, ha, h | h⟩
        · exact ⟨a, ha, Or.inr fun y hy => h y hy⟩
        · exact ⟨a, ha, Or.inl fun x hx => h x hx⟩ }

end ParallelPlanes
