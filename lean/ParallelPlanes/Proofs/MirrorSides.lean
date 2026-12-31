-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.GridSides

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z}
theorem only_ver :
    (OnlyS (flipV F) ↔ OnlyN F) ∧ (OnlyN (flipV F) ↔ OnlyS F) ∧
    (OnlyW (flipV F) ↔ OnlyW F) ∧ (OnlyE (flipV F) ↔ OnlyE F) := by
  have hmem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases mem_Icc.mp hx with ⟨h0, h1⟩
    exact mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hS : South (flipV F) ↔ North F := by
    constructor <;> intro h x hx <;> simpa [flipV] using h x hx
  have hN : North (flipV F) ↔ South F := by
    constructor <;> intro h x hx <;> simpa [flipV] using h x hx
  have hW : West (flipV F) ↔ West F := by
    constructor
    · intro h y hy
      have h1 : (0, 1 - (1 - y)) ∈ F := h (1 - y) (hmem hy)
      have h2 : 1 - (1 - y) = y := by ring
      rwa [h2] at h1
    · intro h y hy
      exact h (1 - y) (hmem hy)
  have hE : East (flipV F) ↔ East F := by
    constructor
    · intro h y hy
      have h1 : (1, 1 - (1 - y)) ∈ F := h (1 - y) (hmem hy)
      have h2 : 1 - (1 - y) = y := by ring
      rwa [h2] at h1
    · intro h y hy
      exact h (1 - y) (hmem hy)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [OnlyS, OnlyN, OnlyW, OnlyE, hS, hN, hW, hE] <;>
    tauto

theorem only_hor :
    (OnlyS (flipH F) ↔ OnlyS F) ∧ (OnlyN (flipH F) ↔ OnlyN F) ∧
    (OnlyW (flipH F) ↔ OnlyE F) ∧ (OnlyE (flipH F) ↔ OnlyW F) := by
  have hmem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases mem_Icc.mp hx with ⟨h0, h1⟩
    exact mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hS : South (flipH F) ↔ South F := by
    constructor
    · intro h x hx
      have h1 : (1 - (1 - x), 0) ∈ F := h (1 - x) (hmem hx)
      have h2 : 1 - (1 - x) = x := by ring
      rwa [h2] at h1
    · intro h x hx
      exact h (1 - x) (hmem hx)
  have hN : North (flipH F) ↔ North F := by
    constructor
    · intro h x hx
      have h1 : (1 - (1 - x), 1) ∈ F := h (1 - x) (hmem hx)
      have h2 : 1 - (1 - x) = x := by ring
      rwa [h2] at h1
    · intro h x hx
      exact h (1 - x) (hmem hx)
  have hW : West (flipH F) ↔ East F := by
    constructor <;> intro h y hy <;> simpa [flipH] using h y hy
  have hE : East (flipH F) ↔ West F := by
    constructor <;> intro h y hy <;> simpa [flipH] using h y hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [OnlyS, OnlyN, OnlyW, OnlyE, hS, hN, hW, hE] <;>
    tauto

theorem only_swap :
    (OnlyS (swapF F) ↔ OnlyW F) ∧ (OnlyN (swapF F) ↔ OnlyE F) ∧
    (OnlyW (swapF F) ↔ OnlyS F) ∧ (OnlyE (swapF F) ↔ OnlyN F) := by
  have hS : South (swapF F) ↔ West F := by
    constructor <;> intro h x hx <;> simpa [swapF] using h x hx
  have hN : North (swapF F) ↔ East F := by
    constructor <;> intro h x hx <;> simpa [swapF] using h x hx
  have hW : West (swapF F) ↔ South F := by
    constructor <;> intro h y hy <;> simpa [swapF] using h y hy
  have hE : East (swapF F) ↔ North F := by
    constructor <;> intro h y hy <;> simpa [swapF] using h y hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [OnlyS, OnlyN, OnlyW, OnlyE, hS, hN, hW, hE] <;>
    tauto

theorem adjacent_types (h : GridFiber F) (hn : ¬OnlyN F) (he : ¬OnlyE F) :
    South F ∨ West F ∨ North F ∧ East F := by
  by_cases hS : South F
  · exact Or.inl hS
  · by_cases hW : West F
    · exact Or.inr (Or.inl hW)
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · by_contra hN
        rcases grid_sides h with h1 | h1 | h1 | h1
        · exact hS h1
        · exact hN h1
        · exact hW h1
        · exact he ⟨h1, hW, hS, hN⟩
      · by_contra hE
        rcases grid_sides h with h1 | h1 | h1 | h1
        · exact hS h1
        · exact hn ⟨h1, hS, hW, hE⟩
        · exact hW h1
        · exact hE h1

end ParallelPlanes
