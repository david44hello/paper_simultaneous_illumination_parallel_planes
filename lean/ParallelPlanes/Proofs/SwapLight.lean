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

theorem swap_light {z : Z} :
    Illuminates (Prod.swap '' A) (Prod.swap d) (Prod.swap z) ↔ Illuminates A d z := by
  have hmem : ∀ x : Z, Prod.swap x ∈ interior (Prod.swap '' A) ↔ x ∈ interior A := by
    intro x
    constructor
    · intro hx
      have hsub : Prod.swap ⁻¹' interior (Prod.swap '' A) ⊆ A := by
        rintro y hy
        have hy' : Prod.swap y ∈ interior (Prod.swap '' A) := hy
        rcases interior_subset hy' with ⟨w, hwA, hwy⟩
        have hwy' : w = y := by
          rcases w with ⟨w₁, w₂⟩
          rcases y with ⟨y₁, y₂⟩
          rw [Prod.ext_iff] at hwy ⊢
          exact ⟨hwy.2, hwy.1⟩
        exact hwy' ▸ hwA
      exact interior_maximal hsub
        (continuous_swap.isOpen_preimage (interior (Prod.swap '' A)) isOpen_interior) hx
    · intro hx
      have hsub : Prod.swap ⁻¹' interior A ⊆ Prod.swap '' A := by
        rintro y hy
        have hy' : Prod.swap y ∈ interior A := hy
        exact ⟨Prod.swap y, interior_subset hy', by rcases y with ⟨y₁, y₂⟩; rfl⟩
      exact interior_maximal hsub
        (continuous_swap.isOpen_preimage (interior A) isOpen_interior)
        (by rcases x with ⟨x₁, x₂⟩; exact hx)
  have h0 : Prod.swap d ≠ (0 : Z) ↔ d ≠ (0 : Z) := by
    rcases d with ⟨d₁, d₂⟩
    refine not_congr ?_
    rw [Prod.ext_iff, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hlin : ∀ s : ℝ, Prod.swap z + s • Prod.swap d = Prod.swap (z + s • d) := fun _ => rfl
  unfold Illuminates
  exact and_congr h0 (exists_congr fun s => and_congr_right fun _ => by
    rw [hlin s]
    exact hmem (z + s • d))

end ParallelPlanes
