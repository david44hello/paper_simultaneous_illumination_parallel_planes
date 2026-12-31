-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PlanarBasic

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma planarValue_bounds {t : ℕ} (ht : 1 ≤ t) :
    3 ≤ planarValue t ∧ threshold t ≤ planarValue t := by
  unfold planarValue threshold
  split_ifs <;> omega

theorem threshold_consequences {t : ℕ} (ht : 1 ≤ t)
    (hs : ∀ s m, Occurs t s m ↔ Spectrum t s m) :
    planarNumber t = planarValue t ∧
    (∀ C : Family t, Bodies C → packing C ≤ simultaneous C ∧ simultaneous C ≤ packing C + 1) ∧
    ∀ k : ℕ, 0 < k → ((∀ C : Family t, Bodies C → k < simultaneous C → k < packing C) ↔
      k = 1 ∨ threshold t ≤ k) := by
  obtain ⟨hmin, hthreshold⟩ := planarValue_bounds ht
  have hspec : ∀ C : Family t, Bodies C → Spectrum t (packing C) (simultaneous C) := by
    intro C hC
    exact (hs _ _).mp ⟨C, hC, rfl, rfl⟩
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · unfold planarNumber
    apply Nat.sInf_le
    intro C hC
    have hp := hspec C hC
    unfold Spectrum at hp
    omega
  · have hd : Spectrum t (planarValue t) (planarValue t) :=
      Or.inl ⟨hmin, le_rfl, rfl⟩
    obtain ⟨C, hC, _, hm⟩ := (hs _ _).mpr hd
    rw [← hm]
    exact (planar_bound hC).1
  · intro C hC
    have hp := hspec C hC
    unfold Spectrum at hp
    omega
  · intro k hk
    constructor
    · intro h
      by_cases h₁ : k = 1
      · exact Or.inl h₁
      right
      by_contra hlt
      have hoff : Spectrum t k (k + 1) :=
        Or.inr ⟨by omega, by omega, rfl⟩
      obtain ⟨C, hC, hp, hm⟩ := (hs _ _).mpr hoff
      have hgt := h C hC (by omega)
      omega
    · intro h C hC hm
      have hp := hspec C hC
      unfold Spectrum at hp
      omega

end ParallelPlanes
