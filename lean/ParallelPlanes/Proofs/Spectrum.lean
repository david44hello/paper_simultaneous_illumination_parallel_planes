-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SpectrumExamples
public import ParallelPlanes.Proofs.OrbitSpacing
public import ParallelPlanes.Proofs.OrbitSmall
public import ParallelPlanes.Proofs.LitFloor
public import ParallelPlanes.Proofs.PlanarSharp
public import ParallelPlanes.Proofs.PlanarUpper

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private theorem below_threshold {t k : ℕ} {C : Family t}
    (ht : 1 ≤ t) (hc : Bodies C) (hp : packing C ≤ k) (hi : k < simultaneous C) :
    k < threshold t := by
  by_contra! h
  have hsmall : k < t+2 := by
    by_contra! hbig
    exact hp.not_gt ((packing_criterion ht hc hbig).mp hi)
  have hcases : (5 ≤ t ∧ k = t+1) ∨ (11 ≤ t ∧ k = t) := by
    unfold threshold at h
    split_ifs at h <;> omega
  obtain ⟨D,x,z,hm,hd,ho⟩ := orbit_exists hc ht (by omega) hp hi
  let d := 2*k+1-t-4
  let c : ℕ → Fin t := fun i => (z i).val.1
  have hsum : d+t+4 = 2*k+1 := by unfold d; omega
  have hw : ColorWheel (2*k+1) d c :=
    ⟨fun i => by unfold c; rw [ho.repeatLabel],
     fun _ _ => orbit_spacing hc ho hm hd hsum,
     orbit_tight hc ho hm hd (by omega) (by omega)⟩
  exact no_color_wheel hw (by omega)

theorem spectrum_necessity {t s m : ℕ} (ht : 1 ≤ t) (h : Occurs t s m) : Spectrum t s m := by
  obtain ⟨C,hc,rfl,rfl⟩ := h
  obtain ⟨h1,h2⟩ := one_gap hc
  obtain ⟨h3,h4⟩ := lit_floor ht hc
  have h5 := planar_upper ht hc
  rcases h1.eq_or_lt with he | hl
  · exact Or.inl ⟨by omega,by omega,he.symm⟩
  exact Or.inr ⟨h3,below_threshold ht hc le_rfl hl,by omega⟩

/-- Theorem 3.1. Exact joint spectrum and the sharp packing threshold. -/
theorem spectrum {t : ℕ} (ht : 1 ≤ t) :
    (∀ C : Family t, Bodies C → packing C ≤ simultaneous C ∧ simultaneous C ≤ packing C + 1) ∧
    (∀ s m, Occurs t s m ↔ Spectrum t s m) ∧
    ∀ k : ℕ, 0 < k → ((∀ C : Family t, Bodies C → k < simultaneous C → k < packing C) ↔
      k = 1 ∨ threshold t ≤ k) := by
  have hs : ∀ s m, Occurs t s m ↔ Spectrum t s m := fun _ _ =>
    ⟨spectrum_necessity ht,spectrum_examples ht⟩
  exact ⟨fun _ => one_gap,hs,(threshold_consequences ht hs).2.2⟩

end ParallelPlanes
