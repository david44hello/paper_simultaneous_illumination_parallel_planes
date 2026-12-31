-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))}

theorem group_union {ι : Type} [Fintype ι] (h : IsConvexBody K)
    (G : ι → Set (Euc n)) (m : ι → ℕ) (hc : ∀ p ∈ locations P K, ∃ i, p ∈ G i)
    (hl : ∀ i, ∃ U : Finset (Euc (n+2)), U.card ≤ m i ∧
      ∀ x ∈ K.extremePoints ℝ, P x ∈ G i → ∃ u ∈ U, Illuminates K u x) :
    illuminationNumber K ≤ ∑ i, m i := by
  choose U hcard hlight using hl
  have hU : IlluminatesSet K (Finset.univ.biUnion U) (K.extremePoints ℝ) := by
    intro x hx
    obtain ⟨i, hi⟩ := hc (P x) ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hlu⟩ := hlight i x hx hi
    exact ⟨u, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩, hlu⟩
  calc
    illuminationNumber K ≤ (Finset.univ.biUnion U).card :=
      illuminationNumber_le_of_illuminates_extremePoints h hU
    _ ≤ ∑ i, (U i).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => hcard i

theorem kernel_plane (h : Function.Surjective P) :
    Nonempty (Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker P) := by
  have hr := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h] at hr
  have hk : Module.finrank ℝ (LinearMap.ker P) = 2 := by
    have hr' : n + Module.finrank ℝ (LinearMap.ker P) = n + 2 := by
      simpa [Euc] using hr
    exact Nat.add_left_cancel hr'
  have e := (stdOrthonormalBasis ℝ (LinearMap.ker P)).repr
  rw [hk] at e
  exact ⟨e.symm⟩

end ParallelPlanes
