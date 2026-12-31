-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.DanzerGrunbaum

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {d : ℕ} {K : Set (Euc d)}

theorem enough_antipodes (hd : 1 ≤ d) (hK : IsConvexBody K)
    (X : Finset (Euc d)) (ha : antipodes K X) (hc : X.card = 2^d) : IsParallelotope K := by
  have htwo : 1 < X.card := by
    rw [hc]
    exact one_lt_pow₀ (by decide) (by omega)
  obtain ⟨a, haX, b, hbX, hab⟩ := Finset.one_lt_card.mp htwo
  have hfront : (X : Set (Euc d)) ⊆ frontier K := by
    intro x hx
    rw [hK.frontier_eq_sdiff]
    refine ⟨ha.1 hx, ?_⟩
    intro hxint
    have hother : ∃ y ∈ X, x ≠ y := by
      by_cases hxa : x = a
      · subst x
        exact ⟨b, hbX, hab⟩
      · exact ⟨a, haX, hxa⟩
    obtain ⟨y, hy, hxy⟩ := hother
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    apply ha.2 x hx y hy hxy
    refine ⟨x - y, illuminates_of_mem_interior hne hxint, hne, 1, zero_lt_one, ?_⟩
    rw [one_smul, add_comm, sub_add_cancel]
    exact hxint
  have hanti : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → AreAntipodal K x y := by
    intro x hx y hy hxy
    exact (not_areCompatible_iff_areAntipodal hK (hfront hx) (hfront hy) hxy).mp
      (ha.2 x hx y hy hxy)
  exact (danzer_grunbaum hd hK hfront hc hanti).2.1

theorem rigid_bound (hd : 1 ≤ d) (hK : IsConvexBody K) (m : ℕ) (hm : m ≤ 2^d)
    (hu : illuminationNumber K ≤ m)
    (he : illuminationNumber K = m → ∃ X, antipodes K X ∧ X.card = m) : HadwigerBound K := by
  refine ⟨hu.trans hm, ?_, ?_⟩
  · intro hI
    have hIm : illuminationNumber K = m := le_antisymm hu (hm.trans hI.ge)
    obtain ⟨X, ha, hc⟩ := he hIm
    exact enough_antipodes hd hK X ha (hc.trans (hIm.symm.trans hI))
  · intro hP
    exact IsParallelotope.illuminationNumber hd hP

end ParallelPlanes
