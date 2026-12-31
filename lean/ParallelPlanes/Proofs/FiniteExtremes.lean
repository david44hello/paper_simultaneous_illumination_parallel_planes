-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {d : ℕ} {K : Set (Euc d)}

theorem finite_extreme_bound (hd : 1 ≤ d) (hk : IsConvexBody K) {X : Finset (Euc d)}
    (he : (X : Set (Euc d)) = K.extremePoints ℝ) :
    illuminationNumber K ≤ X.card ∧ (illuminationNumber K = X.card ↔ antipodes K X) := by
  letI : NeZero d := ⟨by omega⟩
  have hfront : (X : Set (Euc d)) ⊆ frontier K := by
    rw [he]
    exact hk.extremePoints_subset_frontier
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hk hk.frontier_subset
  have hsel : ∀ x : Euc d, ∃ u : Euc d, x ∈ X → u ∈ U ∧ Illuminates K u x := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨u, hu, hl⟩ := hU x (hfront hx)
      exact ⟨u, fun _ => ⟨hu, hl⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hsel
  have hbound (g : Euc d → Euc d) (hg : ∀ x ∈ X, Illuminates K (g x) x) :
      illuminationNumber K ≤ (X.image g).card := by
    apply illuminationNumber_le_of_illuminates_extremePoints hk
    rw [← he]
    intro x hx
    exact ⟨g x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hg x hx⟩
  have hle : illuminationNumber K ≤ X.card :=
    (hbound f (fun x hx => (hf x hx).2)).trans Finset.card_image_le
  refine ⟨hle, ?_, ?_⟩
  · intro heq
    refine ⟨fun x hx => hk.frontier_subset (hfront hx), ?_⟩
    intro x hx y hy hxy hcompat
    obtain ⟨u, hux, huy⟩ := hcompat
    let g : Euc d → Euc d := fun z => if z = x ∨ z = y then u else f z
    have hg : ∀ z ∈ X, Illuminates K (g z) z := by
      intro z hz
      by_cases h : z = x ∨ z = y
      · simp only [g, if_pos h]
        rcases h with rfl | rfl
        · exact hux
        · exact huy
      · simpa only [g, if_neg h] using (hf z hz).2
    have hgcard : (X.image g).card = X.card :=
      le_antisymm Finset.card_image_le (heq.symm.le.trans (hbound g hg))
    have hinj : Set.InjOn g (X : Set (Euc d)) :=
      Finset.card_image_iff.mp hgcard
    exact hxy (hinj hx hy (by simp [g]))
  · intro ha
    apply le_antisymm hle
    have hinj : Set.InjOn f (X : Set (Euc d)) := by
      intro x hx y hy hxy
      by_contra hne
      apply ha.2 x hx y hy hne
      refine ⟨f x, (hf x hx).2, ?_⟩
      rw [hxy]
      exact (hf y hy).2
    have himage : X.image f ⊆ U := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact (hf x hx).1
    calc
      X.card = (X.image f).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ U.card := Finset.card_le_card himage
      _ = illuminationNumber K := hcard

end ParallelPlanes
