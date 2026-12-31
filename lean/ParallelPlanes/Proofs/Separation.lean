-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem separated {n : ℕ} {B : Set (Euc n)} {K X : Set (Space n)}
    (h : InSquare B K) (hs : X ⊆ K) (hc : IsCompact X)
    (hf : ∀ x ∈ X, freePoint (slice K x.1) x.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X,
      (x.2.1 + x.2.2 ≤ 1 → δ ≤ 1-x.2.1 ∧ δ ≤ 1-x.2.2) ∧
      (1 ≤ x.2.1 + x.2.2 → δ ≤ x.2.1 ∧ δ ≤ x.2.2) := by
  let f : Space n → ℝ := fun x =>
    min (max x.2.1 (1 - x.2.2)) (max (1 - x.2.1) x.2.2)
  have hcont : Continuous f := by
    unfold f
    fun_prop
  have hpos : ∀ x ∈ X, 0 < f x := by
    intro x hx
    have hsq : x.2 ∈ square := (h.2 (hs hx)).2
    have ha : x.2.1 ∈ Icc (0 : ℝ) 1 := hsq.1
    have hb : x.2.2 ∈ Icc (0 : ℝ) 1 := hsq.2
    unfold f
    apply lt_min
    · by_contra hn
      obtain ⟨hu, hv⟩ := max_le_iff.mp (le_of_not_gt hn)
      apply (hf x hx).1
      exact Prod.ext (le_antisymm hu ha.1)
        (le_antisymm hb.2 (sub_nonpos.mp hv))
    · by_contra hn
      obtain ⟨hu, hv⟩ := max_le_iff.mp (le_of_not_gt hn)
      apply (hf x hx).2.1
      exact Prod.ext (le_antisymm ha.2 (sub_nonpos.mp hu))
        (le_antisymm hv hb.1)
  by_cases hne : X.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
    refine ⟨f p, hpos p hp, ?_⟩
    intro x hx
    have hpx : f p ≤ f x := hmin hx
    have hA : f p ≤ max x.2.1 (1 - x.2.2) :=
      hpx.trans (min_le_left _ _)
    have hB : f p ≤ max (1 - x.2.1) x.2.2 :=
      hpx.trans (min_le_right _ _)
    constructor
    · intro hsum
      exact ⟨hB.trans (max_le le_rfl (by linarith only [hsum])),
        hA.trans (max_le (by linarith only [hsum]) le_rfl)⟩
    · intro hsum
      exact ⟨hA.trans (max_le le_rfl (by linarith only [hsum])),
        hB.trans (max_le (by linarith only [hsum]) le_rfl)⟩
  · exact ⟨1, one_pos, fun x hx => (hne ⟨x, hx⟩).elim⟩

end ParallelPlanes
