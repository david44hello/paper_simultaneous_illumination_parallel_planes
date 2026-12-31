-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Polygon

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical BigOperators

namespace ParallelPlanes

theorem four_depth {v : Fin 4 → Plane} (_hv : Function.Injective v) :
    ∃ p : Plane, ∀ i : Fin 4, p ∈ convexHull ℝ (v '' {j | j ≠ i}) := by
  have hd : ¬ AffineIndependent ℝ v := by
    intro h
    have := h.card_le_finrank_succ
    have hh := Submodule.finrank_le (vectorSpan ℝ (Set.range v))
    simp [Plane,Euc] at this hh
    omega
  obtain ⟨I,p,hp,hp'⟩ := Convex.radon_partition hd
  refine ⟨p,fun i => ?_⟩
  by_cases hi : i ∈ I
  · exact convexHull_mono (Set.image_mono (show Iᶜ ⊆ {j | j ≠ i} from
      fun j hj he => hj (he.symm ▸ hi))) hp'
  exact convexHull_mono (Set.image_mono (show I ⊆ {j | j ≠ i} from
    fun j hj he => hi (he ▸ hj))) hp

end ParallelPlanes
