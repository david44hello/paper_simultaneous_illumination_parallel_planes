-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

abbrev Quadrant := Fin 2 → Bool

def quad (L : Plane ≃ₗ[ℝ] Plane) (s : Quadrant) : Set Plane :=
  {u | ∀ j, 0 < signVal (s j) * L u j}

variable {t : ℕ}

def BoxMarks (C : Family t) (P : Finset (Mark t)) (i : Fin t)
    (L : Plane ≃ₗ[ℝ] Plane) (s : Mark t → Quadrant) : Prop :=
  Set.InjOn s (marksAt P i : Set (Mark t)) ∧ ∀ a ∈ marksAt P i, quad L (s a) ⊆ rays C a

end ParallelPlanes
