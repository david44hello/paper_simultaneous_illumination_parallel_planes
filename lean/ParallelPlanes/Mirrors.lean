-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- A reflection or transposition of the unit square. -/
structure Mirror (m l : Z → Z) : Prop where
  inv : Function.Involutive m
  linv : Function.Involutive l
  add : ∀ x y, l (x+y) = l x + l y
  smul : ∀ (r : ℝ) x, l (r • x) = r • l x
  trans : ∀ x y, m (x+y) = m x + l y
  sq : ∀ z ∈ square, m z ∈ square
  grid : ∀ F : Set Z, F ⊆ square → Horizontal F → Vertical F →
    Horizontal (m ⁻¹' F) ∧ Vertical (m ⁻¹' F)
  side : ∀ F : Set Z, FullSide F → FullSide (m ⁻¹' F)

def verM (z : Z) : Z := (z.1,1-z.2)
def horM (z : Z) : Z := (1-z.1,z.2)

end ParallelPlanes
