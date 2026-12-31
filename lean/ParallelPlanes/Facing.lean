-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def Apart (A : Set Plane) (a : Plane) (M : Set Plane) (c : Plane) : Prop :=
  ¬ ∃ u, Illuminates A u a ∧ Illuminates M u c

/-- The two endpoints of an exposed segment are antipodal in their body. -/
structure LongEdge (A : Set Plane) (a b : Plane) (g : Plane →ₗ[ℝ] ℝ) : Prop where
  anti : AreAntipodal A a b
  nz : g ≠ 0
  level : g b = g a
  top : ∀ z ∈ A, g z ≤ g a

/-- A marked point supporting the other side, incompatible with all four endpoints. -/
structure ExtraMark (A M : Set Plane) (a b c d e : Plane) : Prop where
  front : e ∈ frontier A
  left : AreAntipodal A a e
  right : AreAntipodal A b e
  miss₁ : Apart A e M c
  miss₂ : Apart A e M d

structure Facing (A M : Set Plane) (a b c d : Plane) (g : Plane →ₗ[ℝ] ℝ) : Prop where
  first : LongEdge A a b g
  second : LongEdge M c d (-g)
  parallel : along (b-a) (d-c)
  split : (∃ e, ExtraMark A M a b c d e) ∨ (∃ e, ExtraMark M A c d a b e)

end ParallelPlanes
