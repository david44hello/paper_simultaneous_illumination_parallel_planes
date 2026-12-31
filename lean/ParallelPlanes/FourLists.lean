-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Dominant
public import ParallelPlanes.Seven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def FourLists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A M N W : Set E) : Prop :=
  ∃ U V : Finset E, U.card + V.card ≤ 9 ∧ IlluminatesSet A U A ∧
    IlluminatesSet W V W ∧ IlluminatesSet M (U ∪ V) M ∧ IlluminatesSet N (U ∪ V) N

def CornerPatch (D : Set Z) (z : Z) : Prop :=
  ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
    ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → y ∈ D →
      ∃ u ∈ horizontalPair t, Illuminates D u y

def Linked (A M N W : Set Plane) :=
  HardTriple A M W ∧ IsConvexBody N ∧ Straddles M N W ∧
    (∀ x y g, LongEdge A x y g → ∃ f : Plane →ₗ[ℝ] ℝ,
      f x < f y ∧ ChordBound A f (f y-f x) ∧ ChordBound M f (f y-f x) ∧
      ChordBound W f (f y-f x) ∧ ChordBound N f (f y-f x))

end ParallelPlanes
