-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.TwoLists

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def horizontalPair (t : ℝ) : Finset Z := {(1,-t),(-1,-t)}
def verticalPair (t : ℝ) : Finset Z := {(-t,1),(-t,-1)}

def Lowest (A : Set Z) (z : Z) := ∀ w ∈ A, z.2 ≤ w.2

def EndRays (A : Set Z) (d : Z) : Prop :=
  IsConvexBody A ∧ (∀ z ∈ A, z.2 ≤ 0) ∧ (0,0) ∈ A ∧
  (∃ X : ℝ, 0 < X ∧ (X,0) ∈ A) ∧ ∀ z ∈ A, Lowest A z → Illuminates A d z

def CrossRays (M : Set Z) (D : Finset Z) : Prop :=
  IsConvexBody M ∧ ∀ z ∈ M, (∃ d ∈ D, Illuminates M d z) ∨
    (∃ a ∈ M, ∃ b ∈ M, a.2 < z.2 ∧ z.2 < b.2) ∨
    (∃ a ∈ M, ∃ b ∈ M, a.1 < z.1 ∧ z.1 < b.1)

structure Axial (M : Set Z) (a : ℝ) : Prop where
  body : IsConvexBody M
  nonneg : 0 ≤ a
  limit : ∀ z ∈ M, 0 ≤ z.1 ∧ z.1 ≤ a+1 ∧ 0 ≤ z.2 ∧ z.2 ≤ a+1
  left : (a,0) ∈ M
  right : (a+1,0) ∈ M
  low : (0,a) ∈ M
  high : (0,a+1) ∈ M
  far : (a+1,a+1) ∉ M

/-- A top chord and an opposite supporting face, in coordinates
where horizontal and vertical middle chords have unit length. -/
structure Cap (A : Set Z) (X h l r : ℝ) : Prop where
  body : IsConvexBody A
  wide : 1 ≤ X
  height : 0 < h
  top : ∀ z ∈ A, z.2 ≤ 0
  origin : (0,0) ∈ A
  endPt : (X,0) ∈ A
  shallow : ∀ z ∈ A, -h ≤ z.2
  start : (l,-h) ∈ A
  stop : (r,-h) ∈ A
  span : ∀ z ∈ A, z.2 = -h → l ≤ z.1 ∧ z.1 ≤ r
  deficit : r-l < X

end ParallelPlanes
