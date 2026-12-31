-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Triangles

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def sideAt (B : Set Plane) (a : ℝ) : Set Plane :=
  {x ∈ B | ∀ y ∈ B, leftForm a x ≤ leftForm a y}

def edgeAngles (B : Set Plane) : Set ℝ :=
  {a | (sideAt B a).Nontrivial}

structure PairedList (B : Set Plane) (k : ℕ) (a : ℕ → ℝ) : Prop where
  body : IsConvexBody B
  poly : IsPolytope B
  count : 2 ≤ k
  inc : StrictMono a
  shift : ∀ i, a (i+k) = a i + 180
  side : ∀ i, a i ∈ edgeAngles B
  gap : ∀ i q, a i < q → q < a (i+1) → q ∉ edgeAngles B

def FullCore (B : Set Plane) (K : Set (Space 2)) : Set Plane :=
  {p ∈ interior B | ∀ z ∈ square, (p,z) ∈ K}

def OnRoute (T : Set Plane) (h x : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ x + t • h ∈ T

def EdgeContacts (B : Set Plane) (K : Set (Space 2)) :=
  ∀ L, Edge B L → ∀ c ∈ corners, ∃ p ∈ L, c ∈ slice K p

end ParallelPlanes
