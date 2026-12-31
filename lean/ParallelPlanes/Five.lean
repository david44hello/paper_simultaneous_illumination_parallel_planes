-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- The chord and compactness data used for one fiber. -/
structure GridFiber (F : Set Z) : Prop where
  compact : IsCompact F
  convex : Convex ℝ F
  sub : F ⊆ square
  hor : Horizontal F
  ver : Vertical F
  side : FullSide F

def Reaches (F : Set Z) (z d : Z) := ∃ r : ℝ, 0 < r ∧ z + r • d ∈ F

/-- Ties of a supporting functional with a selected direction can be lifted
if every crossed fiber reaches this level and the whole square goes beyond. -/
def Protects (F : Set Z) (z d : Z) : Prop :=
  ∀ f : Z →ₗ[ℝ] ℝ, f ≠ 0 → (∀ w ∈ F, f w ≤ f z) → f d = 0 →
    (∀ E : Set Z, E ⊆ square → Horizontal E → Vertical E → ∃ w ∈ E, f z ≤ f w) ∧
      ∃ w ∈ square, f z < f w

def Ready (F : Set Z) (z d : Z) : Prop := d ≠ 0 ∧ Reaches F z d ∧ Protects F z d

def Works (F : Set Z) (V : Finset Z) : Prop := ∀ z ∈ F, ∃ d ∈ V, Ready F z d

def FiveCover (A : Finset (Set Z)) : Prop :=
  ∃ V : Finset Z, V.card ≤ 5 ∧ ∀ F ∈ A, Works F V

def South (F : Set Z) : Prop := ∀ x ∈ Icc (0 : ℝ) 1, (x,0) ∈ F
def North (F : Set Z) : Prop := ∀ x ∈ Icc (0 : ℝ) 1, (x,1) ∈ F
def West (F : Set Z) : Prop := ∀ y ∈ Icc (0 : ℝ) 1, (0,y) ∈ F
def East (F : Set Z) : Prop := ∀ y ∈ Icc (0 : ℝ) 1, (1,y) ∈ F

def OnlyS (F : Set Z) := South F ∧ ¬North F ∧ ¬West F ∧ ¬East F
def OnlyN (F : Set Z) := North F ∧ ¬South F ∧ ¬West F ∧ ¬East F
def OnlyW (F : Set Z) := West F ∧ ¬East F ∧ ¬South F ∧ ¬North F
def OnlyE (F : Set Z) := East F ∧ ¬West F ∧ ¬South F ∧ ¬North F

def flipV (F : Set Z) := {z : Z | (z.1, 1-z.2) ∈ F}
def flipH (F : Set Z) := {z : Z | (1-z.1, z.2) ∈ F}
def swapF (F : Set Z) := {z : Z | (z.2,z.1) ∈ F}
def revV (d : Z) : Z := (d.1,-d.2)
def revH (d : Z) : Z := (-d.1,d.2)
def swapD (d : Z) : Z := (d.2,d.1)

def AdjacentRays (e : ℝ) : Finset Z :=
  {(1,1),(-1,1),(1,-1),(-e,-1),(-1,-e)}
def OpposedRays (t q : ℝ) : Finset Z :=
  {(t,1),(t-1,1),(q,-1),(q-1,-1)}

end ParallelPlanes
