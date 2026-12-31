-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.Witnesses

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-! Finite samples of directions are enclosed by closed arcs of illumination.
The same boundary point always uses the same arc, independently of the cut. -/

def Inside (a b q : ℝ) := ∃ m : ℤ, a ≤ q + m * 360 ∧ q + m * 360 ≤ b

variable {α : Type}

def Hits (A B : α → ℝ) (k : ℕ) : Prop :=
  ∃ D : Finset ℝ, D.card ≤ k ∧ ∀ x, ∃ q ∈ D, Inside (A x) (B x) q

def DisjointFamily (A B : α → ℝ) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬∃ q, Inside (A x) (B x) q ∧ Inside (A y) (B y) q

def Missed (A B : α → ℝ) (u v : ℝ) : Set α :=
  {x | ¬Inside (A x) (B x) u ∧ ¬Inside (A x) (B x) v}

structure Walk (A B : α → ℝ) where
  r : ℕ → ℝ
  label : ℕ → α
  shift : ℕ → ℤ
  sep : ∀ i, r i < A (label i) + shift i * 360
  stop : ∀ i, B (label i) + shift i * 360 = r (i+1)
  first : ∀ i (x : α) (m : ℤ), r i < A x + m * 360 → r (i+1) ≤ B x + m * 360

abbrev Boundary {t : ℕ} (C : Family t) := {x : Fin t × Plane // x.2 ∈ frontier (C x.1)}

def Lit {t : ℕ} {C : Family t} (x : Boundary C) (q : ℝ) :=
  Illuminates (C x.val.1) (unitVecDeg q) x.val.2

def AxisMiss {t : ℕ} (C : Family t) (u v : ℝ) : Set (Boundary C) :=
  {x | ¬Lit x u ∧ ¬Lit x v}

def Distinguished {t : ℕ} (C : Family t) : Set (Boundary C) :=
  {x | ∃ u v, (AxisMiss C u v).Finite ∧ (AxisMiss C u v).ncard ≤ 2*t ∧ x ∈ AxisMiss C u v}

def Sample {t : ℕ} {C : Family t} (D : Finset ℝ) (A B : Boundary C → ℝ) :=
  (Set.range A).Finite ∧ (Set.range B).Finite ∧ (∀ x, A x ≤ B x) ∧
  (∀ x q, Inside (A x) (B x) q → Lit x q) ∧
  (∀ x, ∀ q ∈ D, Lit x q → Inside (A x) (B x) q)

end ParallelPlanes
