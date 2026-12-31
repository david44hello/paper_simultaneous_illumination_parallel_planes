-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

abbrev Dual (n : ℕ) := Space n →L[ℝ] ℝ
abbrev Flag (n : ℕ) := Space n × Dual n

variable {n : ℕ}

def UnitSupport (K : Set (Space n)) (x : Space n) (f : Dual n) : Prop :=
  x ∈ K ∧ ‖f‖ = 1 ∧ ∀ y ∈ K, f y ≤ f x

def TiltTest (B : Set (Euc n)) (K X : Set (Space n)) (d : Z) : Prop :=
  d ≠ 0 ∧ ∃ R : Set (Flag n), IsClosed R ∧
    (∀ x ∈ X, ∀ f, UnitSupport K x f → (x,f) ∈ R) ∧
    ∀ x f, UnitSupport K x f → (x,f) ∈ R →
      f (0,d) ≤ 0 ∧ (f (0,d) = 0 → ∀ h, Illuminates B h x.1 → f (h,0) < 0)

def PlanarSupport (F : Set Z) (z : Z) (u v : ℝ) :=
  ∀ w ∈ F, u * (w.1 - z.1) + v * (w.2 - z.2) ≤ 0

def WestNormal (F : Set Z) (z : Z) :=
  ∀ u v, PlanarSupport F z u v → u ≤ 0

def SouthNormal (F : Set Z) (z : Z) :=
  ∀ u v, PlanarSupport F z u v → v ≤ 0

def EastNormal (F : Set Z) (z : Z) :=
  ∀ u v, PlanarSupport F z u v → 0 ≤ u

def NorthNormal (F : Set Z) (z : Z) :=
  ∀ u v, PlanarSupport F z u v → 0 ≤ v

def freePoint (F : Set Z) (z : Z) :=
  z ≠ (0,1) ∧ z ≠ (1,0) ∧ (z.1 + z.2 = 1 → ¬ ((0,1) ∈ F ∧ (1,0) ∈ F))

def goodE (K : Set (Space n)) (x : Space n) :=
  x.2.1 + x.2.2 ≤ 1 ∧ WestNormal (slice K x.1) x.2

def goodN (K : Set (Space n)) (x : Space n) :=
  x.2.1 + x.2.2 ≤ 1 ∧ SouthNormal (slice K x.1) x.2

def goodW (K : Set (Space n)) (x : Space n) :=
  1 ≤ x.2.1 + x.2.2 ∧ EastNormal (slice K x.1) x.2

def goodD (K : Set (Space n)) (x : Space n) :=
  1 ≤ x.2.1 + x.2.2 ∧ NorthNormal (slice K x.1) x.2

def unlit (K : Set (Space n)) (U : Finset (Space n)) : Set (Space n) :=
  {x ∈ K | ¬ ∃ u ∈ U, Illuminates K u x}

end ParallelPlanes
