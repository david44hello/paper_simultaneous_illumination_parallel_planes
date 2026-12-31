-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def Sees {t : ℕ} {C : Family t} (D : Finset ℝ) (z : Boundary C) (q : ℝ) :=
  (∃ d ∈ D, ∃ m : ℤ, q = d + m*360) ∧ Lit z q

def RobustSample {t : ℕ} (C : Family t) (k : ℕ) (D : Finset ℝ) :=
  ∀ f : Fin (k+1) → Boundary C, ∃ i j, i ≠ j ∧
    ∃ q : Fin 3 → ℝ, (∀ u, q u ∈ D ∧ Lit (f i) (q u) ∧ Lit (f j) (q u)) ∧
      ∀ u v, unitVecDeg (q u) = unitVecDeg (q v) → u = v

def Window (x : ℕ → ℝ) (i : ℕ) (q : ℝ) :=
  ∃ m : ℤ, x i < q + m*360 ∧ q + m*360 ≤ x (i+2)

/-- A two-turn greedy orbit in increasing order of angular position. -/
structure Orbit {t : ℕ} (C : Family t) (k : ℕ) (D : Finset ℝ)
    (x : ℕ → ℝ) (z : ℕ → Boundary C) : Prop where
  strict : StrictMono x
  shift : ∀ i, x (i+(2*k+1)) = x i + 360
  repeatLabel : ∀ i, z (i+(2*k+1)) = z i
  distinct : ∀ i j, i < j → j < i+(2*k+1) → z i ≠ z j
  inside : ∀ i q, Sees D (z i) q → Window x i q
  nonempty : ∀ i, ∃ q, x i < q ∧ q ≤ x (i+2) ∧ Lit (z i) q

end ParallelPlanes
