-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TraceCount

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

structure CyclicGrid (n : ℕ) (x : ℤ → ℝ) : Prop where
  pos : 2 ≤ n
  strict : StrictMono x
  shift : ∀ i j : ℤ, x (i+j*n) = x i + j*360
  bracket : ∀ r : ℝ, ∃ i : ℤ, x i ≤ r ∧ r < x (i+1)

def gridSample (n : ℕ) (x : ℤ → ℝ) (i : Fin n) := (x (i.val : ℤ) + x (i.val+1 : ℤ))/2

def gridStart (n : ℕ) (x : ℤ → ℝ) (i : Fin n) := x i.val

def gridStop (n : ℕ) (x : ℤ → ℝ) (k : ℕ) (i : Fin n) := x (i.val + k : ℤ)

def gridLift (n : ℕ) (y : Fin n → ℕ) (z : ℤ) : ℝ :=
  (if h : (z % n).toNat < n then (y ⟨_,h⟩ : ℝ) else 0) + (z / (n : ℤ) : ℤ) * (360 : ℝ)

def afterStep (n : ℕ) (y : Fin n → ℕ) (i : Fin n) (k : ℕ) : ℕ :=
  (if h : (i.val+k)%n < n then y ⟨_,h⟩ else 0) + (i.val+k)/n*360

end ParallelPlanes
