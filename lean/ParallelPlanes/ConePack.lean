-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- A point together with its body index. -/
abbrev Mark (t : ℕ) := Fin t × Plane

variable {t : ℕ}

def rays (C : Family t) (a : Mark t) : Set Plane := {u | Illuminates (C a.1) u a.2}

def marksAt (P : Finset (Mark t)) (i : Fin t) := P.filter (fun a => a.1 = i)

def FilledTriple (P : Finset (Mark t)) (i : Fin t) :=
  (marksAt P i).card = 3 ∧ ∀ j, j ≠ i → (marksAt P j).card = 2

def along (u v : Plane) : Prop := ∃ r : ℝ, 0 < r ∧ r • u = v

def avoids (P : Finset (Mark t)) (u : Plane) :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 = b.1 → ¬ along u (b.2 - a.2)

def CoveredAxis (C : Family t) (a : Mark t) (u : Plane) :=
  u ∈ rays C a ∨ -u ∈ rays C a

def packedExcept (P : Finset (Mark t)) (i : Fin t) :=
  P.filter (fun a => a.1 ≠ i)

end ParallelPlanes
