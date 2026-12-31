-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Savings

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ}

/-- To retain any compatible pair of marked points, pay for some of the remaining
fibers immediately and leave a finite list of points to serve individually. -/
def Reserve (P : Project n) (K : Set (Euc (n+2))) (S : Set (Euc n))
    (A : Finset (Euc (n+2))) : Prop :=
  (∀ a ∈ A, a ∈ K ∧ P a ∈ S) ∧
  ∀ x y : Euc (n+2), AreCompatible K x y →
    ∃ U T : Finset (Euc (n+2)), U.card + T.card ≤ A.card ∧
    T ⊆ A ∧ (x ∈ A → x ∈ T) ∧ (y ∈ A → y ∈ T) ∧
    ∀ z ∈ atSites P K S, z ∈ T ∨ ∃ u ∈ U, Illuminates K u z

def Account (P : Project n) (K : Set (Euc (n+2))) (S : Set (Euc n)) (m : ℕ) : Prop :=
  SiteCover P K S m ∧
    ((∃ j < m, SiteCover P K S j) ∨ ∃ A, Reserve P K S A ∧ A.card = m)

end ParallelPlanes
