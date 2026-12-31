-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Polygon

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem mixed_incident {F : Set Z} (hm : Horizontal F ∨ Vertical F) :
    Incident F (0,0) ∧ Incident F (1,1) := by
  rcases hm with ⟨a,_,ha⟩|⟨a,_,ha⟩
  · have h0 := ha 0 (by simp)
    have h1 := ha 1 (by simp)
    constructor
    · intro _
      by_cases he : a = 0
      · subst a; exact ⟨_,h1,by simp,Or.inr rfl⟩
      exact ⟨_,h0,by simp [he],Or.inl rfl⟩
    intro _
    by_cases he : a = 1
    · subst a; exact ⟨_,h0,by simp,Or.inr rfl⟩
    exact ⟨_,h1,by simp [he],Or.inl rfl⟩
  have h0 := ha 0 (by simp)
  have h1 := ha 1 (by simp)
  constructor
  · intro _
    by_cases he : a = 0
    · subst a; exact ⟨_,h1,by simp,Or.inl rfl⟩
    exact ⟨_,h0,by simp [he],Or.inr rfl⟩
  intro _
  by_cases he : a = 1
  · subst a; exact ⟨_,h0,by simp,Or.inl rfl⟩
  exact ⟨_,h1,by simp [he],Or.inr rfl⟩

end ParallelPlanes
