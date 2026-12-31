-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ProjectionCost

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ}

def atSites (P : Project n) (K : Set (Euc (n+2))) (X : Set (Euc n)) :=
  {x ∈ K.extremePoints ℝ | P x ∈ X}

def SharpCover (P : Project n) (K : Set (Euc (n+2))) (X : Set (Euc n)) (m : ℕ) :=
  SiteCover P K X m ∧
    ((∃ j < m, SiteCover P K X j) ∨ ((atSites P K X).Finite ∧ (atSites P K X).ncard ≤ m))

variable {P : Project n} {K : Set (Euc (n+2))}

theorem sharp_union {S T : Set (Euc n)} {j k : ℕ}
    (hs : SharpCover P K S j) (ht : SharpCover P K T k) : SharpCover P K (S ∪ T) (j+k) := by
  refine ⟨cover_union hs.1 ht.1,?_⟩
  rcases hs.2 with ⟨a,ha,hac⟩ | ⟨hf,hc⟩
  · exact .inl ⟨a+k, by omega, cover_union hac ht.1⟩
  rcases ht.2 with ⟨a,ha,hac⟩ | ⟨hf',hc'⟩
  · exact .inl ⟨j+a,by omega,cover_union hs.1 hac⟩
  right
  have he : atSites P K (S ∪ T) = atSites P K S ∪ atSites P K T := by
    ext x
    exact and_or_left
  rw [he]
  exact ⟨hf.union hf', (Set.ncard_union_le _ _).trans (add_le_add hc hc')⟩

theorem sharp_sum {ι : Type} [Fintype ι] (G : ι → Set (Euc n)) (m : ι → ℕ)
    (h : ∀ i, SharpCover P K (G i) (m i)) :
    SharpCover P K (⋃ i, G i) (∑ i, m i) := by
  have hfin (T : Finset ι) : SharpCover P K (⋃ i ∈ T, G i) (∑ i ∈ T, m i) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      exact ⟨⟨∅,by simp,fun _ _ hx => hx.elim⟩,.inr (by simp [atSites])⟩
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
      exact sharp_union (h i) ih
  simpa using hfin Finset.univ

end ParallelPlanes
