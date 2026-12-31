-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.AccountSharp

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem pair_tally (hk : IsConvexBody K) (hne : p ≠ v)
    (hf : (atSites P K {p,v}).Finite) (hc : (atSites P K {p,v}).ncard ≤ 6)
    (hp : ¬ SiteCover P K {p} 2) (hv : ¬ SiteCover P K {v} 2) :
    ((atSites P K {p}).Finite ∧ (atSites P K {p}).ncard = 3) ∧
    ((atSites P K {v}).Finite ∧ (atSites P K {v}).ncard = 3) := by
  have hunion : atSites P K {p, v} = atSites P K {p} ∪ atSites P K {v} := by
    ext x
    simp only [atSites, mem_setOf_eq, mem_union, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, h⟩ => h.elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h2 => Or.inr ⟨hx, h2⟩),
      fun h => h.elim (fun ⟨hx, h1⟩ => ⟨hx, Or.inl h1⟩) (fun ⟨hx, h2⟩ => ⟨hx, Or.inr h2⟩)⟩
  rw [hunion] at hf hc
  have hfp : (atSites P K {p}).Finite := hf.subset (by intro _ hx; exact Or.inl hx)
  have hfv : (atSites P K {v}).Finite := hf.subset (by intro _ hx; exact Or.inr hx)
  have hdisj : Disjoint (atSites P K {p}) (atSites P K {v}) := by
    rw [Set.disjoint_left]
    intro _ hxp hxv
    simp only [atSites, mem_setOf_eq, mem_singleton_iff] at hxp hxv
    exact hne (hxp.2.symm.trans hxv.2)
  have hcard : (atSites P K {p} ∪ atSites P K {v}).ncard =
      (atSites P K {p}).ncard + (atSites P K {v}).ncard :=
    Set.ncard_union_eq hdisj hfp hfv
  have h3p : 3 ≤ (atSites P K {p}).ncard := by
    by_contra h
    obtain ⟨U, hU, hcov⟩ := cover_marked hk hfp
    exact hp ⟨U, by omega, hcov⟩
  have h3v : 3 ≤ (atSites P K {v}).ncard := by
    by_contra h
    obtain ⟨U, hU, hcov⟩ := cover_marked hk hfv
    exact hv ⟨U, by omega, hcov⟩
  exact ⟨⟨hfp, by omega⟩, ⟨hfv, by omega⟩⟩

end ParallelPlanes
