-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Reserve

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}
  {S T : Set (Euc n)} {m k : ℕ}

theorem reserve_add {A D : Finset (Euc (n+2))}
    (ha : Reserve P K S A) (hd : Reserve P K T D) (hst : Disjoint S T) :
    Reserve P K (S ∪ T) (A ∪ D) ∧ (A ∪ D).card = A.card + D.card := by
  have had : Disjoint A D := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => Set.disjoint_left.mp hst (ha.1 x hx).2 (hd.1 x hy).2
  refine ⟨⟨?_,?_⟩,Finset.card_union_of_disjoint had⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hs|ht
    · exact ⟨(ha.1 x hs).1,.inl (ha.1 x hs).2⟩
    · exact ⟨(hd.1 x ht).1,.inr (hd.1 x ht).2⟩
  · intro x y hxy
    obtain ⟨U,V,hc,hv,hx,hy,hl⟩ := ha.2 x y hxy
    obtain ⟨U',V',hc',hv',hx',hy',hl'⟩ := hd.2 x y hxy
    refine ⟨U ∪ U',V ∪ V',?_,Finset.union_subset_union hv hv',?_,?_,?_⟩
    · rw [Finset.card_union_of_disjoint had]
      have := Finset.card_union_le U U'
      have := Finset.card_union_le V V'
      omega
    · simp only [Finset.mem_union]
      exact Or.imp hx hx'
    · simp only [Finset.mem_union]
      exact Or.imp hy hy'
    · rintro z ⟨hz,hs|ht⟩
      · rcases hl z ⟨hz,hs⟩ with hv|⟨u,hu,huz⟩
        · exact .inl (Finset.mem_union_left _ hv)
        · exact .inr ⟨u,Finset.mem_union_left _ hu,huz⟩
      · rcases hl' z ⟨hz,ht⟩ with hv|⟨u,hu,huz⟩
        · exact .inl (Finset.mem_union_right _ hv)
        · exact .inr ⟨u,Finset.mem_union_right _ hu,huz⟩

theorem account_add (ha : Account P K S m) (hb : Account P K T k) (hd : Disjoint S T) :
    Account P K (S ∪ T) (m+k) := by
  refine ⟨cover_union ha.1 hb.1,?_⟩
  rcases ha.2 with ⟨j,hj,hc⟩|⟨A,hA,he⟩
  · exact .inl ⟨j+k,by omega,cover_union hc hb.1⟩
  rcases hb.2 with ⟨j,hj,hc⟩|⟨D,hD,hf⟩
  · exact .inl ⟨m+j,by omega,cover_union ha.1 hc⟩
  obtain ⟨hr,hc⟩ := reserve_add hA hD hd
  exact .inr ⟨_,hr,hc.trans (congrArg₂ (· + ·) he hf)⟩

theorem account_sum {ι : Type} (J : Finset ι) (G : ι → Set (Euc n)) (b : ι → ℕ)
    (ha : ∀ i ∈ J, Account P K (G i) (b i)) (hd : Set.PairwiseDisjoint ↑J G) :
    Account P K (⋃ i ∈ J, G i) (∑ i ∈ J, b i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    refine ⟨⟨∅,by simp,fun _ _ hx => hx.elim⟩,.inr ⟨∅,⟨by simp,?_⟩,rfl⟩⟩
    exact fun x y _ => ⟨∅,∅,by simp [atSites]⟩
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    have hji {j : ι} (hj : j ∈ J) : j ∈ insert i J := Finset.mem_insert.mpr (.inr hj)
    refine account_add (ha i (Finset.mem_insert_self _ _))
      (ih (fun j hj => ha j (hji hj)) (fun _ hj _ hk hne => hd (hji hj) (hji hk) hne)) ?_
    rw [Set.disjoint_left]
    intro p hp hmem
    obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
    obtain ⟨hj',hp'⟩ := mem_iUnion.mp hj
    exact Set.disjoint_left.mp (hd (Finset.mem_insert_self _ _) (hji hj')
      (fun he => hi (he ▸ hj'))) hp hp'

end ParallelPlanes
