-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SegmentInward
public import ParallelPlanes.Reserve

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w : Euc n}

private theorem serve_rest {A D : Finset (Euc (n+2))} {x y : Euc (n+2)}
    (ha : (A : Set (Euc (n+2))) = atSites P K {v})
    (hd : (D : Set (Euc (n+2))) = atSites P K {w}) (hcard : A.card = 4)
    (hdis : Disjoint A D) (hc : SiteCover P K {p,v} 4) (hx : x ∉ A) (hy : y ∉ A) :
    ∃ U T : Finset (Euc (n+2)), U.card + T.card ≤ (A ∪ D).card ∧
      T ⊆ A ∪ D ∧ (x ∈ A ∪ D → x ∈ T) ∧ (y ∈ A ∪ D → y ∈ T) ∧
      ∀ z ∈ atSites P K {p,v,w}, z ∈ T ∨ ∃ u ∈ U, Illuminates K u z := by
  obtain ⟨U,hU,hl⟩ := hc
  refine ⟨U,D,?_,Finset.subset_union_right,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hdis,hcard]
    exact Nat.add_le_add_right hU _
  · exact fun h => (Finset.mem_union.mp h).resolve_left hx
  · exact fun h => (Finset.mem_union.mp h).resolve_left hy
  · rintro z ⟨hz,hz'⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz'
    rcases hz' with hz'|hz'|hz'
    · exact .inr (hl z hz (.inl hz'))
    · exact .inr (hl z hz (.inr hz'))
    · left
      change z ∈ (D : Set (Euc (n+2)))
      rw [hd]
      exact ⟨hz,hz'⟩

/-- If different end fibers have no compatible pair, a compatible pair
of marked points can always be kept in the end left for individual service. -/
theorem pair_reserve [NeZero n] (h : FiniteProjection P K B)
    (hv : v ∈ vertSet B) (hw : w ∈ vertSet B) (hne : v ≠ w) (hc : ¬ AreCompatible B v w)
    (hv4 : (atSites P K {v}).Finite ∧ (atSites P K {v}).ncard = 4)
    (hw4 : (atSites P K {w}).Finite ∧ (atSites P K {w}).ncard = 4)
    (hpv : SiteCover P K {p,v} 4) (hpw : SiteCover P K {p,w} 4) :
    ∃ X, Reserve P K {p,v,w} X ∧ X.card = 8 := by
  let A := hv4.1.toFinset
  let D := hw4.1.toFinset
  have ha : (A : Set (Euc (n+2))) = atSites P K {v} := hv4.1.coe_toFinset
  have hd : (D : Set (Euc (n+2))) = atSites P K {w} := hw4.1.coe_toFinset
  have hac : A.card = 4 := by rw [← Set.ncard_coe_finset,ha,hv4.2]
  have hdc : D.card = 4 := by rw [← Set.ncard_coe_finset,hd,hw4.2]
  have hav (x) (hx : x ∈ A) : P x = v := (hv4.1.mem_toFinset.mp hx).2
  have hdw (x) (hx : x ∈ D) : P x = w := (hw4.1.mem_toFinset.mp hx).2
  have hdis : Disjoint A D :=
    Finset.disjoint_left.mpr fun x hx hy => hne ((hav x hx).symm.trans (hdw x hy))
  have hcross (x y) (hx : x ∈ A) (hy : y ∈ D) (hxy : AreCompatible K x y) : False := by
    have hm := projected_pair h (show P x ∈ vertSet B by rwa [hav _ hx]) hxy
    rw [hav x hx,hdw y hy] at hm
    exact hc hm
  refine ⟨A ∪ D,⟨?_,?_⟩,by rw [Finset.card_union_of_disjoint hdis,hac,hdc]⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact ⟨(hv4.1.mem_toFinset.mp hx).1.1,.inr (.inl (hav x hx))⟩
    · exact ⟨(hw4.1.mem_toFinset.mp hx).1.1,.inr (.inr (hdw x hx))⟩
  · intro x y hxy
    by_cases hA : x ∉ A ∧ y ∉ A
    · exact serve_rest ha hd hac hdis hpv hA.1 hA.2
    have hD : x ∉ D ∧ y ∉ D := by
      obtain ⟨u,hux,huy⟩ := hxy
      by_cases hx : x ∈ A
      · exact ⟨Finset.disjoint_left.mp hdis hx,fun hy => hcross x y hx hy ⟨u,hux,huy⟩⟩
      have hy : y ∈ A := by by_contra h'; exact hA ⟨hx,h'⟩
      exact ⟨fun hx' => hcross y x hy hx' ⟨u,huy,hux⟩,Finset.disjoint_left.mp hdis hy⟩
    rw [Finset.union_comm,Set.pair_comm v w]
    exact serve_rest hd ha hdc hdis.symm hpw hD.1 hD.2

end ParallelPlanes
