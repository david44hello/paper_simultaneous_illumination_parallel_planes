-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Accounts
public import ParallelPlanes.Proofs.Sharp

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}
  {S : Set (Euc n)} {m : ℕ}

theorem cover_marked (hk : IsConvexBody K) (hf : (atSites P K S).Finite) :
    SiteCover P K S (atSites P K S).ncard := by
  let X := atSites P K S
  have hs : X ⊆ K := fun _ hx => hx.1.1
  obtain ⟨U,hu⟩ := exists_finset_illuminates_subset hk hs
  choose! g hg hl using hu
  refine ⟨hf.toFinset.image g,Finset.card_image_le.trans ?_,?_⟩
  · rw [← Set.ncard_coe_finset,hf.coe_toFinset]
  intro x hx hpx
  have hxm : x ∈ X := ⟨hx,hpx⟩
  exact ⟨g x,Finset.mem_image_of_mem _ (hf.mem_toFinset.mpr hxm),hl x hxm⟩

theorem reserve_marked (hf : (atSites P K S).Finite) :
    Reserve P K S hf.toFinset := by
  refine ⟨?_,?_⟩
  · intro x hx
    have hx' := hf.mem_toFinset.mp hx
    exact ⟨hx'.1.1,hx'.2⟩
  · exact fun _ _ _ => ⟨∅,hf.toFinset,by simp,Finset.Subset.refl _,id,id,
      fun z hz => .inl (hf.mem_toFinset.mpr hz)⟩

theorem sharp_account (hk : IsConvexBody K) (h : SharpCover P K S m) : Account P K S m := by
  refine ⟨h.1,?_⟩
  rcases h.2 with ha|⟨hf,hc⟩
  · exact .inl ha
  rcases hc.lt_or_eq with hlt|he
  · exact .inl ⟨_,hlt,cover_marked hk hf⟩
  · exact .inr ⟨_,reserve_marked hf,by rw [← Set.ncard_coe_finset,hf.coe_toFinset,he]⟩

theorem single_account [NeZero n] (h : FiniteProjection P K B) {p : Euc n} (hp : p ∈ locations P K) :
    Account P K {p} 4 := by
  have hd := projection_fiberDim_le h p
  rcases hd.eq_or_lt with hfull|hsmall
  · have hsub : (↑({p} : Finset (Euc n)) : Set (Euc n)) ⊆ sites P K 2 := by
      simpa using (show p ∈ sites P K 2 from ⟨hp,hfull⟩)
    have hb := (projection_body h).1
    have hs : ({p} : Set (Euc n)) ⊆ B := Set.singleton_subset_iff.mpr ((projection_body h).2 hp)
    obtain ⟨U,hU⟩ := exists_finset_illuminates_subset hb hs
    obtain ⟨u,_,hu⟩ := hU p (Set.mem_singleton p)
    have hc := sharp_group h _ hsub (Finset.singleton_nonempty _) ⟨u,by simpa using hu⟩
    simpa using sharp_account h.2.1 hc
  · obtain ⟨hf,hc⟩ := degenerate_fiber P h.2.1 (show fiberDim (r := 2) P K p ≤ 1 by omega)
    have hsmall' : (atSites P K {p}).ncard ≤ 2 := hc.trans (by omega)
    have hh := cover_marked (P := P) (S := {p}) h.2.1 hf
    obtain ⟨U,hU,hl⟩ := hh
    exact ⟨⟨U,by omega,hl⟩,.inl ⟨(atSites P K {p}).ncard,by omega,⟨U,hU,hl⟩⟩⟩

end ParallelPlanes
