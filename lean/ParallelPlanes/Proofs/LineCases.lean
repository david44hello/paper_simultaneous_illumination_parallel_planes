-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PairReserve
public import ParallelPlanes.Proofs.TripleAssign

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w : Euc n}

theorem minor_sharp (h : FiniteProjection P K B) (hp : p ∈ locations P K)
    (hd : p ∉ sites P K 2) : SharpCover P K {p} 2 := by
  have hlt : fiberDim (r := 2) P K p ≤ 1 :=
    Nat.le_of_lt_succ ((projection_fiberDim_le h p).lt_of_ne (fun he => hd ⟨hp,he⟩))
  obtain ⟨hf,hc⟩ := degenerate_fiber P h.2.1 hlt
  exact ⟨site_small h hp hd,.inr ⟨hf,hc.trans (by omega)⟩⟩

theorem line_minor [NeZero n] (h : FiniteProjection P K B)
    (hp : p ∈ locations P K) (hv : v ∈ vertSet B) (hw : w ∈ vertSet B)
    (hs : p ∈ openSegment ℝ v w) (hvw : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w) (hl : v ∉ sites P K 2) :
    Account P K {p,v,w} 8 := by
  have hV := (projected_vertices h).2.1
  have hv2 := minor_sharp h (hV hv) hl
  have ha := sharp_account h.2.1 hv2
  have hb : Account P K {p,w} 6 := by
    by_cases hf : w ∈ sites P K 2
    · have hfull : p ∈ sites P K 2 := ⟨hp,le_antisymm (projection_fiberDim_le h p)
        (hf.2.ge.trans (span_ray h hv.1 (show p ∈ openSegment ℝ w v by rwa [openSegment_symm])))⟩
      obtain ⟨U,hU⟩ := exists_finset_illuminates_subset (projection_body h).1
        (Set.singleton_subset_iff.mpr hw.1)
      obtain ⟨u,_,hu⟩ := hU w (Set.mem_singleton _)
      have hup := segment_inward (projection_body h).1 hw.1 hv.1
        (show p ∈ openSegment ℝ w v by rwa [openSegment_symm]) hu
      have hsub : (↑({p,w} : Finset (Euc n)) : Set (Euc n)) ⊆ sites P K 2 := by
        intro z hz
        simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl <;> assumption
      have ht := sharp_group h _ hsub (Finset.insert_nonempty _ _) ⟨u,by simp [hu,hup]⟩
      simpa [hpw] using sharp_account h.2.1 ht
    · have hw2 := sharp_account h.2.1 (minor_sharp h (hV hw) hf)
      have hm := account_add (single_account h hp) hw2 (by simpa using hpw)
      simpa only [Set.singleton_union] using hm
  have hvp := hpv.symm
  have ht := account_add ha hb (by simp [hvp,hvw])
  rw [Set.singleton_union,Set.insert_comm] at ht
  exact ht

theorem line_easy (hl : SiteCover P K {p,v,w} 7) :
    Account P K {p,v,w} 8 :=
  ⟨site_increase hl (by decide), .inl ⟨7,by decide,hl⟩⟩

theorem line_four [NeZero n] (h : FiniteProjection P K B)
    (hp : p ∈ sites P K 2) (hv : v ∈ sites P K 2) (hw : w ∈ sites P K 2)
    (hvv : v ∈ vertSet B) (hww : w ∈ vertSet B)
    (hne : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w)
    (hs : p ∈ openSegment ℝ v w) (hh : ¬ SiteCover P K {v} 3) :
    Account P K {p,v,w} 8 := by
  have hl (x y : Euc n) (hx : x ∈ vertSet B) (hy : y ∈ vertSet B)
      (hxy : p ∈ openSegment ℝ x y) : ∃ u, Illuminates B u p ∧ Illuminates B u x := by
    obtain ⟨U,hU⟩ := exists_finset_illuminates_subset (projection_body h).1
      (Set.singleton_subset_iff.mpr hx.1)
    obtain ⟨u,_,hu⟩ := hU x (Set.mem_singleton _)
    exact ⟨u,segment_inward (projection_body h).1 hx.1 hy.1 hxy hu,hu⟩
  obtain ⟨u,hup,huv⟩ := hl v w hvv hww hs
  have hc := pair_four h hp hv hup huv (.inr hh)
  by_cases hw3 : SiteCover P K {w} 3
  · apply line_easy
    simpa only [Set.insert_union,Set.singleton_union] using cover_union hc hw3
  obtain ⟨t,htp,htw⟩ := hl w v hww hvv (by rwa [openSegment_symm])
  have hc' := pair_four h hp hw htp htw (.inr hw3)
  by_cases hcomp : AreCompatible B v w
  · exact line_easy (line_three h hp hv hw hne hpv hpw hs hcomp)
  refine ⟨?_,.inr (pair_reserve h hvv hww hne hcomp (four_tally h hv huv hh)
    (four_tally h hw htw hw3) hc hc')⟩
  simpa only [Set.insert_union,Set.singleton_union] using cover_union hc (single_account h hw.1).1

end ParallelPlanes
