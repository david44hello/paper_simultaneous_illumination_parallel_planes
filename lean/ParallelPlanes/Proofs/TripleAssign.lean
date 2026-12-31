-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SiteSum
public import ParallelPlanes.Proofs.TripleReserve
public import ParallelPlanes.Proofs.FaceRay
public import ParallelPlanes.Proofs.PairTally
public import ParallelPlanes.Proofs.AssignmentSum

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {A : Finset (Euc n)}

/-- When a vertex needs four lights, sharing with the extra location
leaves eight available for the other two vertices. -/
theorem triple_four (hn : 1 ≤ n) (h : FiniteProjection P K B) (ht : IsPolytope B)
    (hp : p ∈ locations P K) (hc : A.card = 3) (hv : (A : Set (Euc n)) ⊆ vertSet B)
    (hf : (A : Set (Euc n)) ⊆ minExposedFace B p)
    (he : ∃ v ∈ A, ¬ SiteCover P K {v} 3) :
    Account P K (insert p (A : Set (Euc n))) 12 := by
  have : NeZero n := ⟨by omega⟩
  have hV := (projected_vertices h).2.1
  have ha (x) (hx : x ∈ A) := (single_account h (hV (hv hx))).1
  have hpair (v) (hva : v ∈ A) (hh : ¬ SiteCover P K {v} 3) :
      SiteCover P K {p,v} 4 ∧ (atSites P K {v}).Finite ∧ (atSites P K {v}).ncard = 4 := by
    have hd := full_when_expensive h (hV (hv hva)) (fun h2 => hh (site_increase h2 (by decide)))
    obtain ⟨u,hup,huv⟩ := face_inward hn h ht hp (hf hva) (hv hva)
    exact ⟨pair_four h (face_full h ht hp (hf hva) hd) hd hup huv (.inr hh),
      four_tally h hd huv hh⟩
  obtain ⟨v,hva,hh⟩ := he
  have hcover := (hpair v hva hh).1
  have hu := site_extra hcover hva (fun x hx _ => ha x hx)
  rw [hc] at hu
  by_cases hl : ∃ x ∈ A, SiteCover P K {x} 3
  · obtain ⟨x,hx,hl⟩ := hl
    exact easy_account (site_one_less hc hva hx (fun he => hh (he ▸ hl)) hcover hl ha)
  have hpairs (x) (hx : x ∈ A) := hpair x hx (fun h3 => hl ⟨x,hx,h3⟩)
  exact ⟨hu, .inr (triple_reserve A hc (fun x hx => (hpairs x hx).2)
    (fun x hx => (hpairs x hx).1))⟩

theorem triple_three (hn : 1 ≤ n) (h : FiniteProjection P K B) (ht : IsPolytope B)
    (hp : p ∈ locations P K) (hpv : p ∉ vertSet B)
    (hc : A.card = 3) (hv : (A : Set (Euc n)) ⊆ vertSet B)
    (hf : (A : Set (Euc n)) ⊆ minExposedFace B p)
    (ha : ∀ v ∈ A, SiteCover P K {v} 3) :
    Account P K (insert p (A : Set (Euc n))) 12 := by
  have : NeZero n := ⟨by omega⟩
  have hV := (projected_vertices h).2.1
  have h4 := (single_account h hp).1
  by_cases he : SiteCover P K (insert p (A : Set (Euc n))) 11
  · exact easy_account he
  have hbig (v) (hva : v ∈ A) : ¬ SiteCover P K {p,v} 5 := by
    intro h5
    apply he
    have hu := site_extra h5 hva (fun x hx _ => ha x hx)
    rwa [hc] at hu
  obtain ⟨w,hw,hw2⟩ : ∃ w ∈ A, ¬ SiteCover P K {w} 2 := by
    by_contra! hall
    have hu := cover_union h4 (site_sum A hall)
    rw [Set.singleton_union,hc] at hu
    exact he (site_increase hu (by decide))
  have hd := full_when_expensive h (hV (hv hw)) hw2
  have hdp := face_full h ht hp (hf hw) hd
  have h3 : SiteCover P K {p} 3 := by
    by_contra hnot
    obtain ⟨u,hup,huw⟩ := face_inward hn h ht hp (hf hw) (hv hw)
    exact hbig w hw (site_increase (pair_four h hdp hd hup huw (.inl hnot)) (by decide))
  have hp2 : ¬ SiteCover P K {p} 2 := by
    intro h2
    have hu := cover_union h2 (site_sum A ha)
    rw [Set.singleton_union,hc] at hu
    exact he hu
  have htally (v) (hva : v ∈ A) :
      ((atSites P K {p}).Finite ∧ (atSites P K {p}).ncard = 3) ∧
      ((atSites P K {v}).Finite ∧ (atSites P K {v}).ncard = 3) := by
    have hv2 : ¬ SiteCover P K {v} 2 := by
      intro h2
      apply hbig v hva
      rw [← Set.singleton_union]
      exact cover_union h3 h2
    have hvd := full_when_expensive h (hV (hv hva)) hv2
    obtain ⟨u,hup,huv⟩ := face_inward hn h ht hp (hf hva) (hv hva)
    have hne : p ≠ v := fun heq => hpv (heq.symm ▸ hv hva)
    have hg : SharpCover P K {p,v} 6 := by
      have hs := sharp_group h {p,v} (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact hdp
        · exact Finset.mem_singleton.mp hz ▸ hvd) (Finset.insert_nonempty _ _)
        ⟨u,by simp [hup,huv]⟩
      simpa [hne] using hs
    rcases hg.2 with ⟨j,hj,hj'⟩|⟨hfin,hc'⟩
    · exact (hbig v hva (site_increase hj' (by omega))).elim
    · exact pair_tally h.2.1 hne hfin hc' hp2 hv2
  have hfin (x) (hx : x ∈ insert p A) : (atSites P K {x}).Finite ∧ (atSites P K {x}).ncard = 3 := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact (htally w hw).1
    · exact (htally x hx).2
  have hsum := site_exact_sum h.2.1 _ hfin
  rwa [Finset.coe_insert, Finset.card_insert_of_notMem (show p ∉ A from fun h' => hpv (hv h')),hc] at hsum

theorem triple_assignment (hn : 1 ≤ n) (h : FiniteProjection P K B) (ht : IsPolytope B)
    (hp : p ∈ locations P K \ vertSet B) (hc : A.card = 3)
    (hv : (A : Set (Euc n)) ⊆ vertSet B) (hf : (A : Set (Euc n)) ⊆ minExposedFace B p) :
    Account P K (insert p (A : Set (Euc n))) (4*A.card) := by
  rw [hc]
  by_cases ha : ∃ v ∈ A, ¬ SiteCover P K {v} 3
  · exact triple_four hn h ht hp.1 hc hv hf ha
  · push Not at ha
    exact triple_three hn h ht hp.1 hp.2 hc hv hf ha

end ParallelPlanes
