-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LinkedEnds
public import ParallelPlanes.Proofs.PlanarExact

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w q : Euc n}
theorem line_full (h : FiniteProjection P K B) (hp : p ∈ locations P K)
    (hv : v ∈ sites P K 2) (hw : w ∈ B) (hs : p ∈ openSegment ℝ v w) :
    p ∈ sites P K 2 :=
  ⟨hp,le_antisymm (projection_fiberDim_le h p) (hv.2.ge.trans (span_ray h hw hs))⟩

theorem line_seven [NeZero n] (h : FiniteProjection P K B)
    (hv : v ∈ sites P K 2) (hw : w ∈ B)
    (hp : p ∈ locations P K) (hq : q ∈ locations P K)
    (hs : p ∈ openSegment ℝ v w) (ht : q ∈ openSegment ℝ v w) :
    SiteCover P K {p,q,v} 7 := by
  let G : Finset (Euc n) := {p,q,v}
  have hsub : (G : Set (Euc n)) ⊆ sites P K 2 := by
    intro z hz
    simp only [G,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact line_full h hp hv hw hs
    · exact line_full h hq hv hw ht
    · exact hv
  have hn : G.Nonempty := ⟨v,by simp [G]⟩
  obtain ⟨hb,hl⟩ := projection_body h
  obtain ⟨u,hu⟩ := point_inward hb (hl hv.1)
  have hG := full_group h G hsub hn ⟨u,by
    simp [G,segment_inward hb (hl hv.1) hw hs hu,segment_inward hb (hl hv.1) hw ht hu,hu]⟩
  have hle : G.card ≤ 3 := by
    have h1 := Finset.card_insert_le p ({q,v} : Finset (Euc n))
    have h2 := Finset.card_insert_le q ({v} : Finset (Euc n))
    rw [Finset.card_singleton] at h2
    unfold G
    omega
  have hp0 := Finset.card_pos.mpr hn
  have hval : planarNumber G.card ≤ 7 := by
    rw [planar_value G.card hp0]
    unfold planarValue
    split_ifs <;> omega
  simpa only [G,Finset.coe_insert,Finset.coe_singleton] using site_increase hG hval

theorem four_line [NeZero n] (h : FiniteProjection P K B)
    (hv : v ∈ vertSet B) (hw : w ∈ vertSet B)
    (hp : p ∈ locations P K) (hq : q ∈ locations P K)
    (hs : p ∈ openSegment ℝ v w) (ht : q ∈ openSegment ℝ v w)
    (hp' : p ∈ openSegment ℝ v q) (hq' : q ∈ openSegment ℝ p w) :
    SiteCover P K {p,q,v,w} 9 := by
  have hl := (projected_vertices h).2.1
  have hs' : p ∈ openSegment ℝ w v := by rwa [openSegment_symm]
  have ht' : q ∈ openSegment ℝ w v := by rwa [openSegment_symm]
  have work (hd : v ∈ sites P K 2 ∨ w ∈ sites P K 2) :
      SiteCover P K {p,q,v,w} 9 := by
    by_cases hv2 : SiteCover P K {v} 2
    · by_cases hwd : w ∈ sites P K 2
      · have hcov := cover_union hv2 (line_seven h hwd hv.1 hp hq hs' ht')
        rw [show ({v} ∪ {p,q,w} : Set _) = {p,q,v,w} by ext; simp; tauto] at hcov
        exact hcov
      have hcov := cover_union (line_seven h (hd.resolve_right hwd) hw.1 hp hq hs ht)
        (site_small h (hl hw) hwd)
      simpa only [Set.insert_union,Set.singleton_union] using hcov
    have hvd := full_when_expensive h (hl hv) hv2
    by_cases hw2 : SiteCover P K {w} 2
    · simpa only [Set.insert_union,Set.singleton_union] using
        cover_union (line_seven h hvd hw.1 hp hq hs ht) hw2
    have hwd := full_when_expensive h (hl hw) hw2
    have hpd := line_full h hp hvd hw.1 hs
    have hqd := line_full h hq hvd hw.1 ht
    by_cases hpv : SiteCover P K {p,v} 4
    · have hf := (five_pair h hqd hwd (hl hv) ht').resolve_right
        (fun h => hv2 (site_increase h.2 (by decide)))
      have hcov := cover_union hpv hf
      rw [show ({p,v} ∪ {q,w} : Set _) = {p,q,v,w} by ext; simp; tauto] at hcov
      exact hcov
    by_cases hpw : SiteCover P K {p,w} 4
    · have hf := (five_pair h hqd hvd (hl hw) ht).resolve_right
        (fun h => hw2 (site_increase h.2 (by decide)))
      have hcov := cover_union hpw hf
      rw [show ({p,w} ∪ {q,v} : Set _) = {p,q,v,w} by ext; simp; tauto] at hcov
      exact hcov
    exact ordered_lift h hv hw hpd hqd hs ht hq' hv2 hw2 hpv hpw
  by_cases hd : v ∈ sites P K 2 ∨ w ∈ sites P K 2
  · exact work hd
  push Not at hd
  have hv2 := site_small h (hl hv) hd.1
  have hw2 := site_small h (hl hw) hd.2
  by_cases hpd : p ∈ sites P K 2
  · have hqd := line_full h hq hpd hw.1 hq'
    rcases five_pair h hpd hqd (hl hv) (by rwa [openSegment_symm]) with hf|⟨hf,hv1⟩
    · simpa only [Set.insert_union,Set.singleton_union] using
        cover_union hf (cover_union hv2 hw2)
    · simpa only [Set.insert_union,Set.singleton_union] using
        cover_union hf (cover_union hv1 hw2)
  have hqd : q ∉ sites P K 2 := fun hq0 =>
    hpd (line_full h hp hq0 hv.1 (by rwa [openSegment_symm]))
  have hcov := cover_union (site_small h hp hpd)
    (cover_union (site_small h hq hqd) (cover_union hv2 hw2))
  simpa only [Set.singleton_union] using site_increase hcov (show 2+(2+(2+2)) ≤ 9 by decide)

end ParallelPlanes
