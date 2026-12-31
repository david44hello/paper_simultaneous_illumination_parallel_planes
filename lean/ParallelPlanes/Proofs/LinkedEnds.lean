-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FivePair
public import ParallelPlanes.Proofs.FourSections
public import ParallelPlanes.Proofs.LiftFour

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w q : Euc n}
theorem line_end [NeZero n] (h : FiniteProjection P K B)
    (hp : p ∈ sites P K 2) (hv : v ∈ vertSet B) (hw : w ∈ B)
    (hs : p ∈ openSegment ℝ v w) (hv2 : ¬ SiteCover P K {v} 2)
    (hpair : ¬ SiteCover P K {p,v} 4)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {a o : Euc (n+2)}
    (ha : a ∈ fiber (r := 2) P K v) (ho : o ∈ fiber (r := 2) P K p)
    (b : Euc (n+2)) :
    HardEnd (localPlane ι K a) (localPlane ι K o) (localPlane ι K b) ∧
      ¬ IsParallelotope (localPlane ι K o) ∧
      ∀ x y g, LongEdge (localPlane ι K a) x y g →
        ∃ f : Plane →ₗ[ℝ] ℝ, f x < f y ∧
          ∀ j, ChordBound (localPlane ι K j) f (f y-f x) := by
  have hd := full_when_expensive h ((projected_vertices h).2.1 hv) hv2
  let C : Family 2 := ![localPlane ι K a,localPlane ι K o]
  have hC : Bodies C := by
    intro i
    fin_cases i
    · exact plane_body ι h.2.1 ha hd.2
    · exact plane_body ι h.2.1 ho hp.2
  have hgt : 4 < simultaneous C :=
    lt_of_not_ge fun hle => hpair (site_increase (pair_planar h hp hd hw hs ι ha ho) hle)
  have hn (i : Fin 2) : ¬ IsParallelotope (C i) :=
    fun hi => hgt.not_ge (planar_box (by decide) hC ⟨i,hi⟩)
  have hwidth (x y g) (he : LongEdge (localPlane ι K a) x y g) :
      ∃ f : Plane →ₗ[ℝ] ℝ, f x < f y ∧ ∀ j, ChordBound (localPlane ι K j) f (f y-f x) := by
    obtain ⟨_,_,L,hlt,hbound⟩ := expensive_edge h hv hd hv2 ι ha he
    let f := L.comp ((LinearMap.ker P).subtype.comp ι.toLinearMap)
    have he' (z : Plane) (q : Euc (n+2)) : L (planePoint ι q z) = L q + f z := map_add _ _ _
    rw [he',he'] at hlt
    refine ⟨f,by linarith,?_⟩
    intro j u hu t ht
    have h₁ := (hbound (planePoint ι j u) hu).1
    have h₂ := (hbound (planePoint ι j t) ht).2
    rw [he',he'] at h₁ h₂
    linarith
  refine ⟨⟨hC 0,hn 0,pair_obstruction hC hgt,?_⟩,hn 1,hwidth⟩
  intro x y g he
  obtain ⟨f,hf,hb⟩ := hwidth x y g he
  exact ⟨f,hf,hb _,hb _,hb _⟩

theorem ordered_lift [NeZero n] (h : FiniteProjection P K B)
    (hv : v ∈ vertSet B) (hw : w ∈ vertSet B) (hp : p ∈ sites P K 2) (hq : q ∈ sites P K 2)
    (hs : p ∈ openSegment ℝ v w) (ht : q ∈ openSegment ℝ v w)
    (hq' : q ∈ openSegment ℝ p w)
    (hv2 : ¬ SiteCover P K {v} 2) (hw2 : ¬ SiteCover P K {w} 2)
    (hpv : ¬ SiteCover P K {p,v} 4) (hpw : ¬ SiteCover P K {p,w} 4) :
    SiteCover P K {p,q,v,w} 9 := by
  have hd := full_when_expensive h ((projected_vertices h).2.1 hv) hv2
  have hd' := full_when_expensive h ((projected_vertices h).2.1 hw) hw2
  obtain ⟨a,ha⟩ := at_location hd.1
  obtain ⟨b,hb⟩ := at_location hd'.1
  obtain ⟨ι⟩ := kernel_plane h.1
  have hB := (projection_body h).1
  obtain ⟨u,hu⟩ := point_inward hB hv.1
  obtain ⟨t,ht'⟩ := point_inward hB hw.1
  have hu' := segment_inward hB hv.1 hw.1 hs hu
  have hu'' := segment_inward hB hv.1 hw.1 ht hu
  have hs' : p ∈ openSegment ℝ w v := by rwa [openSegment_symm]
  have ht1 := segment_inward hB hw.1 hv.1 hs' ht'
  have ht2 := segment_inward hB hw.1 hv.1 (show q ∈ openSegment ℝ w v by rwa [openSegment_symm]) ht'
  obtain ⟨s,r,hs0,hr0,hsr,he⟩ := hs
  let o := s • a + r • b
  have ho : o ∈ fiber (r := 2) P K p := by
    refine ⟨h.2.1.convex ha.1 hb.1 hs0.le hr0.le hsr,?_⟩
    change P (s • a + r • b) = p
    rw [map_add,map_smul,map_smul,ha.2,hb.2,he]
  obtain ⟨j,k,hj,hk,hjk,he'⟩ := hq'
  let c := j • o + k • b
  have hc : c ∈ fiber (r := 2) P K q := by
    refine ⟨h.2.1.convex ho.1 hb.1 hj.le hk.le hjk,?_⟩
    change P (j • o + k • b) = q
    rw [map_add,map_smul,map_smul,ho.2,hb.2,he']
  obtain ⟨hA,hm,hwidth⟩ := line_end h hp hv hw.1 ⟨s,r,hs0,hr0,hsr,he⟩ hv2 hpv ι ha ho b
  have hW := (line_end h hp hw hv.1 hs' hw2 hpw ι hb ho a).1
  apply lift_four h ι ha hb ho hc hd hp hd' hq ⟨hu,hu',hu''⟩ ⟨ht',ht1,ht2⟩
  refine four_sections ⟨⟨plane_body ι h.2.1 ho hp.2,hm,hA,hW,
    straddle_sections h.2.1 ι a b hs0 hr0 hsr⟩,plane_body ι h.2.1 hc hq.2,
    straddle_sections h.2.1 ι o b hj hk hjk,?_⟩
  intro x y g hx
  obtain ⟨f,hf,hb⟩ := hwidth x y g hx
  exact ⟨f,hf,hb _,hb _,hb _,hb _⟩

end ParallelPlanes
