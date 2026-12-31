-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CriticalThree

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w q : Euc n}
theorem point_inward [NeZero n] (hB : IsConvexBody B) (hv : v ∈ B) :
    ∃ u, Illuminates B u v := by
  obtain ⟨U,hU⟩ := exists_finset_illuminates_subset hB (singleton_subset_iff.mpr hv)
  obtain ⟨u,_,hu⟩ := hU v (mem_singleton _)
  exact ⟨u,hu⟩

theorem pair_planar [NeZero n] (h : FiniteProjection P K B)
    (hp : p ∈ sites P K 2) (hv : v ∈ sites P K 2)
    (hw : w ∈ B) (hs : p ∈ openSegment ℝ v w)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {a o : Euc (n+2)}
    (ha : a ∈ fiber (r := 2) P K v) (ho : o ∈ fiber (r := 2) P K p) :
    SiteCover P K {p,v} (simultaneous ![localPlane ι K a, localPlane ι K o]) := by
  let C : Family 2 := ![localPlane ι K a,localPlane ι K o]
  have hb : Bodies C := by
    intro i
    fin_cases i
    · exact plane_body ι h.2.1 ha hv.2
    · exact plane_body ι h.2.1 ho hp.2
  obtain ⟨D,hD,hl⟩ := simultaneous_attained hb
  have hB := (projection_body h).1
  have hv' := (projection_body h).2 hv.1
  obtain ⟨u,hu⟩ := point_inward hB hv'
  have hup := segment_inward hB hv' hw hs hu
  have hcov := pair_lift h ι ho ha hp.2 hv.2 hup hu (hl 1) (hl 0)
  rwa [hD] at hcov

theorem at_location (hp : p ∈ locations P K) :
    ∃ x, x ∈ fiber (r := 2) P K p := by
  obtain ⟨x,hx,he⟩ := hp
  exact ⟨x,hx.1,he⟩

/-- When five directions do not suffice for an end and an intervening
section, every section beyond the latter can be translated into it. -/
theorem five_pair [NeZero n] (h : FiniteProjection P K B)
    (hp : p ∈ sites P K 2) (hv : v ∈ sites P K 2)
    (hw : w ∈ locations P K) (hs : p ∈ openSegment ℝ v w) :
    SiteCover P K {p,v} 5 ∨ (SiteCover P K {p,v} 6 ∧ SiteCover P K {w} 1) := by
  by_cases hf : SiteCover P K {p,v} 5
  · exact .inl hf
  obtain ⟨a,ha⟩ := at_location hv.1
  obtain ⟨b,hb⟩ := at_location hw
  obtain ⟨ι⟩ := kernel_plane h.1
  obtain ⟨u,t,hu,ht,he,heq⟩ := hs
  let o := t • b + u • a
  have ho : o ∈ fiber (r := 2) P K p := by
    refine ⟨h.2.1.convex hb.1 ha.1 ht.le hu.le (by linarith),?_⟩
    change P (t • b + u • a) = p
    rw [map_add,map_smul,map_smul,ha.2,hb.2,add_comm,heq]
  have hcov := pair_planar h hp hv ((projection_body h).2 hw) ⟨u,t,hu,ht,he,heq⟩ ι ha ho
  have hgt : 5 < simultaneous ![localPlane ι K a, localPlane ι K o] :=
    lt_of_not_ge fun hh => hf (site_increase hcov hh)
  have hV := plane_body ι h.2.1 ha hv.2
  have hM := plane_body ι h.2.1 ho hp.2
  obtain ⟨h6,hchart,htf,hte⟩ := six_chart hV hM hgt
  refine .inr ⟨site_increase hcov h6.le,?_⟩
  by_cases hfit : Fits (localPlane ι K a) (localPlane ι K o)
  · exfalso
    rcases fit_slides hV hchart hfit with hsl|he'
    · have hv2 := slide_ambient h ι ha ho hp hsl
      have hp3 := three_from_chart h ι ho htf hte
      exact hf (by simpa only [Set.singleton_union] using cover_union hp3 hv2)
    · have hle := shift_pair hM he'
      omega
  · have hstr := straddle_sections h.2.1 ι b a ht hu (by linarith)
    exact slide_ambient h ι hb ho hp (mix_slides hV hchart hstr hfit)

end ParallelPlanes
