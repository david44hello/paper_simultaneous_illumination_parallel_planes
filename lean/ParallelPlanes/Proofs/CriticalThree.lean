-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CriticalPair
public import ParallelPlanes.Proofs.TriangleCost
public import ParallelPlanes.Proofs.ShiftInside
public import ParallelPlanes.Proofs.ShiftPair
public import ParallelPlanes.Proofs.MixSlides
public import ParallelPlanes.Proofs.SlideAmbient
public import ParallelPlanes.Proofs.StraddleSections
public import ParallelPlanes.Proofs.EdgeSave

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w : Euc n}

/-- If one end costs only two, the other end and middle force six
directions and hence a triangular middle. Either one end fits into the middle
or convex interpolation puts the other strictly inside it after translation. -/
theorem critical_three [NeZero n] (h : FiniteProjection P K B)
    (hc : CriticalEnds P K B p v w) : ¬ SiteCover P K {v} 2 := by
  intro hv2
  have hc' := hc.flip
  have he := hc
  obtain ⟨_,_,_,_,hs,_,hp,hv,hw,_,_,h7⟩ := he
  obtain ⟨a,ha,hva⟩ := hv.1
  obtain ⟨b,hb,hwb⟩ := hw.1
  have ha' : a ∈ fiber (r := 2) P K v := ⟨ha.1,hva⟩
  have hb' : b ∈ fiber (r := 2) P K w := ⟨hb.1,hwb⟩
  obtain ⟨s,t,hs,ht,hst,he⟩ := hs
  let o := s • a + t • b
  have ho : o ∈ fiber (r := 2) P K p := by
    refine ⟨h.2.1.convex ha.1 hb.1 hs.le ht.le hst,?_⟩
    change P (s • a + t • b) = p
    rw [map_add,map_smul,map_smul,hva,hwb,he]
  obtain ⟨ι⟩ := kernel_plane h.1
  have hM := plane_body ι h.2.1 ho hp.2
  have hW := plane_body ι h.2.1 hb' hw.2
  have hh := critical_cost h hc' ι hb' ho hv2
  obtain ⟨h6,hchart,hf,he'⟩ := six_chart hW hM (by omega)
  by_cases hfit : Fits (localPlane ι K b) (localPlane ι K o)
  · rcases fit_slides hW hchart hfit with hs'|heq
    · have hw2 := slide_ambient h ι hb' ho hp hs'
      have hp3 := three_from_chart h ι ho hf he'
      apply h7
      simpa only [Set.singleton_union] using cover_union hp3 (cover_union hv2 hw2)
    · have hle := shift_pair hM heq
      omega
  · have hstr := straddle_sections h.2.1 ι a b hs ht hst
    have hv1 := slide_ambient h ι ha' ho hp (mix_slides hW hchart hstr hfit)
    have hh' := critical_cost h hc' ι hb' ho hv1
    omega

theorem expensive_edge [NeZero n] (h : FiniteProjection P K B)
    (hm : v ∈ vertSet B) (hv : v ∈ sites P K 2)
    (htwo : ¬ SiteCover P K {v} 2) (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    {a : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K v)
    {x y : Plane} {g : Plane →ₗ[ℝ] ℝ} (he : LongEdge (localPlane ι K a) x y g) :
    AreAntipodal K (planePoint ι a x) (planePoint ι a y) := by
  have ht (z : Plane) (hz : z ∈ localPlane ι K a) : planePoint ι a z ∈ frontier K := by
    rw [h.2.1.frontier_eq_sdiff]
    refine ⟨hz,?_⟩
    intro hi
    let Q : Euc (n+2) →L[ℝ] Euc n := ⟨P,P.continuous_of_finiteDimensional⟩
    have hsub : P '' interior K ⊆ interior B := by
      rw [← h.2.2.1]
      exact interior_maximal (Set.image_mono interior_subset) (Q.isOpenMap h.1 _ isOpen_interior)
    have hfr := (projection_body h).1.extremePoints_subset_frontier hm
    rw [(projection_body h).1.frontier_eq_sdiff] at hfr
    exact hfr.2 (hsub ⟨_,hi,plane_mem ι ha z⟩)
  have hne : planePoint ι a x ≠ planePoint ι a y := by
    intro heq
    obtain ⟨f,hlt,_⟩ := he.anti.2.2
    exact hlt.ne (congrArg f (ι.injective (Subtype.ext (add_left_cancel heq))))
  apply (not_areCompatible_iff_areAntipodal h.2.1 (ht x he.anti.1) (ht y he.anti.2.1) hne).mp
  exact fun hh => htwo (edge_save h ι ha hv he hh)

theorem critical_edge [NeZero n] (h : FiniteProjection P K B)
    (hc : CriticalEnds P K B p v w) (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    {a : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K v)
    {x y : Plane} {g : Plane →ₗ[ℝ] ℝ} (he : LongEdge (localPlane ι K a) x y g) :
    AreAntipodal K (planePoint ι a x) (planePoint ι a y) := by
  exact expensive_edge h hc.2.1 hc.2.2.2.2.2.2.2.1 (critical_three h hc) ι ha he

end ParallelPlanes
