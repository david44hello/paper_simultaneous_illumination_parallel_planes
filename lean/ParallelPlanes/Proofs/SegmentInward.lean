-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PlanarExact
public import ParallelPlanes.Proofs.LiftGroup

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w : Euc n}

theorem segment_inward (hb : IsConvexBody B) (hv : v ∈ B) (hw : w ∈ B)
    (hs : p ∈ openSegment ℝ v w) {u : Euc n} (hu : Illuminates B u v) :
    Illuminates B u p := by
  obtain ⟨a,b,ha,hb',hab,rfl⟩ := hs
  have hpos : ∀ i : Fin 2, 0 ≤ ![a,b] i := by
    intro i
    fin_cases i
    · exact ha.le
    · exact hb'.le
  have hone : ∑ i : Fin 2, ![a,b] i = 1 := by simpa [Fin.sum_univ_two] using hab
  have hmem : ∀ i : Fin 2, ![v,w] i ∈ B := by
    intro i
    fin_cases i
    · exact hv
    · exact hw
  have hl := illuminates_convexComb hb.convex (w := ![a,b]) (z := ![v,w])
    hpos hone hmem (i₀ := (0 : Fin 2)) ha hu
  simpa [Fin.sum_univ_two] using hl

theorem projected_pair [NeZero n] (h : FiniteProjection P K B)
    {x y : Euc (n+2)} (hx : P x ∈ vertSet B) (hxy : AreCompatible K x y) :
    AreCompatible B (P x) (P y) := by
  obtain ⟨u,hu,hu'⟩ := hxy
  let Q : Euc (n+2) →L[ℝ] Euc n := ⟨P,P.continuous_of_finiteDimensional⟩
  have ho : IsOpenMap P := Q.isOpenMap h.1
  have hsub : P '' interior K ⊆ interior B := by
    rw [← h.2.2.1]
    exact interior_maximal (Set.image_mono interior_subset) (ho _ isOpen_interior)
  have hl (z) (hz : Illuminates K u z) : ∃ t : ℝ, 0 < t ∧ P z + t • P u ∈ interior B := by
    obtain ⟨_,t,ht,hz⟩ := hz
    exact ⟨t,ht,by simpa using hsub (Set.mem_image_of_mem P hz)⟩
  have hne : P u ≠ 0 := by
    intro he
    obtain ⟨t,_,ht⟩ := hl x hu
    simp only [he,smul_zero,add_zero] at ht
    have hfr := (projection_body h).1.extremePoints_subset_frontier hx
    rw [(projection_body h).1.frontier_eq_sdiff] at hfr
    exact hfr.2 ht
  exact ⟨P u,⟨hne,hl x hu⟩,hne,hl y hu'⟩

theorem line_three (h : FiniteProjection P K B)
    (hp : p ∈ sites P K 2) (hv : v ∈ sites P K 2) (hw : w ∈ sites P K 2)
    (hne : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w)
    (hs : p ∈ openSegment ℝ v w) (hc : AreCompatible B v w) :
    SiteCover P K {p,v,w} 7 := by
  obtain ⟨u,hv',hw'⟩ := hc
  obtain ⟨hb,hsub⟩ := projection_body h
  have hp' := segment_inward hb (hsub hv.1) (hsub hw.1) hs hv'
  have hl := full_group h {p,v,w} (by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption)
    (Finset.insert_nonempty _ _) ⟨u,by simp [hp',hv',hw']⟩
  have ht : ({p,v,w} : Finset (Euc n)).card = 3 := by simp [hne,hpv,hpw]
  rw [ht,planar_value _ (by decide)] at hl
  simpa [planarValue] using hl

end ParallelPlanes
