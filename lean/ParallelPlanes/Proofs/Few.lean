-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.PlanarCross
public import HadwigerNoTriple.Antipodal2

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- The finite-boundary-set result is formulated in coordinates with the sup norm.
Transport its directions back through the coordinate equivalence. -/
private theorem coordinate_bound {n : ℕ} (hn : 3 ≤ n) {B : Set (Euc n)}
    (hB : IsConvexBody B) (hnp : ¬ IsParallelotope B)
    (X : Finset (Euc n)) (hx : (X : Set (Euc n)) ⊆ frontier B)
    (hc : X.card ≤ 2^n + 2) : minLights B X ≤ 2^n - 1 := by
  haveI : NeZero n := ⟨by omega⟩
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let A := e.toAffineEquiv
  have hi : interior (e '' B) = e '' interior B :=
    ((affineEquivHomeo A).image_interior B).symm
  have hf : frontier (e '' B) = e '' frontier B :=
    ((affineEquivHomeo A).image_frontier B).symm
  have hb : IsConvexBody (e '' B) := hB.affine_image A
  have hnp' : ¬ HadwigerNoTriple.IsParallelotope (e '' B) := by
    rintro ⟨f,hf'⟩
    apply hnp
    refine ⟨(A.trans f).trans A.symm, ?_⟩
    have hcube : A '' unitCube n = HadwigerNoTriple.unitCube n := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hy
        exact ⟨e.symm x, hy, e.apply_symm_apply x⟩
    change (A.symm ∘ (f ∘ A)) '' unitCube n = B
    rw [Set.image_comp, Set.image_comp, hcube, hf']
    exact A.symm_image_image B
  let Y := X.image e
  have hy : (Y : Set (Fin n → ℝ)) ⊆ frontier (e '' B) := by
    rw [hf, show (Y : Set (Fin n → ℝ)) = e '' (X : Set (Euc n)) from Finset.coe_image]
    exact Set.image_mono hx
  have hcount : minLights (e '' B) Y ≤ 2^n - 1 :=
    HadwigerNoTriple.Antipodal2.corollary_1_4_proof hn hb hnp' (X := Y)
      hy (Finset.card_image_le.trans hc)
  obtain ⟨U,hu,hl⟩ := exists_minLights_attained hb (hy.trans hb.frontier_subset)
  have hli : IlluminatesSet B (U.image e.symm) X := by
    intro x hxx
    obtain ⟨u,hu',h0,s,hs,hmem⟩ := hl (e x) (Finset.mem_image_of_mem e hxx)
    refine ⟨e.symm u, Finset.mem_image_of_mem _ hu', fun h => h0 (e.symm.map_eq_zero_iff.mp h),
      s, hs, ?_⟩
    rw [hi] at hmem
    exact e.injective.mem_set_image.mp (by simpa only [map_add, map_smul, e.apply_symm_apply] using hmem :
      e (x + s • e.symm u) ∈ e '' interior B)
  exact (minLights_le_of_illuminatesSet hli).trans (Finset.card_image_le.trans (hu.le.trans hcount))

/-- Theorem 1.4(a). The planar case follows from Levi. In higher dimension
apply the finite boundary estimate to the extreme points. -/
theorem polytope_few_vertices {n : ℕ} (hn : 2 ≤ n) {B : Set (Euc n)}
    (hB : IsConvexBody B) (hp : IsPolytope B) (hnp : ¬ IsParallelotope B)
    (hc : (vertSet B).ncard ≤ 2^n + 2) : illuminationNumber B ≤ 2^n - 1 := by
  rcases hn.eq_or_lt with rfl | hn'
  · obtain ⟨hu,he,_⟩ := levi_planar_illumination hB
    have hne := mt he.mp hnp
    norm_num
    omega
  haveI : NeZero n := ⟨by omega⟩
  have hf : (vertSet B).Finite := hp.extremePoints_finite
  have hs : (↑hf.toFinset : Set (Euc n)) = B.extremePoints ℝ := hf.coe_toFinset
  have hc' : hf.toFinset.card ≤ 2^n + 2 := by
    rw [← Set.ncard_coe_finset, hf.coe_toFinset]
    exact hc
  have hbound := coordinate_bound hn' hB hnp hf.toFinset
    (by rw [hs]; exact hB.extremePoints_subset_frontier) hc'
  rw [hs] at hbound
  obtain ⟨U,hu,hl⟩ := exists_minLights_attained hB (hB.extremePoints_subset_frontier.trans hB.frontier_subset)
  exact (illuminationNumber_le_of_illuminates_extremePoints hB hl).trans (hu.le.trans hbound)

end ParallelPlanes
