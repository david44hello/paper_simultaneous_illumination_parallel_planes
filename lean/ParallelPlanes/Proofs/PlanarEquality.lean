-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ArcTrace
public import ParallelPlanes.Proofs.Captured
public import ParallelPlanes.Proofs.ArcCount
public import ParallelPlanes.Proofs.PerturbAxis
public import ParallelPlanes.Proofs.ExtremalSites
public import ParallelPlanes.Proofs.CompactPack
public import ParallelPlanes.Proofs.PackTuple

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t}

theorem packing_criterion (ht : 1 ≤ t) (hc : Bodies C) {k : ℕ} (hk : t+2 ≤ k) :
    k < simultaneous C ↔ k < packing C := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := compact_pack hc (k+1) (trace_packing ht hc hk h)
    exact packing_tuple hc _ f hf
  · exact fun h => h.trans_le (packing_bound hc).1

/-- Any finite set containing all the simultaneous exposed maxima generates
each body. Separate a point outside the hull and perturb the functional. -/
theorem distinguished_extremes (hc : Bodies C) (hf : (Distinguished C).Finite)
    (j : Fin t) (z : Plane) (hz : z ∈ (C j).extremePoints ℝ) :
    ∃ x ∈ Distinguished C, x.val = (j,z) := by
  let S := {w : Plane | ∃ x ∈ Distinguished C, x.val = (j,w)}
  have hs : S.Finite := (hf.image (fun x => x.val.2)).subset (by
    rintro w ⟨x,hx,he⟩
    exact ⟨x,hx,congrArg Prod.snd he⟩)
  have hsub : S ⊆ C j := by
    rintro w ⟨x,hx,he⟩
    have hb := x.property
    rw [he] at hb
    exact (hc j).frontier_subset hb
  have heq : C j = convexHull ℝ S := by
    refine Set.Subset.antisymm ?_ (convexHull_min hsub (hc j).convex)
    intro w hw
    by_contra hnot
    obtain ⟨f,r,hr,hw'⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S) (hs.isCompact_convexHull ℝ).isClosed hnot
    obtain ⟨g,a,b,hhi,hg,hmax⟩ := perturb_axis hc j w hw f.toLinearMap r hw'
    obtain ⟨u,v,hfin,hcard,hmiss⟩ := missed_extrema hc g a b hg hmax
    obtain ⟨x,hx,hx'⟩ := hmiss j
    have ham : a j ∈ S := ⟨x,⟨u,v,hfin,hcard,hx⟩,hx'⟩
    exact (hr (a j) (subset_convexHull ℝ S ham)).not_ge hhi.le
  rw [heq] at hz
  exact extremePoints_convexHull_subset hz

/-- Equality in the two-extra-light bound forces at most 2t+2 extreme
points counted across the bodies, with multiplicity across different indices. -/
theorem equality_vertices (ht : 1 ≤ t) (hc : Bodies C) (hu : simultaneous C = 2*t+2) :
    (∀ i, ((C i).extremePoints ℝ).Finite) ∧
      (∑ i, ((C i).extremePoints ℝ).ncard) ≤ 2*t+2 := by
  have hdist : (Distinguished C).Finite ∧ (Distinguished C).ncard ≤ 2*t+2 := by
    apply distinguished_bound
    intro D
    obtain ⟨S,hs,hd⟩ := trace_packing ht hc (k := 2*t+1) (by omega) (by omega) D
    exact ⟨S,hs,capture_misses D S hs hd⟩
  obtain ⟨hf,hle⟩ := count_extremes _ hdist.1 (distinguished_extremes hc hdist.1)
  exact ⟨hf,hle.trans hdist.2⟩

end ParallelPlanes
