-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParallelBasis
public import ParallelPlanes.Proofs.ToArms
public import ParallelPlanes.Proofs.ChordFull

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

variable {x' y' c' d' : Plane} {T t : ℝ}

theorem middle_span (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hu : L (y-x) = (1,0)) (hv : L (y'-x') = (1,0)) :
    ∃ o : Plane, (chartAt L o c).2 = 0 ∧ ∃ T : ℝ,
      (0,T) ∈ chartAt L o '' M ∧ (1,T) ∈ chartAt L o '' M := by
  obtain ⟨s,t,_,_,hs,hm⟩ := hh.mix
  let p := s • x + t • x'
  let q := s • y + t • y'
  let o := L.symm ((L p).1,(L c).2)
  have ho : L o = ((L p).1,(L c).2) := L.apply_symm_apply _
  have he : L q - L p = (1,0) := by
    rw [← map_sub,show q-p = s • (y-x) + t • (y'-x') by unfold q p; module,
      map_add,map_smul,map_smul,hu,hv,← add_smul,hs,one_smul]
  refine ⟨o,?_,(L p).2 - (L c).2,⟨p,hm x ha.first.anti.1 x' hw.first.anti.1,?_⟩,
    ⟨q,hm y ha.first.anti.2.1 y' hw.first.anti.2.1,?_⟩⟩
  · simp [chart_val,ho]
  · rw [chart_val,map_sub,ho]
    ext <;> simp
  · rw [chart_val,map_sub,ho,sub_eq_iff_eq_add.mp he]
    ext <;> simp

theorem along_full (ha : Aligned A M x y c d g) (hu : L (y-x) = (1,0))
    (hb : ∀ z ∈ chartAt L o '' M, 0 ≤ z.1 ∧ z.1 ≤ 1)
    (hl : (0,T) ∈ chartAt L o '' M) (hr : (1,T) ∈ chartAt L o '' M) :
    chartAt L o c = (0,(chartAt L o c).2) ∧ chartAt L o d = (1,(chartAt L o c).2) := by
  obtain ⟨s,hs,he⟩ := ha.parallel
  have hh : chartAt L o d - chartAt L o c = (s,0) := by
    rw [← chart_diff,← he]
    change L (s • (y-x)) = _
    rw [map_smul,hu]
    ext <;> simp
  have hy : (chartAt L o d).2 = (chartAt L o c).2 := sub_eq_zero.mp (congrArg Prod.snd hh)
  have hx : (chartAt L o c).1 < (chartAt L o d).1 :=
    sub_pos.mp (show 0 < (chartAt L o d).1 - (chartAt L o c).1 by
      rw [show (chartAt L o d).1 - (chartAt L o c).1 = s from congrArg Prod.fst hh]
      exact hs)
  obtain ⟨h1,h2⟩ := chord_full ha.second.anti _ hb hl hr hy hx
  exact ⟨Prod.ext h1 rfl,Prod.ext h2 hy⟩

theorem thick_above {D : Set Z} (hb : IsConvexBody D) (hh : ∀ z ∈ D, 0 ≤ z.2) :
    ∃ z ∈ D, 0 < z.2 := by
  obtain ⟨z,hz⟩ := hb.interior_nonempty
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  refine ⟨(z.1,z.2+ε/2),he ?_,by dsimp; linarith [hh _ (interior_subset hz)]⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  constructor
  · simpa using hε
  · rw [Real.dist_eq]
    dsimp
    rw [abs_lt]
    constructor <;> linarith

theorem same_side (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hg : ∀ z, (L z).2 = g z) (ht : t ≠ 0) (hj : ∀ z, j z = t * g z)
    (hb : ∀ z ∈ chartAt L o '' M, 0 ≤ z.1 ∧ z.1 ≤ 1)
    (h0 : chartAt L o c = (0,0)) (h1 : chartAt L o d = (1,0))
    (hl : chartAt L o c' = (0,T)) (hr : chartAt L o d' = (1,T)) :
    0 < t ∧ T = 0 := by
  let f := chartAt L o
  have hy (z w : Plane) : (f z).2 - (f w).2 = g z - g w := by
    change (f z - f w).2 = _
    rw [← chart_diff]
    exact (hg _).trans (map_sub _ _ _)
  have hn : ∀ z ∈ f '' M, 0 ≤ z.2 := by
    rintro _ ⟨z,hz,rfl⟩
    have h := hy z c
    change f c = _ at h0
    rw [h0] at h
    dsimp at h
    have hh : g c ≤ g z := neg_le_neg_iff.mp (ha.second.top _ hz)
    linarith
  have h2 : (0,T) ∈ f '' M := ⟨c',hw.second.anti.1,hl⟩
  have h3 : (1,T) ∈ f '' M := ⟨d',hw.second.anti.2.1,hr⟩
  have h4 : (0,0) ∈ f '' M := ⟨c,ha.second.anti.1,h0⟩
  have h5 : (1,0) ∈ f '' M := ⟨d,ha.second.anti.2.1,h1⟩
  have hm : ∀ z ∈ f '' M, t*T ≤ t*z.2 := by
    rintro _ ⟨z,hz,rfl⟩
    have h := hy z c'
    change f c' = _ at hl
    rw [hl] at h
    dsimp at h
    have h' : j c' ≤ j z := neg_le_neg_iff.mp (hw.second.top _ hz)
    rw [hj,hj] at h'
    linarith [congrArg (fun v => t*v) h]
  rcases lt_or_gt_of_ne ht with hneg|hpos
  · have hle (z) (hz : z ∈ f '' M) : z.2 ≤ T :=
      by nlinarith [hm z hz]
    obtain ⟨z,hz,hz'⟩ := thick_above (hh.body.affine_image f) hn
    exact (hh.nonbox (rectangle_box hh.body f (rectangle_xy one_pos (hz'.trans_le (hle z hz))
      (fun z hz => ⟨(hb z hz).1,(hb z hz).2,hn z hz,hle z hz⟩) h4 h5 h2 h3))).elim
  · exact ⟨hpos,(le_of_mul_le_mul_left (hm _ h4) hpos).antisymm (hn _ h2)⟩

end ParallelPlanes
