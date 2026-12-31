-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParallelMiddle

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

variable {x' y' c' d' : Plane}

def UnitRange (D : Set Z) := ∀ z ∈ D, 0 ≤ z.1 ∧ z.1 ≤ 1

theorem orient_parallel (hw : Aligned W M x' y' c' d' j)
    (hg : ∀ z, (L z).2 = g z) {t : ℝ} (ht : t ≠ 0) (hj : ∀ z, j z = t * g z) :
    ∃ p q c d, Aligned W M p q c d j ∧ 0 < (L (q-p)).1 := by
  have h0 : (L (y'-x')).1 ≠ 0 := by
    intro he
    have hv : (L (y'-x')).2 = 0 := by
      rw [hg]
      exact (mul_eq_zero.mp ((hj _).symm.trans hw.first.ker)).resolve_left ht
    exact hw.first.neq (L.injective (by rw [map_zero]; exact Prod.ext he hv))
  rcases lt_or_gt_of_ne h0 with h|h
  · refine ⟨_,_,_,_,hw.rev,?_⟩
    rw [← neg_sub y' x',map_neg,Prod.fst_neg]
    exact neg_pos.mpr h
  · exact ⟨_,_,_,_,hw,h⟩

theorem parallel_charts_extra {N : Set Plane} (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hp : j (d-c) = 0)
    (hs : ∃ f : Plane →ₗ[ℝ] ℝ, f x < f y ∧ ChordBound A f (f y-f x) ∧
      ChordBound M f (f y-f x) ∧ ChordBound W f (f y-f x) ∧ ChordBound N f (f y-f x)) :
    ∃ e f i, LevelChart A M e f 1 0 ∧ LevelChart W M i f 1 0 ∧
      UnitRange (e '' A) ∧ UnitRange (f '' M) ∧ UnitRange (i '' W) ∧
      (∀ z ∈ N, ∀ w ∈ N, (f.linear (z-w)).1 ≤ 1) := by
  obtain ⟨L,hL,hg,hA,hM,hW,hN⟩ := width_chart ha.first hs
  obtain ⟨t,ht,hj⟩ := parallel_form ha hw.first.nz hp hg
  obtain ⟨p,q,u,v,hw',hpos⟩ := orient_parallel hw hg ht hj
  have hL' := horizontal_edge ha.first hL hg hw'.first ht hj
    (hW q hw'.first.anti.2.1 p hw'.first.anti.1) hpos hh.right.wide
  obtain ⟨o,ho,T,hl,hr⟩ := middle_span hh ha hw' hL hL'
  have hb := chart_range hM hl hr
  obtain ⟨hc,hd⟩ := along_full ha hL hb hl hr
  obtain ⟨hu,hv⟩ := along_full hw' hL' hb hl hr
  rw [ho] at hc hd
  obtain ⟨ht',hu'⟩ := same_side hh ha hw' hg ht hj hb hc hd hu hv
  rw [hu'] at hu hv
  have hx : chartAt L x x = (0,0) := by rw [chart_val,sub_self,map_zero]; rfl
  have hy : chartAt L x y = (1,0) := by rw [chart_val,hL]
  have hpp : chartAt L p p = (0,0) := by rw [chart_val,sub_self,map_zero]; rfl
  have hqq : chartAt L p q = (1,0) := by rw [chart_val,hL']
  refine ⟨chartAt L x,chartAt L o,chartAt L p,
    ⟨rfl,x,y,c,d,g,ha,hx,hy,hc,by simpa using hd,1,one_pos,?_⟩,
    ⟨rfl,p,q,u,v,j,hw',hpp,hqq,hu,by simpa using hv,t⁻¹,inv_pos.mpr ht',?_⟩,
    chart_range hA ⟨x,ha.first.anti.1,hx⟩ ⟨y,ha.first.anti.2.1,hy⟩,hb,
    chart_range hW ⟨p,hw'.first.anti.1,hpp⟩ ⟨q,hw'.first.anti.2.1,hqq⟩,hN⟩
  · intro z
    rw [one_mul]
    exact hg z
  · intro z
    rw [hj,inv_mul_cancel_left₀ ht]
    exact hg z

theorem parallel_charts (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hp : j (d-c) = 0) :
    ∃ e f i, LevelChart A M e f 1 0 ∧ LevelChart W M i f 1 0 ∧
      UnitRange (e '' A) ∧ UnitRange (f '' M) ∧ UnitRange (i '' W) := by
  obtain ⟨m,hm,hA,hM,hW⟩ := hh.left.wide x y g ha.first
  obtain ⟨e,f,i,hc,hc',he,hf,hi,_⟩ := parallel_charts_extra (N := M) hh ha hw hp
    ⟨m,hm,hA,hM,hW,hM⟩
  exact ⟨e,f,i,hc,hc',he,hf,hi⟩

end ParallelPlanes
