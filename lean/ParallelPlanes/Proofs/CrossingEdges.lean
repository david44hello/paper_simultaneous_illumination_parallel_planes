-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ToArms

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

variable {x' y' c' d' : Plane}

theorem crossing_edges (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hp : 0 < j (d-c)) (hq : 0 < g (d'-c')) : CrossCharts A M W := by
  let s := (j (d-c))⁻¹
  let t := (g (d'-c'))⁻¹
  have hs : 0 < s := inv_pos.mpr hp
  have ht : 0 < t := inv_pos.mpr hq
  have hg : g (d-c) = 0 := neg_eq_zero.mp ha.second.ker
  have hj : j (d'-c') = 0 := neg_eq_zero.mp hw.second.ker
  obtain ⟨L,hL⟩ := make_chart (s • j) (t • g) (d-c) (d'-c')
    (inv_mul_cancel₀ hp.ne') (by simp [hg]) (by simp [hj]) (inv_mul_cancel₀ hq.ne')
  let o := L.symm ((L c').1,(L c).2)
  have ho : L o = ((L c').1,(L c).2) := L.apply_symm_apply _
  let e := chartAt L x
  let f := chartAt L o
  let i := chartAt L x'
  have he (z : Plane) : chartAt L z z = (0,0) := by simp [chart_val]; rfl
  have hf : f c = ((L c).1-(L c').1,0) := by
    rw [show f = chartAt L o from rfl,chart_val,map_sub,ho]
    ext <;> simp
  have hf' : chartSwap f c' = ((L c').2-(L c).2,0) := by
    change (chartAt L o c').swap = _
    rw [chart_val,map_sub,ho]
    ext <;> simp
  have hd : e.linear (d-c) = (1,0) := by
    change L (d-c) = _
    rw [hL]
    exact Prod.ext (inv_mul_cancel₀ hp.ne') (by change t * g (d-c) = 0; rw [hg,mul_zero])
  have hd' : (chartSwap i).linear (d'-c') = (1,0) := by
    change (L (d'-c')).swap = _
    rw [hL]
    exact Prod.ext (inv_mul_cancel₀ hq.ne') (by change s * j (d'-c') = 0; rw [hj,mul_zero])
  obtain ⟨X,hX,hC⟩ := level_chart hh.left.wide ha (he x) hf rfl hd
    ⟨t,ht,fun z => by change (L z).2 = _; rw [hL]; rfl⟩
  have hi : chartSwap i x' = (0,0) := by
    change (chartAt L x' x').swap = _
    rw [he]
    rfl
  obtain ⟨Y,hY,hD⟩ := level_chart hh.right.wide hw hi hf' rfl hd'
    ⟨s,hs,fun z => by change (L z).1 = _; rw [hL]; rfl⟩
  exact chart_join hh hX hY hC hD rfl

theorem nonparallel_charts (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hp : j (d-c) ≠ 0) : CrossCharts A M W := by
  have hq : g (d'-c') ≠ 0 := by
    intro h
    obtain ⟨s,hs⟩ := ha.second.span (u := d'-c') (by simp [h])
    have hn : s ≠ 0 := by
      intro he
      exact hw.second.neq (by rw [← hs,he,zero_smul])
    have hj : j (d'-c') = 0 := neg_eq_zero.mp hw.second.ker
    rw [← hs,map_smul,smul_eq_mul] at hj
    exact mul_ne_zero hn hp hj
  obtain ⟨_,_,_,_,ha',hp'⟩ := ha.orient hp
  obtain ⟨_,_,_,_,hw',hq'⟩ := hw.orient hq
  exact crossing_edges hh ha' hw' hp' hq'

theorem nonparallel_edges (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hp : j (d-c) ≠ 0) : TwoLists A M W := by
  obtain ⟨e,f,i,hef,hei,d,u,_,_,hd,hu,hM⟩ := nonparallel_charts hh ha hw hp
  exact two_transfer e f i hef hei (four_tilted_rays hd hu hM)

end ParallelPlanes
