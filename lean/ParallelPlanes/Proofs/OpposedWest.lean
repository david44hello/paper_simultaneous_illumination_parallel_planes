-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.WestStrict
public import ParallelPlanes.Proofs.AdjacentSouth
public import ParallelPlanes.Proofs.MirrorSides

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z} {t q : ℝ}

theorem ready_scale {d z : Z} (h : Ready F z d) {r : ℝ} (hr : 0 < r) :
    Ready F z (r • d) := by
  obtain ⟨hd,⟨s,hs,hw⟩,ht⟩ := h
  refine ⟨smul_ne_zero hr.ne' hd,⟨s/r,div_pos hs hr,?_⟩,?_⟩
  · rwa [smul_smul,div_mul_cancel₀ _ hr.ne']
  · intro f hf hm he
    rw [map_smul,smul_eq_mul] at he
    exact ht f hf hm ((mul_eq_zero.mp he).resolve_left hr.ne')

private theorem west_tip (h : GridFiber F) (hs : OnlyW F)
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Ready F (0,y) (t,1) := by
  obtain ⟨w,hw,hw'⟩ := grid_west h hs
  have hsw : GridFiber (swapF F) := grid_mirror mirror_swap h
  have hup := south_up_right hsw.convex (show South (swapF F) from hs.1)
    (show w ∈ Icc (0 : ℝ) 1 from ⟨hw.1.le,hw.2.le⟩) (show (w,1) ∈ swapF F from hw')
    hy (one_div_pos.mpr ht.1) (hw.2.le.trans ((le_div_iff₀ ht.1).mpr (by simpa using ht.2.le)))
  have he : t • ((1/t,1) : Z) = (1,t) := by
    ext <;> simp [ht.1.ne']
  have hr := ready_scale hup ht.1
  rw [he] at hr
  exact swap_ready (z := (0,y)) hr

theorem vertical_ready {x y : ℝ} {d : Z} (h : Ready (flipV F) (x,1-y) d) :
    Ready F (x,y) (revV d) := by
  have hm := ready_mirror mirror_v h
  have he : verM ⁻¹' flipV F = F := by ext z; simp [verM,flipV]
  rw [he,show verM (x,1-y) = (x,y) by simp [verM]] at hm
  exact hm

theorem west_extra (h : GridFiber F) (hs : OnlyW F)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    Works F (insert (-1,0) (OpposedRays t q)) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := h.sub hz
  have hv : GridFiber (flipV F) := grid_mirror mirror_v h
  have hs' : OnlyW (flipV F) := only_ver.2.2.1.mpr hs
  rcases hx.eq_or_lt with hx0|hx0
  · subst x
    rcases hy'.eq_or_lt with hy1|hy1
    · subst y
      refine ⟨(q,-1),by simp [OpposedRays],?_⟩
      exact vertical_ready (west_tip hv hs' ⟨by norm_num,by norm_num⟩ hq)
    · exact ⟨(t,1),by simp [OpposedRays],west_tip h hs ⟨hy,hy1⟩ ht⟩
  rcases hy.eq_or_lt with hy0|hy0
  · subst y
    obtain ⟨w,hw,hp⟩ := grid_west h hs
    have hr := west_bottom h hs.1 hw hp ⟨hx0,hx'⟩ (sub_pos.mpr ht.2)
    rw [neg_sub] at hr
    exact ⟨(t-1,1),by simp [OpposedRays],hr⟩
  rcases hy'.eq_or_lt with hy1|hy1
  · subst y
    obtain ⟨w,hw,hp⟩ := grid_west hv hs'
    have hr := west_bottom hv hs'.1 hw hp ⟨hx0,hx'⟩ (sub_pos.mpr hq.2)
    rw [neg_sub] at hr
    refine ⟨(q-1,-1),by simp [OpposedRays],?_⟩
    exact vertical_ready (show Ready (flipV F) (x,1-1) (q-1,1) by simpa using hr)
  · exact ⟨(-1,0),by simp,west_middle hs.1 hx0 ⟨hy0,hy1⟩⟩

end ParallelPlanes
