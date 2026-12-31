-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AlignChart
public import ParallelPlanes.Proofs.RectangleBox
public import ParallelPlanes.Proofs.ChooseCap
public import ParallelPlanes.Proofs.ChartWidth

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

/-- A pair of sections in charts with a common linear part.
The selected faces map to horizontal intervals. -/
structure LevelChart (A M : Set Plane) (e f : Plane ≃ᵃ[ℝ] Z) (X a : ℝ) : Prop where
  eq : e.linear = f.linear
  data : ∃ x y c d g, Aligned A M x y c d g ∧
    e x = (0,0) ∧ e y = (X,0) ∧ f c = (a,0) ∧ f d = (a+1,0) ∧
    ∃ t : ℝ, 0 < t ∧ ∀ z, (e.linear z).2 = t * g z

theorem level_chart (hw : Dominant A M W) (ha : Aligned A M x y c d g)
    (he : e x = (0,0)) (hf : f c = (a,0)) (hef : e.linear = f.linear)
    (hd : e.linear (d-c) = (1,0))
    (hs : ∃ t : ℝ, 0 < t ∧ ∀ z, (e.linear z).2 = t * g z) :
    ∃ X, 1 ≤ X ∧ LevelChart A M e f X a := by
  obtain ⟨t,ht,hm⟩ := ha.parallel
  have hl := dominant_scale hw ha.first ha.second.anti.1 ha.second.anti.2.1 hm
  refine ⟨t⁻¹,(one_le_inv₀ ht).mpr hl,hef,x,y,c,d,g,ha,he,?_,hf,?_,hs⟩
  · rw [← hm,map_smul,chart_diff,he,show ((0,0) : Z) = 0 from rfl,sub_zero] at hd
    have hh := congrArg (fun u : Z => t⁻¹ • u) hd
    simp only [inv_smul_smul₀ ht.ne'] at hh
    rw [hh]
    ext <;> simp
  · rw [hef,chart_diff,hf,sub_eq_iff_eq_add] at hd
    rw [hd]
    ext <;> simp [add_comm]

theorem LevelChart.sides (hc : LevelChart A M e f X a) :
    (∀ z ∈ e '' A, z.2 ≤ 0) ∧ (∀ z ∈ f '' M, 0 ≤ z.2) := by
  obtain ⟨x,y,c,d,g,ha,hx,_,hc',_,t,ht,hs⟩ := hc.data
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    have hh := hs (z-x)
    rw [chart_diff,hx,map_sub] at hh
    simp only [Prod.snd_sub,sub_zero] at hh
    rw [hh]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (ha.first.top z hz))
  · rintro _ ⟨z,hz,rfl⟩
    have hh := hs (z-c)
    rw [hc.eq,chart_diff,hc',map_sub] at hh
    simp only [Prod.snd_sub,sub_zero] at hh
    rw [hh]
    exact mul_nonneg ht.le (sub_nonneg.mpr (neg_le_neg_iff.mp (ha.second.top z hz)))

theorem LevelChart.cap (hc : LevelChart A M e f X a) (hX : 1 ≤ X)
    (hA : IsConvexBody A) (hn : ¬ IsParallelotope A) :
    ∃ h l r, Cap (e '' A) X h l r := by
  obtain ⟨x,y,c,d,g,ha,hx,hy,_⟩ := hc.data
  refine choose_cap ⟨hA.affine_image e,hX,hx ▸ mem_image_of_mem e ha.first.anti.1,
    hy ▸ mem_image_of_mem e ha.first.anti.2.1,hc.sides.1,?_,fun hr => hn (rectangle_box hA e hr)⟩
  simpa using chart_width ha.first.anti e (x := 0) (X := X) (by linarith) hx (by simpa using hy)

theorem LevelChart.mid (hc : LevelChart A M e f X a) :
    (a,0) ∈ f '' M ∧ (a+1,0) ∈ f '' M ∧
      ∃ s : ℝ, ∀ z ∈ f '' M, a ≤ z.1+s*z.2 ∧ z.1+s*z.2 ≤ a+1 := by
  obtain ⟨x,y,c,d,g,ha,_,_,hl,hr,_⟩ := hc.data
  exact ⟨⟨c,ha.second.anti.1,hl⟩,⟨d,ha.second.anti.2.1,hr⟩,
    chart_width ha.second.anti f one_pos hl hr⟩

end ParallelPlanes
