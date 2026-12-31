-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CommonTilt
public import ParallelPlanes.Proofs.AxialWedge
public import ParallelPlanes.Proofs.CapThrough

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

theorem Axial.swap (hm : Axial M a) : Axial (Prod.swap '' M) a := by
  refine ⟨hm.body.affine_image (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv,
    hm.nonneg,?_,⟨_,hm.low,rfl⟩,⟨_,hm.high,rfl⟩,⟨_,hm.left,rfl⟩,⟨_,hm.right,rfl⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm.limit z hz
    exact ⟨h₃,h₄,h₁,h₂⟩
  · rintro ⟨⟨x,y⟩,hz,he⟩
    simp at he
    exact hm.far (by rwa [he.2,he.1] at hz)

theorem axial_direction (hm : Axial M a) (hc : Cap A X h l r)
    (hs : h < l) : ∃ d : Z, d.1 < 0 ∧ 0 < d.2 ∧ EndRays A d ∧ Illuminates M d (a+1,0) := by
  have hrl : r-X < l := by linarith [hc.deficit]
  obtain ⟨s,hs',hsl⟩ := exists_between (max_lt hs hrl)
  obtain ⟨hhs,hrs⟩ := max_lt_iff.mp hs'
  refine ⟨(-s,h),neg_neg_of_pos (hc.height.trans hhs),hc.height,⟨hc.body,hc.top,hc.origin,⟨X,by linarith [hc.wide],hc.endPt⟩,?_⟩,
    axial_down hm hc.height hhs⟩
  intro z hz hlow
  have hb := (show z.2 ≤ -h from hlow _ hc.start).antisymm (hc.shallow z hz)
  obtain ⟨hl,hr⟩ := hc.span z hz hb
  have ht := cap_through hc hz hb (c := z.1-s) (by linarith) (by linarith)
  rwa [show z.1-s-z.1 = -s by ring] at ht

theorem axial_corners (hm : Axial M a) (hd : Illuminates M d (a+1,0))
    (he : Illuminates (Prod.swap '' M) e (a+1,0)) :
    CrossRays M {d,Prod.swap e,(1,1)} := by
  have he' : Illuminates M (Prod.swap e) (0,a+1) := by
    apply swap_light.mp
    simpa using he
  refine ⟨hm.body,?_⟩
  rintro ⟨x,y⟩ hz
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := hm.limit _ hz
  change 0 ≤ x at hx₁
  change x ≤ a+1 at hx₂
  change 0 ≤ y at hy₁
  change y ≤ a+1 at hy₂
  by_cases hy : 0 < y ∧ y < a+1
  · exact .inr (.inl ⟨_,hm.left,_,hm.high,hy⟩)
  by_cases hx : 0 < x ∧ x < a+1
  · exact .inr (.inr ⟨_,hm.low,_,hm.right,hx⟩)
  have hx' : x=0 ∨ x=a+1 := by grind
  have hy' : y=0 ∨ y=a+1 := by grind
  left
  rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
  · refine ⟨(1,1),by simp,?_⟩
    by_cases hi : (0,0) ∈ interior M
    · exact illuminates_of_mem_interior (by simp) hi
    have hfr : ((0,0) : Z) ∈ frontier M := by
      rw [hm.body.frontier_eq_sdiff]
      exact ⟨hz,hi⟩
    apply (illuminates_iff_forall_outwardNormal_neg hm.body hfr (by simp)).mpr
    intro f hf
    have h₁ := hf.2.2 _ hm.right
    have h₂ := hf.2.2 _ hm.high
    have hpos : 0 < a+1 := by linarith [hm.nonneg]
    have h₀ : f ((0,0) : Z) = 0 := map_zero f
    rw [show ((a+1,0) : Z) = (a+1) • ((1,0) : Z) by simp,
      map_smul,smul_eq_mul,h₀] at h₁
    rw [show ((0,a+1) : Z) = (a+1) • ((0,1) : Z) by simp,
      map_smul,smul_eq_mul,h₀] at h₂
    have hx := nonpos_of_mul_nonpos_right h₁ hpos
    have hy := nonpos_of_mul_nonpos_right h₂ hpos
    rw [show ((1,1) : Z) = ((1,0) : Z) + (0,1) by simp, map_add]
    by_contra! hh
    apply hf.2.1
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [show ((x,y) : Z) = x • ((1,0) : Z) + y • ((0,1) : Z) by simp, map_add,
      map_smul,map_smul,show f (1,0) = 0 by linarith,show f (0,1) = 0 by linarith]
    simp
  · exact ⟨_,by simp,he'⟩
  · exact ⟨_,by simp,hd⟩
  · exact (hm.far hz).elim

theorem axial_seven {Y k m s : ℝ} (hm : Axial M a)
    (ha : Cap A X h l r) (hw : Cap (Prod.swap '' W) Y k m s)
    (hl : h < l) (hm' : k < m) : TwoLists A M W := by
  obtain ⟨d,_,_,hd,h₁⟩ := axial_direction hm ha hl
  obtain ⟨e,_,_,he,h₂⟩ := axial_direction hm.swap hw hm'
  exact four_tilted_rays hd he (axial_corners hm h₁ h₂)

end ParallelPlanes
