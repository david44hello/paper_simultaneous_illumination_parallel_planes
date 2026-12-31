-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.PairedCaps
public import ParallelPlanes.Proofs.AxialSeven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

private theorem far_sign (hm : Axial M 0) (hz : ∃ z ∈ M, 1 < z.1 + z.2)
    {s t : ℝ} (hf : s ≠ 0 ∨ t ≠ 0)
    (hmin : ∀ z ∈ M, s ≤ s*z.1+t*z.2) : s ≤ 0 ∧ s < t := by
  have hs : s ≤ 0 := by simpa using hmin _ hm.left
  have ht : s ≤ t := by simpa using hmin _ hm.high
  refine ⟨hs,ht.lt_of_ne ?_⟩
  rintro rfl
  have hs' : s < 0 := hs.lt_of_ne (by tauto)
  obtain ⟨z,hz,hh⟩ := hz
  exact (hmin z hz).not_gt (by nlinarith)

private theorem near_strict (hm : Axial M 0) (ha : Cap A X h l r)
    (hc : ThirdCorner A M 0 X h l) (hh : h ≤ 1) (hz : ∃ z ∈ M, 1 < z.1 + z.2) :
    h < l := by
  have hp := ha.height
  have hX := ha.wide
  rcases hc with ⟨⟨s,t,hst,hA,hM⟩,⟨u,v,huv,hA',hM'⟩⟩|⟨⟨s,t,hst,hA,hM⟩,_⟩
  · have hs : 0 ≤ s := by simpa using hM _ hm.right
    have ht : 0 ≤ t := by simpa using hM _ hm.high
    have hl : X ≤ l := by
      by_contra! hlt
      have hu := hA _ ha.endPt
      simp only [mul_zero,add_zero,mul_neg] at hu
      rcases hst with hs'|ht'
      · nlinarith [mul_pos (lt_of_le_of_ne hs hs'.symm) (sub_pos.mpr hlt)]
      · nlinarith [mul_pos (lt_of_le_of_ne ht ht'.symm) hp]
    obtain ⟨hu,hv⟩ := far_sign hm hz huv (by simpa using hM')
    have h0 := hA' _ ha.origin
    simp only [mul_zero,add_zero,mul_neg] at h0
    exfalso
    nlinarith [mul_pos (sub_pos.mpr hv) hp, mul_nonpos_of_nonpos_of_nonneg hu
      (show 0 ≤ l-h by linarith)]
  · have hz' : ∃ z ∈ Prod.swap '' M, 1 < z.1+z.2 := by
      obtain ⟨z,hz,h⟩ := hz
      exact ⟨_,Set.mem_image_of_mem _ hz,show 1 < z.2+z.1 by linarith⟩
    have hm' : ∀ z ∈ Prod.swap '' M, t ≤ t*z.1+s*z.2 := by
      rintro _ ⟨z,hz,rfl⟩
      simpa [add_comm] using hM z hz
    obtain ⟨ht,hs⟩ := far_sign hm.swap hz' hst.symm hm'
    have hs' : s ≤ 0 := by
      have h := hA _ ha.endPt
      simp at h
      exact nonpos_of_mul_nonpos_left h (by linarith)
    have h0 := hA _ ha.start
    simp only [mul_zero,add_zero,mul_neg] at h0
    by_contra! hle
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hs' (sub_nonpos.mpr hle),
      mul_pos (sub_pos.mpr hs) hp]

private theorem offset_strict (hm : Axial M a) (ha : Cap A X h l r)
    (hc : ThirdCorner A M a X h l) (hpos : 0 < a) (he : X = 1)
    (hl : h ≤ l) (hd : l = h → a+1 ≤ h) : h < l := by
  refine hl.lt_of_ne ?_
  intro heq
  have hbig := hd heq.symm
  subst X
  subst l
  rcases hc with ⟨⟨s,t,hst,hA,hM⟩,_⟩|⟨_,⟨s,t,hst,hA,hM⟩⟩
  · have hs := hM _ hm.right
    have ht := hM _ hm.low
    have h1 := hA _ ha.endPt
    simp only [mul_zero,zero_add,add_zero,mul_one,mul_neg] at hs ht h1
    have hst' : s ≤ t := by nlinarith
    have hs' : 0 ≤ s := by linarith
    have h0 : 0 < h := ha.height
    have he : s = 0 := by nlinarith
    have he' : t = 0 := by nlinarith
    exact hst.elim (· he) (· he')
  · have ht := hM _ hm.low
    have hs := hM _ hm.right
    have h1 := hA _ ha.start
    simp only [mul_zero,zero_add,add_zero,mul_one,mul_neg] at hs ht h1
    have ht' : t ≤ 0 := by linarith
    have hst' : t ≤ s := by nlinarith
    have hhh : 0 ≤ h-1 := by linarith
    have he : t = s := by nlinarith [mul_nonneg (sub_nonneg.mpr hst') hhh]
    have he' : s = 0 := by rw [he] at h1; linarith
    exact hst.elim (· he') (· (he.trans he'))

theorem strict_height (hm : Axial M a) (he : EndShape A M a X h l r) : h < l := by
  obtain ⟨ha,hc,⟨rfl,hh,hz⟩|⟨hp,hX,hl,hd⟩⟩ := he
  · exact near_strict hm ha hc hh hz
  · exact offset_strict hm ha hc hp hX hl hd

theorem caps_seven {Y k m s : ℝ} (hm : Axial M a)
    (ha : EndShape A M a X h l r)
    (hw : EndShape (Prod.swap '' W) (Prod.swap '' M) a Y k m s) :
    TwoLists A M W :=
  axial_seven hm ha.1 hw.1 (strict_height hm ha) (strict_height hm.swap hw)

end ParallelPlanes
