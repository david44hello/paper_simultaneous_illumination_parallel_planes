-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OpposedWest
public import ParallelPlanes.Proofs.SouthFour
public import ParallelPlanes.Proofs.AdjacentFive

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A : Finset (Set Z)} {F : Set Z} {t q : ℝ}

private theorem v_rays (t q : ℝ) :
    (OpposedRays q t).image revV = OpposedRays t q := by
  ext z
  simp only [OpposedRays,Finset.image_insert,Finset.image_singleton,
    Finset.mem_insert,Finset.mem_singleton,revV,neg_neg]
  tauto

private theorem h_rays (t q : ℝ) :
    (OpposedRays (1-t) (1-q)).image revH = OpposedRays t q := by
  ext z
  simp only [OpposedRays,Finset.image_insert,Finset.image_singleton,
    Finset.mem_insert,Finset.mem_singleton,revH,neg_sub,
    show 1-(1-t) = t by ring,show 1-(1-q) = q by ring]
  tauto

private theorem south_of_both (hg : GridFiber F) (hw : West F) (he : East F) : South F := by
  intro x hx
  have hh := hg.convex (hw 0 ⟨le_rfl,zero_le_one⟩) (he 0 ⟨le_rfl,zero_le_one⟩)
    (sub_nonneg.mpr hx.2) hx.1 (show 1-x+x = 1 by ring)
  simpa [Prod.smul_mk,Prod.mk_add_mk] using hh

private theorem extra_ray (h : GridFiber F) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) : ∃ v, Works F (insert v (OpposedRays t q)) := by
  by_cases hs : South F
  · exact south_extra h hs ht hq
  by_cases hn : North F
  · have hv : GridFiber (flipV F) := grid_mirror mirror_v h
    have hv' : South (flipV F) := fun x hx => by simpa [flipV] using hn x hx
    obtain ⟨v,hw⟩ := south_extra hv hv' hq ht
    have hl := works_mirror (F := F) mirror_v hw
    rw [Finset.image_insert,v_rays] at hl
    exact ⟨_,hl⟩
  by_cases hw : West F
  · have hW : OnlyW F := ⟨hw,fun he => hs (south_of_both h hw he),hs,hn⟩
    exact ⟨_,west_extra h hW ht hq⟩
  have he : East F := (((grid_sides h).resolve_left hs).resolve_left hn).resolve_left hw
  have hE : OnlyE F := ⟨he,hw,hs,hn⟩
  have hi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 1-x ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr hx.2,by linarith [hx.1]⟩
  have hl := works_mirror (F := F) mirror_h
    (west_extra (grid_mirror mirror_h h) (only_hor.2.2.1.mpr hE) (hi ht) (hi hq))
  rw [Finset.image_insert,h_rays] at hl
  exact ⟨_,hl⟩

theorem opposed_five (h : ∀ F ∈ A, GridFiber F) (hs : ∃ F ∈ A, OnlyS F)
    (hn : ∃ F ∈ A, OnlyN F) (ha : A.card ≤ 3) : FiveCover A := by
  obtain ⟨S,hS,hs'⟩ := hs
  obtain ⟨N,hN,hn'⟩ := hn
  obtain ⟨t,ht,hpt⟩ := grid_south (h S hS) hs'
  obtain ⟨q,hq,hpq⟩ := grid_north (h N hN) hn'
  let V := OpposedRays t q
  have hbot : Works S V := south_opposed (h S hS) hs'.1 ht hq hpt
  have htop : Works N V := by
    have hv : GridFiber (flipV N) := grid_mirror mirror_v (h N hN)
    have hv' : South (flipV N) := (only_ver.1.mpr hn').1
    have hm : (q,1) ∈ flipV N := by simpa [flipV] using hpq
    have hh := works_mirror (F := N) mirror_v (south_opposed hv hv' hq ht hm)
    rw [v_rays] at hh
    exact hh
  let R := (A.erase S).erase N
  have small : R.card ≤ 1 := by
    have hne : N ≠ S := fun he => hn'.2.1 (he.symm ▸ hs'.1)
    unfold R
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne,hN⟩),Finset.card_erase_of_mem hS]
    omega
  have hu : ∃ v : Z, ∀ D ∈ R, Works D (insert v V) := by
    rcases R.eq_empty_or_nonempty with hem|⟨D,hd⟩
    · exact ⟨0,by simp [hem]⟩
    · have hda := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
      obtain ⟨v,hv⟩ := extra_ray (h D hda) ht hq
      exact ⟨v,fun E he => (Finset.card_le_one.mp small D hd E he) ▸ hv⟩
  obtain ⟨v,hv⟩ := hu
  refine ⟨insert v V,?_,?_⟩
  · have step (x : Z) (T : Finset Z) := Finset.card_insert_le x T
    unfold V OpposedRays
    exact (step _ _).trans (Nat.succ_le_succ ((step _ _).trans
      (Nat.succ_le_succ ((step _ _).trans (Nat.succ_le_succ ((step _ _).trans (by simp)))))))
  intro D hd
  by_cases hds : D = S
  · subst D; exact works_mono hbot (Finset.subset_insert _ _)
  by_cases hdn : D = N
  · subst D; exact works_mono htop (Finset.subset_insert _ _)
  exact hv D (Finset.mem_erase.mpr ⟨hdn,Finset.mem_erase.mpr ⟨hds,hd⟩⟩)

theorem five_cover (h : ∀ F ∈ A, GridFiber F) (ha : A.card ≤ 3) : FiveCover A := by
  by_cases hsn : (∃ F ∈ A, OnlyS F) ∧ ∃ F ∈ A, OnlyN F
  · exact opposed_five h hsn.1 hsn.2 ha
  by_cases hwe : (∃ F ∈ A, OnlyW F) ∧ ∃ F ∈ A, OnlyE F
  · obtain ⟨⟨W,hw,hw'⟩,⟨E,he,he'⟩⟩ := hwe
    apply five_mirror mirror_swap
    refine opposed_five ?_
      ⟨swapF W,Finset.mem_image_of_mem (fun D => swapD ⁻¹' D) hw,only_swap.1.mpr hw'⟩
      ⟨swapF E,Finset.mem_image_of_mem (fun D => swapD ⁻¹' D) he,only_swap.2.1.mpr he'⟩
      (Finset.card_image_le.trans ha)
    intro F hf
    obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hf
    exact grid_mirror mirror_swap (h D hd)
  exact no_opposed h hsn hwe

end ParallelPlanes
