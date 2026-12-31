-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arms

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

variable {b : ℝ}

private theorem strip_parameters {s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a ≤ s*b) (hu : s*(b+1) ≤ a+1) : a ≤ b ∧ s ≤ 1 := by
  have h : s ≤ 1 := by linarith
  exact ⟨le_trans hl (by nlinarith),h⟩

theorem arm_shape (hm : Arms M a b) : a = b ∧ Axial M a ∧
    (0 < a → ∀ z ∈ M, a ≤ z.1+z.2 ∧ z.1+z.2 ≤ a+1) := by
  have ha : 0 ≤ a := (hm.orthant _ hm.left).1
  have hb : 0 ≤ b := (hm.orthant _ hm.low).2
  obtain ⟨s,hs⟩ := hm.xstrip
  obtain ⟨t,ht⟩ := hm.ystrip
  have hl : a ≤ s*b := by simpa using (hs _ hm.low).1
  have hu : s*(b+1) ≤ a+1 := by simpa using (hs _ hm.high).2
  have hl' : b ≤ t*a := by simpa using (ht _ hm.left).1
  have hu' : t*(a+1) ≤ b+1 := by simpa using (ht _ hm.right).2
  obtain ⟨hab,hs₁⟩ := strip_parameters ha hb hl hu
  obtain ⟨hba,ht₁⟩ := strip_parameters hb ha hl' hu'
  have he := hab.antisymm hba
  subst b
  have hs₀ : 0 ≤ s := by
    have hh : a ≤ s*(a+1) := by simpa using (hs _ hm.high).1
    nlinarith
  have ht₀ : 0 ≤ t := by
    have hh : a ≤ t*(a+1) := by simpa using (ht _ hm.right).1
    nlinarith
  refine ⟨rfl,⟨hm.body,ha,?_,hm.left,hm.right,hm.low,hm.high,hm.far⟩,?_⟩
  · intro z hz
    obtain ⟨hx,hy⟩ := hm.orthant z hz
    exact ⟨hx,(le_add_of_nonneg_right (mul_nonneg hs₀ hy)).trans (hs z hz).2,
      hy,(le_add_of_nonneg_right (mul_nonneg ht₀ hx)).trans (ht z hz).2⟩
  · intro hpos z hz
    have hs' : s = 1 := by nlinarith
    simpa [hs'] using hs z hz

theorem MixZ.swap (hm : MixZ A M W) :
    MixZ (Prod.swap '' W) (Prod.swap '' M) (Prod.swap '' A) := by
  obtain ⟨s,t,p,hs,ht,hst,h⟩ := hm
  refine ⟨t,s,p.swap,ht,hs,by linarith,?_⟩
  rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩
  refine ⟨_,h z hz w hw,?_⟩
  ext <;> simp <;> ring

theorem swap_swap_set (A : Set Z) : Prod.swap '' (Prod.swap '' A) = A := by
  rw [Set.image_image]
  simp

theorem mix_near {Y k m s : ℝ} (hm : Axial M 0) (ha : Cap A X h l r)
    (hw : Cap (Prod.swap '' W) Y k m s) (hmix : MixZ A M W) :
    h ≤ 1 ∧ ∃ z ∈ M, 1 < z.1+z.2 := by
  obtain ⟨u,v,p,hu,hv,huv,hh⟩ := hmix
  have h0 : ((0,0) : Z) ∈ W := by
    simpa [Set.mem_image] using hw.origin
  have hend : ((0,Y) : Z) ∈ W := by
    simpa [Set.mem_image] using hw.endPt
  have hlo : ((-k,m) : Z) ∈ W := by
    simpa [Set.mem_image] using hw.start
  have hp := (hm.limit _ (hh _ ha.origin _ hlo)).1
  have hq := (hm.limit _ (hh _ ha.start _ h0)).2.2.1
  have hr := (hm.limit _ (hh _ ha.origin _ hend)).2.2.2
  simp at hp hq hr
  have hX := ha.wide
  have hY := hw.wide
  have hk := hw.height
  constructor
  · by_contra! hbad
    nlinarith [mul_lt_mul_of_pos_left hbad hu,mul_le_mul_of_nonneg_left hY hv.le]
  · refine ⟨_,hh _ ha.endPt _ hend,?_⟩
    simp
    nlinarith [mul_pos hv hk,mul_pos hu ha.height,mul_le_mul_of_nonneg_left hY hv.le,
      mul_le_mul_of_nonneg_left hX hu.le]

theorem mix_offset {Y k m s : ℝ}
    (hband : ∀ z ∈ M, a ≤ z.1+z.2 ∧ z.1+z.2 ≤ a+1)
    (ha : Cap A X h l r) (hw : Cap (Prod.swap '' W) Y k m s)
    (hmix : MixZ A M W) : X = 1 ∧ ∀ z ∈ A, 0 ≤ z.1+z.2 := by
  obtain ⟨u,v,p,hu,hv,huv,hh⟩ := hmix
  have h0 : ((0,0) : Z) ∈ W := by
    simpa [Set.mem_image] using hw.origin
  have hend : ((0,Y) : Z) ∈ W := by
    simpa [Set.mem_image] using hw.endPt
  have hmin := (hband _ (hh _ ha.origin _ h0)).1
  have hmax := (hband _ (hh _ ha.endPt _ hend)).2
  simp at hmin hmax
  have hux := mul_le_mul_of_nonneg_left ha.wide hu.le
  have hvy := mul_le_mul_of_nonneg_left hw.wide hv.le
  have he : p.1+p.2 = a := by linarith
  constructor
  · exact le_antisymm (le_of_mul_le_mul_left (by linarith : u*X ≤ u*1) hu) ha.wide
  · intro z hz
    have hlow := (hband _ (hh z hz _ h0)).1
    simp at hlow
    apply nonneg_of_mul_nonneg_right _ hu
    linarith

end ParallelPlanes
