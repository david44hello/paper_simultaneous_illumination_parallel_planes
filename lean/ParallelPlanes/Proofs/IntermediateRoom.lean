-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FloorSix

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

variable {p : Plane} {x b : ℝ}

private theorem lift_weights (hb : 0 < b) (hb' : b < 1) (y : ℝ) :
    ∃ r s z : ℝ, 0 < r ∧ 0 ≤ s ∧ r+s = 1 ∧ (z = 0 ∨ z = 1) ∧ r*y+s*z = b := by
  rcases le_total b y with he|he
  · have hy := hb.trans_le he
    exact ⟨b/y,1-b/y,0,div_pos hb hy,sub_nonneg.mpr ((div_le_one hy).mpr he),
      by ring,.inl rfl,by rw [div_mul_cancel₀ _ hy.ne',mul_zero,add_zero]⟩
  have hy := sub_pos.mpr (he.trans_lt hb')
  refine ⟨(1-b)/(1-y),1-(1-b)/(1-y),1,div_pos (sub_pos.mpr hb') hy,
    sub_nonneg.mpr ((div_le_one hy).mpr (by linarith)),by ring,.inr rfl,?_⟩
  field_simp
  ring

private theorem mid_not_single (h : InSquare B K) (hs : FourSides (slice K p))
    (hi : ∀ c ∈ corners, Incident (slice K p) c) (hb : 0 < b) (hb' : b < 1)
    (hx : singleLevel K p b x) : False := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := hs
  have un (y u w : ℝ) (hu : (u,y) ∈ slice K p) (hw : (w,y) ∈ slice K p) : u = w := by
    obtain ⟨a,s,z,ha,hs',has,hz,he⟩ := lift_weights hb hb' y
    obtain ⟨t,ht⟩ : ∃ t, (t,z) ∈ slice K p := by
      rcases hz with rfl|rfl
      · exact ⟨c,hc⟩
      exact ⟨d,hd⟩
    have eq (v) (hv : (v,y) ∈ slice K p) : a*v+s*t = x := by
      have hh := convex_fiber h p hv ht ha.le hs' has
      change (a*v+s*t,a*y+s*z) ∈ slice K p at hh
      rw [he] at hh
      exact hx.2 _ hh
    exact mul_left_cancel₀ ha.ne' (add_right_cancel ((eq u hu).trans (eq w hw).symm))
  have line {u y : ℝ} (hu : (u,y) ∈ slice K p) : u = (1-y)*c+y*d := by
    have hy : y ∈ Icc (0 : ℝ) 1 := (slice_square h p hu).2
    have hh := convex_fiber h p hc hd (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel _ _)
    change ((1-y)*c+y*d,(1-y)*0+y*1) ∈ slice K p at hh
    rw [mul_zero,mul_one,zero_add] at hh
    exact un _ _ _ hu hh
  have hne : c ≠ d := by
    intro he
    have hh := line hl
    rw [he] at hh
    have hh' := line hr
    rw [he] at hh'
    linarith
  have he : c = 0 ∨ d = 0 := by
    have hcc : 0 ≤ c := (slice_square h _ hc).1.1
    have hdd : 0 ≤ d := (slice_square h _ hd).1.1
    have hl' : l ∈ Icc (0 : ℝ) 1 := (slice_square h _ hl).2
    by_contra! hn
    have hp := lt_of_le_of_ne hcc (Ne.symm hn.1)
    have hq := lt_of_le_of_ne hdd (Ne.symm hn.2)
    rcases hl'.1.eq_or_lt with h0|h0
    · have hw := line hl
      rw [← h0] at hw
      linarith
    linarith [line hl,mul_nonneg (sub_nonneg.mpr hl'.2) hp.le,mul_pos h0 hq]
  obtain ⟨y,hy,hy'⟩ : ∃ y, (0,y) ∈ slice K p ∧ (0,y) ∈ corners := by
    rcases he with rfl|rfl
    · exact ⟨0,hc,by simp [corners]⟩
    exact ⟨1,hd,by simp [corners]⟩
  obtain ⟨⟨u,w⟩,hu,hn,he'⟩ := hi _ hy' hy
  apply hn
  rcases he' with he'|he'
  · change u = 0 at he'
    subst u
    have hz : (w-y)*(d-c) = 0 := by linarith [line hu,line hy]
    exact Prod.ext rfl (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne.symm)))
  change w = y at he'
  subst w
  exact Prod.ext (un _ _ _ hu hy) rfl

theorem mid_room (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hb : 0 < b) (hb' : b < 1) (hx : singleLevel K p b x) : False := by
  have hh (q) (hq : q ∈ B) : ∃ y, (q,y,b) ∈ K := by
    obtain ⟨_,_,⟨u,hu⟩,⟨w,hw⟩⟩ := extend_sides h hs q hq
    have hm := convex_fiber h q hu hw (sub_nonneg.mpr hb'.le) hb.le (sub_add_cancel _ _)
    change ((1-b)*u+b*w,(1-b)*0+b*1) ∈ slice K q at hm
    rw [mul_zero,mul_one,zero_add] at hm
    exact ⟨_,hm⟩
  have hv : ∀ q ∈ B.extremePoints ℝ, singlesLit K ∅ q b :=
    fun q hq _ hz => (mid_not_single h (hs _ hq) (hi _ hq) hb hb' hz).elim
  obtain ⟨d,hd,_⟩ := extend_singles h hh hv p (h.2 hx.1).1 x hx
  exact Finset.notMem_empty _ hd

end ParallelPlanes
