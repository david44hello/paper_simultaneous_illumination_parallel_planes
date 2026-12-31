-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.IntermediateRoom

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

def TopCover (B : Set Plane) (K : Set (Space 2)) :=
  ∃ U : Finset (Space 2), U.card ≤ 4 ∧ ∀ p ∈ B.extremePoints ℝ, singlesLit K U p 1

private theorem horizontal_in (h : InSquare B K) (hs : HitsSides B K)
    {p u : Plane} {x y : ℝ} (hx : (p,x,y) ∈ K) (hy : 0 < y) (hu : Illuminates B u p) :
    HorizontalInward K (0,1,0) (u,0,-1) (p,x,y) := by
  intro f hf hz
  have hp := (h.2 hx).1
  obtain ⟨t,ht⟩ := (extend_sides h hs p hp).2.2.1
  have hh := hf.2.2 (p,t,0) ht
  rw [split_eval f (p,t,0),split_eval f (p,x,y),hz] at hh
  simp only [zero_mul,add_zero,mul_zero] at hh
  have hpos : 0 ≤ f (0,0,1) := by
    apply le_of_not_gt
    intro hn
    linarith [mul_neg_of_neg_of_pos hn hy]
  rw [split_eval f (u,0,-1),hz]
  simp only [zero_mul,add_zero,mul_neg,mul_one]
  rcases hpos.eq_or_lt with he|he
  · simpa [← he] using base_of_zero h.1 hf ⟨hz,he.symm⟩ hu
  obtain ⟨_,s,hs',hs''⟩ := hu
  obtain ⟨w,hw⟩ := (extend_sides h hs _ (interior_subset hs'')).2.2.2
  have hl := hf.2.2 (p+s • u,w,1) hw
  rw [split_eval f (p+s • u,w,1),split_eval f (p,x,y),hz] at hl
  have heq : (p+s • u,(0 : Z)) = ((p,0) : Space 2)+s • (u,0) := by simp
  simp only [heq,map_add,map_smul,smul_eq_mul,zero_mul,add_zero,mul_one] at hl
  have hy' : y ≤ 1 := (h.2 hx).2.2.2
  by_contra! hn
  linarith [mul_pos hs' (show 0 < f (u,0) by linarith),
    mul_le_mul_of_nonneg_left hy' he.le]

theorem steep_finish (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hb : illuminationNumber B ≤ 3) (hfloor : BottomCover K) (htop : TopCover B K) :
    illuminationNumber K ≤ 16 := by
  obtain ⟨U,hU,hu⟩ := hfloor
  obtain ⟨V,hV,hv⟩ := htop
  have ht := extend_singles h (b := 1) (fun p hp => (extend_sides h hs p hp).2.2.2) hv
  let X := unlit K (U ∪ V)
  have pos (p x y) (hx : (p,x,y) ∈ X) : 0 < y := by
    apply lt_of_le_of_ne (show 0 ≤ y from (h.2 hx.1).2.2.1)
    intro he
    subst y
    obtain ⟨d,hd,hd'⟩ := hu _ _ hx.1
    exact hx.2 ⟨d,Finset.mem_union_left _ hd,hd'⟩
  have room : ∀ z ∈ X, VerticalRoom K (0,1,0) z := by
    rintro ⟨p,x,y⟩ hx
    by_contra hn
    have hc : singleLevel K p y x := by
      refine ⟨hx.1,fun w hw => ?_⟩
      by_contra he
      exact hn ⟨w-x,sub_ne_zero.mpr he,by simpa [Prod.smul_mk,Prod.mk_add_mk] using hw⟩
    rcases (show y ≤ 1 from (h.2 hx.1).2.2.2).eq_or_lt with hy|hy
    · subst y
      obtain ⟨d,hd,hd'⟩ := ht p (h.2 hx.1).1 x hc
      exact hx.2 ⟨d,Finset.mem_union_right _ hd,hd'⟩
    exact mid_room h hs hi (pos p x y hx) hy hc
  obtain ⟨W,hW,hw⟩ := exists_minLights_attained h.1.1 (Subset.refl B)
  rw [minLights_body h.1.1] at hW
  let D := W.image (fun u => ((u,0,-1) : Space 2))
  have hin : ∀ z ∈ X, ∃ d ∈ D, HorizontalInward K (0,1,0) d z := by
    rintro ⟨p,x,y⟩ hx
    obtain ⟨u,hu',hu''⟩ := hw p (h.2 hx.1).1
    exact ⟨_,Finset.mem_image_of_mem _ hu',horizontal_in h hs hx.1 (pos p x y hx) hu''⟩
  obtain ⟨T,hT,hl⟩ := steep_cover h.1.2.1 (compact_unlit h.1.2.1.isCompact)
    (fun _ hx => hx.1) room hin (by
      intro d hd t _
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hd
      constructor <;> intro he <;>
        have hh := congrArg (fun z : Space 2 => z.2.1) he <;> simp at hh)
  have hD : D.card ≤ W.card := Finset.card_image_le
  have hUV := Finset.card_union_le U V
  rw [← minLights_body h.1.2.1]
  refine (minLights_le_of_illuminatesSet (U := U ∪ V ∪ T) ?_).trans
    ((Finset.card_union_le _ _).trans (by omega))
  intro x hx
  by_cases hh : ∃ u ∈ U ∪ V, Illuminates K u x
  · obtain ⟨d,hd,hd'⟩ := hh
    exact ⟨d,Finset.mem_union_left _ hd,hd'⟩
  obtain ⟨d,hd,hd'⟩ := hl x ⟨hx,hh⟩
  exact ⟨d,Finset.mem_union_right _ hd,hd'⟩

end ParallelPlanes
