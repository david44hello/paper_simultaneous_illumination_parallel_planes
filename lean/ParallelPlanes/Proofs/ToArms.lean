-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CornerChart
public import ParallelPlanes.Proofs.JoinedArms
public import ParallelPlanes.Proofs.ChartMix
public import ParallelPlanes.Proofs.TwoTransfer

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

theorem rectangle_xy {D : Set Z} {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hb : ∀ z ∈ D, 0 ≤ z.1 ∧ z.1 ≤ X ∧ 0 ≤ z.2 ∧ z.2 ≤ Y)
    (h0 : (0,0) ∈ D) (h1 : (X,0) ∈ D) (h2 : (0,Y) ∈ D) (h3 : (X,Y) ∈ D) :
    RectangleContacts D := by
  refine ⟨LinearMap.fst ℝ ℝ ℝ,LinearMap.snd ℝ ℝ ℝ,0,X,0,Y,hx,hy,hb,?_⟩
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro x (rfl|rfl) y (rfl|rfl)
  · exact ⟨_,h0,rfl,rfl⟩
  · exact ⟨_,h2,rfl,rfl⟩
  · exact ⟨_,h1,rfl,rfl⟩
  · exact ⟨_,h3,rfl,rfl⟩

theorem make_arms {D : Set Z} {b : ℝ} (hb : IsConvexBody D) (hn : ¬ RectangleContacts D)
    (ho : ∀ z ∈ D, 0 ≤ z.1 ∧ 0 ≤ z.2) (h0 : (a,0) ∈ D) (h1 : (a+1,0) ∈ D)
    (h2 : (0,b) ∈ D) (h3 : (0,b+1) ∈ D)
    (hs : ∃ s : ℝ, ∀ z ∈ D, a ≤ z.1+s*z.2 ∧ z.1+s*z.2 ≤ a+1)
    (ht : ∃ t : ℝ, ∀ z ∈ D, b ≤ z.2+t*z.1 ∧ z.2+t*z.1 ≤ b+1) :
    Arms D a b := by
  refine ⟨hb,ho,h0,h1,h2,h3,hs,ht,?_⟩
  intro hf
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  have ha : 0 ≤ a := (ho _ h0).1
  have hb' : 0 ≤ b := (ho _ h2).2
  have hs0 : s ≤ 0 := by
    have hh := (hs _ hf).2
    dsimp at hh
    nlinarith
  have ht0 : t ≤ 0 := by
    have hh := (ht _ hf).2
    dsimp at hh
    nlinarith
  have hs' : a = 0 ∧ s = 0 := by
    have hh := (hs _ h3).1
    dsimp at hh
    constructor <;> nlinarith
  have ht' : b = 0 ∧ t = 0 := by
    have hh := (ht _ h1).1
    dsimp at hh
    constructor <;> nlinarith
  rcases hs' with ⟨rfl,rfl⟩
  rcases ht' with ⟨rfl,rfl⟩
  simp only [zero_add,zero_mul,add_zero] at hs ht h1 h3 hf
  exact hn (rectangle_xy one_pos one_pos (fun z hz =>
    ⟨(hs _ hz).1,(hs _ hz).2,ht _ hz⟩) h0 h1 h3 hf)

theorem chart_conditions (hc : LevelChart A M e f X a)
    (hh : HardEnd A M W) (hb : Axial (f '' M) a) (hm : IsConvexBody M)
    (ha : Cap (e '' A) X h l r) :
    ThirdCorner (e '' A) (f '' M) a X h l ∧ OffsetControl (e '' A) a h l := by
  refine ⟨hc.mark hh.body hm ha hb.high (fun z hz => (hb.limit z hz).2.2.2),?_⟩
  intro heq hsum
  subst l
  let m : Z →ₗ[ℝ] ℝ := -(LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
  apply chart_height (k := 1) (b := 0) (w := 0) hh.wide hc.eq ha ha.origin
    (by simpa using ha.start) hb.high (by simpa using hb.right) m
  · intro hm0
    have h0 := LinearMap.congr_fun hm0 (1,0)
    norm_num [m] at h0
  · simp [m]
  · intro z hz
    simp [m]
    linarith [hsum z hz]

def chartSwap (e : Plane ≃ᵃ[ℝ] Z) :=
  e.trans (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv

theorem chart_swap_set (e : Plane ≃ᵃ[ℝ] Z) (A : Set Plane) :
    chartSwap e '' A = Prod.swap '' (e '' A) := by
  rw [image_image]
  rfl

def CrossCharts (A M W : Set Plane) :=
  ∃ e f i : Plane ≃ᵃ[ℝ] Z, e.linear = f.linear ∧ e.linear = i.linear ∧
    CrossPlan (e '' A) (f '' M) (i '' W)

theorem chart_join {b Y : ℝ} {i : Plane ≃ᵃ[ℝ] Z}
    (hh : HardTriple A M W) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hc : LevelChart A M e f X a) (hc' : LevelChart W M (chartSwap i) (chartSwap f) Y b)
    (hi : e.linear = i.linear) : CrossCharts A M W := by
  obtain ⟨hl,hr,hs⟩ := hc.mid
  obtain ⟨hl',hr',t,ht⟩ := hc'.mid
  have he : Arms (f '' M) a b := by
    apply make_arms (hh.body.affine_image f) (fun h => hh.nonbox (rectangle_box hh.body f h))
      _ hl hr _ _ hs
    · exact ⟨t,by rintro _ ⟨z,hz,rfl⟩; exact ht _ (mem_image_of_mem (chartSwap f) hz)⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hc'.sides.2 _ (mem_image_of_mem (chartSwap f) hz),
        hc.sides.2 _ (mem_image_of_mem f hz)⟩
    · rw [chart_swap_set] at hl'
      have hmem := mem_image_of_mem (Prod.swap : Z → Z) hl'
      rw [swap_swap_set] at hmem
      exact hmem
    · rw [chart_swap_set] at hr'
      have hmem := mem_image_of_mem (Prod.swap : Z → Z) hr'
      rw [swap_swap_set] at hmem
      exact hmem
  obtain ⟨heq,hax,_⟩ := arm_shape he
  subst b
  obtain ⟨h,l,r,ha⟩ := hc.cap hX hh.left.body hh.left.nonbox
  obtain ⟨k,m,s,hw⟩ := hc'.cap hY hh.right.body hh.right.nonbox
  have hax' := hax.swap
  rw [← chart_swap_set] at hax'
  obtain ⟨h1,h2⟩ := chart_conditions hc hh.left hax hh.body ha
  obtain ⟨h3,h4⟩ := chart_conditions hc' hh.right hax' hh.body hw
  simp only [chart_swap_set] at hw h3 h4
  exact ⟨e,f,i,hc.eq,hi,
    (joined_arms he ha hw (chart_mix hh.mix e f i hc.eq hi) h1 h3 h2 h4)⟩

end ParallelPlanes
