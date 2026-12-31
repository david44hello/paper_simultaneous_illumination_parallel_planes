-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OddReduction
public import ParallelPlanes.Proofs.ArcCover

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

def extraCorner (B : Set Plane) (K : Set (Space 2)) :=
  convexHull ℝ (K ∪ (B ×ˢ ({(1,1)} : Set Z)))

private theorem extra_join (h : InSquare B K) :
    extraCorner B K = convexJoin ℝ K (B ×ˢ ({(1,1)} : Set Z)) := by
  have hb := h.1.1
  rw [extraCorner,convexHull_union h.1.2.1.nonempty (hb.nonempty.prod (singleton_nonempty _)),
    h.1.2.1.convex.convexHull_eq,(hb.convex.prod (convex_singleton _)).convexHull_eq]

theorem extra_square (h : InSquare B K) : InSquare B (extraCorner B K) := by
  have hsub : K ⊆ extraCorner B K := fun _ hx => subset_convexHull ℝ _ (Or.inl hx)
  have hb := h.1.1
  have hc : IsCompact (extraCorner B K) := by
    rw [extra_join h]
    let F (p : ℝ × Space 2 × Space 2) := p.1 • p.2.1 + (1-p.1) • p.2.2
    let S := B ×ˢ ({(1,1)} : Set Z)
    have he : convexJoin ℝ K S = F '' (Icc (0 : ℝ) 1 ×ˢ K ×ˢ S) := by
      ext z
      rw [mem_convexJoin]
      constructor
      · rintro ⟨x,hx,y,hy,r,t,hr,ht,hrt,rfl⟩
        exact ⟨(r,x,y),⟨⟨hr,by linarith⟩,hx,hy⟩,by simp [F,show 1-r=t by linarith]⟩
      · rintro ⟨⟨r,x,y⟩,⟨⟨hr,hr'⟩,hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,r,1-r,hr,sub_nonneg.mpr hr',by ring,rfl⟩
    rw [he]
    exact (isCompact_Icc.prod (h.1.2.1.isCompact.prod (hb.isCompact.prod isCompact_singleton))).image
      (show Continuous F by unfold F; fun_prop)
  have hs : extraCorner B K ⊆ B ×ˢ square := by
    refine convexHull_min (union_subset h.2 ?_) (hb.convex.prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    change z = (1,1) at hz
    subst z
    exact ⟨hx,by simp [square]⟩
  refine ⟨⟨hb,⟨convex_convexHull ℝ _,hc,h.1.2.1.interior_nonempty.mono (interior_mono hsub)⟩,
    Subset.antisymm ?_ ?_⟩,hs⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hs hx).1
  exact h.1.2.2.ge.trans (image_mono hsub)

theorem extra_zero (h : InSquare B K) {p : Plane} {z : Z} (hz : z.1 = 0 ∨ z.2 = 0)
    (hp : (p,z) ∈ extraCorner B K) : (p,z) ∈ K := by
  rw [extra_join h,mem_convexJoin] at hp
  obtain ⟨x,hx,⟨q,w⟩,⟨_,hw⟩,r,t,hr,ht,hrt,he⟩ := hp
  change w = (1,1) at hw
  subst w
  have ht0 : t = 0 := by
    obtain ⟨_,hu,hv⟩ := h.2 hx
    rcases hz with hz|hz
    · have hh : r*x.2.1 + t*1 = z.1 := congrArg (fun y => y.2.1) he
      linarith [mul_nonneg hr hu.1]
    have hh : r*x.2.2 + t*1 = z.2 := congrArg (fun y => y.2.2) he
    linarith [mul_nonneg hr hv.1]
  rw [ht0,show r = 1 by linarith,one_smul,zero_smul,add_zero] at he
  exact he ▸ hx

def LowerMarks (B : Set Plane) (K : Set (Space 2)) :=
  LargeMark B K (0,0) ∧ LargeMark B K (1,0) ∧ LargeMark B K (0,1)

theorem extra_contacts (h : InSquare B K) (hl : LowerMarks B K)
    (ho : ∀ c ∈ corners, HardOutside B K c) : EdgeContacts B (extraCorner B K) := by
  intro L he
  obtain ⟨q,_,hq,rfl⟩ := edge_normal h.1.1 he
  have get (z : Z) (hz : z ∈ corners) (hm : LargeMark B K z) :
      ∃ p ∈ sideAt B q, z ∈ slice (extraCorner B K) p := by
    obtain ⟨R,hR⟩ := mark_pair h (ho z hz) hm
    obtain ⟨x,hx,hx'⟩ := hR.meets hq
    exact ⟨x,hx',subset_convexHull ℝ _ (Or.inl hx)⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact get _ (by simp [corners]) hl.1
  · exact get _ (by simp [corners]) hl.2.2
  · exact get _ (by simp [corners]) hl.2.1
  obtain ⟨p,hp,_⟩ : (sideAt B q).Nontrivial := hq
  exact ⟨p,hp,subset_convexHull ℝ _ (Or.inr ⟨hp.1,rfl⟩)⟩

end ParallelPlanes
