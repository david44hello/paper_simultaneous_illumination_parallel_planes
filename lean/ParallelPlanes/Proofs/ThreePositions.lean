-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LargeThree

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

def ThreeMarks (B : Set Plane) (K : Set (Space 2)) : Prop :=
  (LargeMark B K (0,0) ∧ LargeMark B K (1,0) ∧ (LargeMark B K (0,1) ∨ LargeMark B K (1,1))) ∨
  (LargeMark B K (0,1) ∧ LargeMark B K (1,1) ∧ (LargeMark B K (0,0) ∨ LargeMark B K (1,0)))

def Reorient (B : Set Plane) (K L : Set (Space 2)) :=
  InSquare B L ∧ HitsSides B L ∧ illuminationNumber K = illuminationNumber L ∧
    (AllIncident B K → AllIncident B L)

theorem Reorient.trans {L M : Set (Space 2)} (h : Reorient B K L) (h' : Reorient B L M) :
    Reorient B K M := ⟨h'.1,h'.2.1,h.2.2.1.trans h'.2.2.1,h'.2.2.2 ∘ h.2.2.2⟩

theorem swap_reorient (h : InSquare B K) (hs : HitsSides B K) :
    Reorient B K (swapSquare K) := by
  refine ⟨⟨⟨h.1.1,h.1.2.1.affine_image transposeLight.toAffineEquiv,?_⟩,?_⟩,?_,?_,?_⟩
  · rw [swapSquare,Set.image_image]; exact h.1.2.2
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hb,hx',hy⟩ := h.2 hx
    exact ⟨hb,hy,hx'⟩
  · intro p hp
    obtain ⟨⟨l,hl⟩,⟨r,hr⟩,⟨b,hb⟩,⟨t,ht⟩⟩ := hs p hp
    exact ⟨⟨b,(mem_swapped K _ _).mpr hb⟩,⟨t,(mem_swapped K _ _).mpr ht⟩,
      ⟨l,(mem_swapped K _ _).mpr hl⟩,⟨r,(mem_swapped K _ _).mpr hr⟩⟩
  · rw [swapSquare,illuminationNumber_affine_image]
  intro hi p hp z hz hmem
  obtain ⟨w,hw,hn,he⟩ := hi p hp z.swap ⟨hz.2,hz.1⟩ ((mem_swapped K _ _).mp hmem)
  exact ⟨w.swap,(mem_swapped _ _ _).mpr hw,fun h' => hn (congrArg Prod.swap h'),he.symm⟩

theorem flip_reorient (h : InSquare B K) (hs : HitsSides B K) :
    Reorient B K (turnY K) := by
  refine ⟨flip_inSquare h,flip_hitsSides hs,?_,?_⟩
  · rw [turnY,illuminationNumber_affine_image]
  intro hi p hp z hz
  apply flip_incident
  apply hi p hp
  refine ⟨hz.1,?_⟩
  change 1-z.2 ∈ ({0,1} : Set ℝ)
  rcases hz.2 with hh|hh
  · rw [hh]; simp
  change z.2 = 1 at hh
  rw [hh]; simp

theorem reflect_reorient (h : InSquare B K) (hs : HitsSides B K) :
    Reorient B K (turnX K) := by
  have h1 := swap_reorient h hs
  have h2 := flip_reorient h1.1 h1.2.1
  exact (h1.trans h2).trans (swap_reorient h2.1 h2.2.1)

theorem normalize_marks (h : InSquare B K) (hs : HitsSides B K) (hm : ThreeMarks B K) :
    ∃ L, Reorient B K L ∧ LowerMarks B L := by
  have aux (L) (hl : Reorient B K L) (h0 : LargeMark B L (0,0)) (h1 : LargeMark B L (1,0))
      (he : LargeMark B L (0,1) ∨ LargeMark B L (1,1)) :
      ∃ M, Reorient B K M ∧ LowerMarks B M := by
    rcases he with hh|hh
    · exact ⟨L,hl,h0,h1,hh⟩
    refine ⟨_,hl.trans (reflect_reorient hl.1 hl.2.1),?_⟩
    simp only [LowerMarks,mark_turnX,sub_self,sub_zero]
    exact ⟨h1,h0,hh⟩
  rcases hm with ⟨h0,h1,he⟩|⟨h0,h1,he⟩
  · exact aux K ⟨h,hs,rfl,id⟩ h0 h1 he
  apply aux _ (flip_reorient h hs) <;> simp only [mark_turnY,sub_zero,sub_self] <;> assumption

/-- With at least three large marks the upper bound requires no incident
sides. When corners are nonisolated, one light can be saved. -/
theorem three_marks (hk : 6 ≤ k) (hp : Paired B k) (h : InSquare B K)
    (hs : HitsSides B K) (hn : ¬ IsParallelotope B) (hm : ThreeMarks B K) :
    illuminationNumber K ≤ 16 ∧ (AllIncident B K → illuminationNumber K ≤ 15) := by
  obtain ⟨L,hl,hm'⟩ := normalize_marks h hs hm
  obtain ⟨a,v,hf⟩ := make_chain h.1.1 hp (by omega)
  have hb := base_three h hn
  rw [hl.2.2.1]
  refine ⟨hf.large_three hk hl.1 hl.2.1 hb hm',fun hi => ?_⟩
  have hi' := hl.2.2.2 hi
  have hh := extend_incident hl.1 hl.2.1 (fun p hp =>
    ⟨hi' p hp _ (by simp [corners]),hi' p hp _ (by simp [corners])⟩)
  exact hf.triple_fifteen hk hl.1 hl.2.1 hb hm' (fun p hp => (hh p hp).2)

end ParallelPlanes
