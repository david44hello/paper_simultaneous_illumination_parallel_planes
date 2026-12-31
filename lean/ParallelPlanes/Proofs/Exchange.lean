-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TriangleArcs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

def transposeLight : Space 2 ≃ₗ[ℝ] Space 2 where
  toFun x := (x.1,x.2.2,x.2.1)
  invFun x := (x.1,x.2.2,x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def swapSquare (K : Set (Space 2)) := transposeLight.toAffineEquiv '' K
def turnY (K : Set (Space 2)) := flipSpace 2 '' K
def turnX (K : Set (Space 2)) := swapSquare (turnY (swapSquare K))

structure CounterSquare (B : Set Plane) (K : Set (Space 2)) : Prop where
  square : InSquare B K
  sides : HitsSides B K
  incident : AllIncident B K
  excess : 16 < illuminationNumber K

theorem mem_swapped (K : Set (Space 2)) (p : Plane) (z : Z) :
    z ∈ slice (swapSquare K) p ↔ z.swap ∈ slice K p := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hh : y = (p,z.swap) := transposeLight.injective he
    rw [hh] at hy
    exact hy
  exact fun hz => ⟨_,hz,rfl⟩

theorem CounterSquare.swap (h : CounterSquare B K) : CounterSquare B (swapSquare K) := by
  have hk := h.square
  constructor
  · refine ⟨⟨hk.1.1,hk.1.2.1.affine_image transposeLight.toAffineEquiv,?_⟩,?_⟩
    · rw [swapSquare,Set.image_image]; exact hk.1.2.2
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hb,hx',hy⟩ := hk.2 hx
    exact ⟨hb,hy,hx'⟩
  · intro p hp
    obtain ⟨⟨l,hl⟩,⟨r,hr⟩,⟨b,hb⟩,⟨t,ht⟩⟩ := h.sides p hp
    exact ⟨⟨b,(mem_swapped K _ _).mpr hb⟩,⟨t,(mem_swapped K _ _).mpr ht⟩,
      ⟨l,(mem_swapped K _ _).mpr hl⟩,⟨r,(mem_swapped K _ _).mpr hr⟩⟩
  · intro p hp z hz hmem
    obtain ⟨w,hw,hn,he⟩ := h.incident p hp z.swap ⟨hz.2,hz.1⟩ ((mem_swapped K _ _).mp hmem)
    refine ⟨w.swap,(mem_swapped _ _ _).mpr hw,fun h' => hn (congrArg Prod.swap h'),he.symm⟩
  rw [swapSquare,illuminationNumber_affine_image]
  exact h.excess

theorem CounterSquare.flip (h : CounterSquare B K) : CounterSquare B (turnY K) := by
  refine ⟨flip_inSquare h.square,flip_hitsSides h.sides,?_,?_⟩
  · intro p hp z hz
    apply flip_incident
    apply h.incident p hp
    refine ⟨hz.1,?_⟩
    change 1-z.2 ∈ ({0,1} : Set ℝ)
    rcases hz.2 with hh|hh
    · rw [hh]; simp
    change z.2 = 1 at hh
    rw [hh]; simp
  rw [turnY,illuminationNumber_affine_image]
  exact h.excess

theorem CounterSquare.reflect (h : CounterSquare B K) : CounterSquare B (turnX K) :=
  h.swap.flip.swap

theorem mark_swap (B : Set Plane) (K : Set (Space 2)) (x y : ℝ) :
    LargeMark B (swapSquare K) (x,y) ↔ LargeMark B K (y,x) := by
  have he : locus (swapSquare K) (x,y) = locus K (y,x) :=
    Set.ext fun p => mem_swapped K p (x,y)
  rw [LargeMark,he,LargeMark]

theorem mark_turnY (B : Set Plane) (K : Set (Space 2)) (x y : ℝ) :
    LargeMark B (turnY K) (x,y) ↔ LargeMark B K (x,1-y) := by
  have he : locus (turnY K) (x,y) = locus K (x,1-y) :=
    Set.ext fun p => mem_flip_slice K p (x,y)
  rw [LargeMark,he,LargeMark]

theorem mark_turnX (B : Set Plane) (K : Set (Space 2)) (x y : ℝ) :
    LargeMark B (turnX K) (x,y) ↔ LargeMark B K (1-x,y) := by
  rw [turnX,mark_swap,mark_turnY,mark_swap]

end ParallelPlanes
