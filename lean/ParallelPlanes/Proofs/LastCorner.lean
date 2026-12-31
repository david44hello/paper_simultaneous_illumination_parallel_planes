-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.UpperSix
public import ParallelPlanes.Proofs.MinAffine

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

variable {U : Finset (Space 2)}

theorem last_corner (h : InSquare B K) (hs : HitsSides B K)
    (hc : Crosses K (fun z => z.1-z.2)) (hm : ¬ LargeMark B K (1,1)) :
    ∃ V : Finset (Space 2), V.card ≤ 2 ∧ IlluminatesSet K V {x ∈ K | x.2 = (1,1)} := by
  let X := {x ∈ K | x.2 = (1,1)}
  obtain ⟨V,hV,hv⟩ := exists_minLights_attained h.1.2.1 (show X ⊆ K from fun _ hx => hx.1)
  refine ⟨V,?_,hv⟩
  rw [hV,← cost_affine (flipSpace 2)]
  have h' := flip_inSquare h
  have ht := corner_test h' (extend_sides h' (flip_hitsSides hs)) (flip_crosses hc)
    (1,0) (-1,1) (.inr ⟨rfl,rfl⟩)
  have hg := h.1.1.isCompact.of_isClosed_subset (core_locus h (1,1)).2 (locus_subset h _)
  obtain ⟨W,hW,hw⟩ := tilt_list (X := {x ∈ flipSpace 2 '' K | x.2 = (1,0)}) h.1.1 h'.1.2.1
    (fun _ hx => hx.1) ht hg (locus_subset h _)
  refine (minLights_le_of_illuminatesSet (U := W) ?_).trans (hW.trans (le_of_not_gt hm))
  rintro _ ⟨⟨p,z⟩,⟨hx,he⟩,rfl⟩
  change z = (1,1) at he
  subst z
  exact hw _ ⟨⟨_,hx,rfl⟩,show flipY (1,1) = (1,0) by simp [flipY]⟩ hx

theorem fully_served (h : InSquare B K)
    (hl : IlluminatesSet K U (B ×ˢ lowerTriangle))
    (ht : IlluminatesSet K U {x ∈ K | x.2 = (1,1)}) :
    Disjoint (Prod.fst '' unlit K U) (locus K (1,1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨p,x,y⟩,hx,rfl⟩ hh
  have h1 : x ≤ 1 := (h.2 hx.1).2.1.2
  have h2 : y ≤ 1 := (h.2 hx.1).2.2.2
  have hp : p ∈ B := (h.2 hx.1).1
  apply hx.2
  by_cases hl' : x+y ≤ 1
  · exact hl (p,x,y) ⟨hp,(h.2 hx.1).2.1.1,(h.2 hx.1).2.2.1,hl'⟩
  by_cases he : x=1 ∧ y=1
  · exact ht _ ⟨hx.1,Prod.ext he.1 he.2⟩
  let r := 2-x-y
  have hr : 0 < r := by dsimp [r]; by_contra! hn; exact he ⟨by linarith,by linarith⟩
  let z : Z := ((1-y)/r,(1-x)/r)
  have hz : z ∈ lowerTriangle := by
    refine ⟨div_nonneg (sub_nonneg.mpr h2) hr.le,div_nonneg (sub_nonneg.mpr h1) hr.le,?_⟩
    dsimp only [z]
    rw [← add_div]
    apply (div_le_one hr).mpr
    dsimp [r]; linarith
  have hmix := lit_mix h.1.2.1.convex (hl (p,z) ⟨hp,hz⟩) (show (p,1,1) ∈ K from hh)
    hr (show 0 ≤ 1-r by unfold r; linarith) (by ring)
  have heq : r • (p,z)+(1-r) • (p,((1,1) : Z)) = (p,x,y) := by
    apply Prod.ext
    · change r • p+(1-r) • p = p
      rw [← add_smul,show r+(1-r)=1 by ring,one_smul]
    apply Prod.ext
    · change r*((1-y)/r)+(1-r)*1 = x
      rw [mul_div_cancel₀ _ hr.ne']; unfold r; ring
    change r*((1-x)/r)+(1-r)*1 = y
    rw [mul_div_cancel₀ _ hr.ne']; unfold r; ring
  rwa [heq] at hmix

end ParallelPlanes
