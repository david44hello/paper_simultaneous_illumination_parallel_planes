-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ArmsShape
public import ParallelPlanes.Proofs.StrictHeight

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

private theorem arm_end_shape {Y k m s : ℝ} (hm : Axial M a)
    (hband : 0 < a → ∀ z ∈ M, a ≤ z.1+z.2 ∧ z.1+z.2 ≤ a+1)
    (ha : Cap A X h l r) (hw : Cap (Prod.swap '' W) Y k m s)
    (hmix : MixZ A M W) (he : ThirdCorner A M a X h l)
    (hd : OffsetControl A a h l) : EndShape A M a X h l r := by
  refine ⟨ha,he,?_⟩
  rcases hm.nonneg.eq_or_lt with h0|hpos
  · subst a
    exact .inl ⟨rfl,mix_near hm ha hw hmix⟩
  · obtain ⟨hX,hh⟩ := mix_offset (hband hpos) ha hw hmix
    have hl : 0 ≤ l + -h := hh _ ha.start
    exact .inr ⟨hpos,hX,by linarith,fun hel => hd hel hh⟩

def CrossPlan (A M W : Set Z) :=
  ∃ d e : Z, d.1 < 0 ∧ 0 < d.2 ∧ EndRays A d ∧ EndRays (Prod.swap '' W) e ∧
    CrossRays M {d,Prod.swap e,(1,1)}

/-- One construction for incident and disjoint middle chords. -/
theorem joined_arms {b Y k m s : ℝ} (hm : Arms M a b)
    (ha : Cap A X h l r) (hw : Cap (Prod.swap '' W) Y k m s)
    (hmix : MixZ A M W) (he : ThirdCorner A M a X h l)
    (he' : ThirdCorner (Prod.swap '' W) (Prod.swap '' M) b Y k m)
    (hd : OffsetControl A a h l) (hd' : OffsetControl (Prod.swap '' W) b k m) :
    CrossPlan A M W := by
  obtain ⟨heq,hm',hb⟩ := arm_shape hm
  subst b
  have ha' := arm_end_shape hm' hb ha hw hmix he hd
  have hb' (hp : 0 < a) : ∀ z ∈ Prod.swap '' M, a ≤ z.1+z.2 ∧ z.1+z.2 ≤ a+1 := by
    rintro _ ⟨z,hz,rfl⟩
    simpa [add_comm] using hb hp z hz
  have hw' := arm_end_shape hm'.swap hb' hw
    (show Cap (Prod.swap '' (Prod.swap '' A)) X h l r by rwa [swap_swap_set])
    hmix.swap he' hd'
  obtain ⟨d,hd,ht,hA,h₁⟩ := axial_direction hm' ha (strict_height hm' ha')
  obtain ⟨e,_,_,hW,h₂⟩ := axial_direction hm'.swap hw (strict_height hm'.swap hw')
  exact ⟨d,e,hd,ht,hA,hW,axial_corners hm' h₁ h₂⟩

end ParallelPlanes
