-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SteepFinish

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

variable {p : Plane} {x u w : ℝ}

/-- A singleton top has an inward vertical segment. At the endpoints
of the unit interval this uses the incident-side condition. -/
private theorem top_weak (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hp : p ∈ B.extremePoints ℝ) (hx : singleLevel K p 1 x)
    (hn : PlanarSupport (slice K p) (x,1) u w) : 0 ≤ w := by
  by_contra! hw
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩,_⟩ := hs p hp
  have h' : x ∈ Icc (0 : ℝ) 1 := (h.2 hx.1).2.1
  have pin (b t : ℝ) (ht : (b,t) ∈ slice K p) (hu : 0 ≤ u*(b-x)) : b = x := by
    have ht' : t ≤ 1 := (slice_square h _ ht).2.2
    have he : t = 1 := by
      apply lt_or_eq_of_le ht' |>.resolve_left
      intro hlt
      have hh : u*(b-x)+w*(t-1) ≤ 0 := hn _ ht
      linarith [mul_pos_of_neg_of_neg hw (sub_neg.mpr hlt)]
    subst t
    exact hx.2 b ht
  have hc : (x,1) ∈ corners := by
    refine ⟨?_,by simp⟩
    rcases le_total 0 u with hu|hu
    · exact .inr (pin 1 r hr (mul_nonneg hu (sub_nonneg.mpr h'.2))).symm
    exact .inl (pin 0 l hl (mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr h'.1))).symm
  obtain ⟨⟨b,t⟩,ht,hne,he⟩ := hi _ hp _ hc hx.1
  have ht' : t ≤ 1 := (slice_square h _ ht).2.2
  rcases he with he|he
  · change b = x at he
    subst b
    have hlt : t < 1 := lt_of_le_of_ne ht' (fun ht0 => hne (Prod.ext rfl ht0))
    have hh : u*(x-x)+w*(t-1) ≤ 0 := hn _ ht
    rw [sub_self,mul_zero,zero_add] at hh
    exact hh.not_gt (mul_pos_of_neg_of_neg hw (sub_neg.mpr hlt))
  change t = 1 at he
  subst t
  exact hne (Prod.ext (hx.2 b ht) rfl)

theorem top_sign (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hp : p ∈ B.extremePoints ℝ) (hx : singleLevel K p 1 x)
    (hn : PlanarSupport (slice K p) (x,1) u w) (hne : ¬ (u=0 ∧ w=0))
    {e : ℝ} (he : -x < e) (he' : e < 1-x) : u*e+w*(-1) < 0 := by
  have hw := top_weak h hs hi hp hx hn
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩,_⟩ := hs p hp
  rcases lt_trichotomy u 0 with hu|hu|hu
  · have hh : u*(0-x)+w*(l-1) ≤ 0 := hn _ hl
    have hl' : 0 ≤ l := (slice_square h _ hl).2.1
    linarith [mul_nonneg hw hl',mul_lt_mul_of_neg_left he hu]
  · have hw' : 0 < w := lt_of_le_of_ne hw (fun h' => hne ⟨hu,h'.symm⟩)
    rw [hu]; linarith
  have hh : u*(1-x)+w*(r-1) ≤ 0 := hn _ hr
  have hr' : 0 ≤ r := (slice_square h _ hr).2.1
  linarith [mul_nonneg hw hr',mul_lt_mul_of_pos_left he' hu]

def TopPoints (K : Set (Space 2)) (G : Set Plane) (c : ℝ) : Set (Space 2) :=
  {z | z.1 ∈ G ∧ z.2.2 = 1 ∧ singleLevel K z.1 1 z.2.1 ∧ z.2.1 ≠ c}

theorem finite_top {G : Set Plane} (hg : G.Finite) (K : Set (Space 2)) (c : ℝ) :
    (TopPoints K G c).Finite := by
  have inj : InjOn Prod.fst (TopPoints K G c) := by
    rintro ⟨p,x,y⟩ ⟨_,hy,hx,_⟩ ⟨q,w,b⟩ ⟨_,hb,hw,_⟩ he
    change p=q at he
    change y=1 at hy
    change b=1 at hb
    subst q y b
    exact Prod.ext rfl (Prod.ext (hw.2 _ hx.1) rfl)
  exact Finite.of_injOn (fun z hz => hz.1) inj hg

end ParallelPlanes
