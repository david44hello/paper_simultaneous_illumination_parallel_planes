-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CommonTilt
public import ParallelPlanes.Proofs.CornerTop
public import ParallelPlanes.Proofs.CornerRays

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

private theorem corner_choice {b c f : ℝ} (ha : IsConvexBody A)
    (hab : a ≤ b) (hcf : c ≤ f) (ht : ∀ z ∈ A, z.2 ≤ f)
    (hd : d.1 < 0) (hd' : 0 < d.2) :
    ∃ u v : Z, ∀ z ∈ A, (z.1 = a ∨ z.1 = b) → (z.2 = c ∨ z.2 = f) →
      z = u ∨ z = v ∨ CornerPatch A z ∨ Illuminates A d z ∨ Illuminates A (1,1) z := by
  rcases hab.eq_or_lt with rfl|hab
  · refine ⟨(a,c),(a,f),?_⟩
    rintro ⟨x,y⟩ _ hx hy
    simp at hx hy
    subst x
    rcases hy with rfl|rfl <;> simp
  rcases hcf.eq_or_lt with rfl|hcf
  · refine ⟨(a,c),(b,c),?_⟩
    rintro ⟨x,y⟩ _ hx hy
    simp at hx hy
    subst y
    rcases hx with rfl|rfl <;> simp
  by_cases htl : (a,f) ∈ A
  · by_cases htr : (b,f) ∈ A
    · refine ⟨(a,c),(b,c),?_⟩
      rintro ⟨x,y⟩ hz hx hy
      change x = a ∨ x = b at hx
      rcases hy with he|he
      · change y = c at he
        subst y
        rcases hx with rfl|rfl <;> simp
      exact .inr (.inr (.inl (corner_top ha ht htl htr hab hz he)))
    by_cases hr : (b,c) ∈ A
    · refine ⟨(b,c),(a,f),?_⟩
      rintro ⟨x,y⟩ hz hx hy
      change x = a ∨ x = b at hx
      change y = c ∨ y = f at hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact .inr (.inr (.inr (.inr ((corner_rays ha hab hcf hz hr one_pos one_pos).1 htl))))
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact (htr hz).elim
    refine ⟨(a,c),(a,f),?_⟩
    rintro ⟨x,y⟩ hz hx hy
    change x = a ∨ x = b at hx
    change y = c ∨ y = f at hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      (first | exact .inl rfl | exact .inr (.inl rfl) | exact (hr hz).elim | exact (htr hz).elim)
  by_cases htr : (b,f) ∈ A
  · by_cases hl : (a,c) ∈ A
    · refine ⟨(a,c),(b,f),?_⟩
      rintro ⟨x,y⟩ hz hx hy
      change x = a ∨ x = b at hx
      change y = c ∨ y = f at hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact .inl rfl
      · exact (htl hz).elim
      · have h := (corner_rays ha hab hcf hl hz (neg_pos.mpr hd) hd').2 htr
        exact .inr (.inr (.inr (.inl (by simpa using h))))
      · exact .inr (.inl rfl)
    refine ⟨(b,c),(b,f),?_⟩
    rintro ⟨x,y⟩ hz hx hy
    change x = a ∨ x = b at hx
    change y = c ∨ y = f at hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      (first | exact .inl rfl | exact .inr (.inl rfl) | exact (hl hz).elim | exact (htl hz).elim)
  refine ⟨(a,c),(b,c),?_⟩
  rintro ⟨x,y⟩ hz hx hy
  change x = a ∨ x = b at hx
  change y = c ∨ y = f at hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      (first | exact .inl rfl | exact .inr (.inl rfl) | exact (htl hz).elim | exact (htr hz).elim)

theorem fourth_corners (ha : IsConvexBody A) (hd : d.1 < 0) (hd' : 0 < d.2) :
    ∃ u v, ExtendedCross A {d,(1,1),u,v} := by
  obtain ⟨x,hx,hmin⟩ := ha.isCompact.exists_isMinOn ha.nonempty continuous_fst.continuousOn
  obtain ⟨y,hy,hmax⟩ := ha.isCompact.exists_isMaxOn ha.nonempty continuous_fst.continuousOn
  obtain ⟨p,hp,hlo⟩ := ha.isCompact.exists_isMinOn ha.nonempty continuous_snd.continuousOn
  obtain ⟨q,hq,hhi⟩ := ha.isCompact.exists_isMaxOn ha.nonempty continuous_snd.continuousOn
  obtain ⟨u,v,hh⟩ := corner_choice ha (a := x.1) (b := y.1) (c := p.2) (f := q.2)
    (hmin hy) (hlo hq) (fun _ hz => hhi hz) hd hd'
  have ray (z : Z) : ∃ w, z ∈ A → Illuminates A w z := by
    by_cases hz : z ∈ A
    · obtain ⟨D,hD⟩ := exists_finset_illuminates_subset ha (X := A) Subset.rfl
      obtain ⟨w,_,hw⟩ := hD z hz
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hz' => (hz hz').elim⟩
  obtain ⟨u',hu⟩ := ray u
  obtain ⟨v',hv⟩ := ray v
  refine ⟨u',v',ha,?_⟩
  intro z hz
  by_cases h1 : z.1 = x.1 ∨ z.1 = y.1
  · by_cases h2 : z.2 = p.2 ∨ z.2 = q.2
    · rcases hh z hz h1 h2 with rfl|rfl|hc|hc|hc
      · exact .inr (.inl ⟨u',by simp,hu hz⟩)
      · exact .inr (.inl ⟨v',by simp,hv hz⟩)
      · exact .inl hc
      · exact .inr (.inl ⟨d,by simp,hc⟩)
      · exact .inr (.inl ⟨(1,1),by simp,hc⟩)
    push Not at h2
    exact .inr (.inr (.inl ⟨p,hp,q,hq,lt_of_le_of_ne (hlo hz) h2.1.symm,
      lt_of_le_of_ne (hhi hz) h2.2⟩))
  push Not at h1
  exact .inr (.inr (.inr ⟨x,hx,y,hy,lt_of_le_of_ne (hmin hz) h1.1.symm,
    lt_of_le_of_ne (hmax hz) h1.2⟩))

end ParallelPlanes
