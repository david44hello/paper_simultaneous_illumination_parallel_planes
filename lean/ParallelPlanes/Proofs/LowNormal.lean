-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma support_axis_test {x y u v r t a : ℝ}
    (hy : 0 ≤ y) (hx1 : x < 1) (hy1 : y < 1) (hl : x + y ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hc : x + y = 1 → r = 0 → t = 0 → False)
    (hu : 0 < u)
    (hR : u * (1 - x) + v * (r - y) ≤ 0)
    (hT : u * (t - x) + v * (1 - y) ≤ 0)
    (hA : u * (a - x) + v * (0 - y) ≤ 0) :
    a < 1 ∧ y ≤ x ∧ (x = y → a = 0) := by
  have hv : v < 0 := by
    by_contra! hv
    rcases lt_trichotomy u v with huv | huv | huv
    · nlinarith only [hT, mul_nonneg hu.le ht,
        mul_nonneg hu.le (sub_nonneg.mpr hl),
        mul_pos (sub_pos.mpr huv) (sub_pos.mpr hy1)]
    · subst v
      have hslack := mul_nonneg hu.le (sub_nonneg.mpr hl)
      apply hc
      · refine le_antisymm hl ?_
        by_contra! hlt
        nlinarith only [hR, mul_nonneg hu.le hr.1,
          mul_pos hu (sub_pos.mpr hlt)]
      · refine le_antisymm ?_ hr.1
        by_contra! hpos
        nlinarith only [hR, hslack, mul_pos hu hpos]
      · refine le_antisymm ?_ ht
        by_contra! hpos
        nlinarith only [hT, hslack, mul_pos hu hpos]
    · nlinarith only [hR, mul_nonneg hv hr.1,
        mul_nonneg hv (sub_nonneg.mpr hl),
        mul_pos (sub_pos.mpr huv) (sub_pos.mpr hx1)]
  have ha1 : a < 1 := by
    by_contra! hge
    have hxa : x < a := lt_of_lt_of_le hx1 hge
    nlinarith only [hA, mul_pos hu (sub_pos.mpr hxa),
      mul_nonneg (neg_pos.mpr hv).le hy]
  rcases lt_or_ge y x with hyx | hxy
  · exact ⟨ha1, hyx.le, fun he => (hyx.ne he.symm).elim⟩
  · have huv : u + v ≤ 0 := by
      by_contra! hpos
      nlinarith only [hR, mul_pos hpos (sub_pos.mpr hy1),
        mul_nonneg hu.le (sub_nonneg.mpr hxy),
        mul_nonneg (neg_pos.mpr hv).le (sub_nonneg.mpr hr.2)]
    have hle : a + y ≤ x := by
      by_contra! hgt
      nlinarith only [hA, mul_pos hu (sub_pos.mpr hgt),
        mul_nonneg (neg_nonneg.mpr huv) hy]
    refine ⟨ha1, ?_, ?_⟩
    · linarith only [hle, ha]
    · intro _
      linarith only [hle, ha, hxy]

theorem low_normal {F : Set Z} {z : Z} (hf : F ⊆ square) (hs : FourSides F)
    (hi : Incident F (0,0)) (hz : z ∈ F) (hc : freePoint F z) (hl : z.1 + z.2 ≤ 1) :
    (WestNormal F z ∨ SouthNormal F z) ∧
    ((1,0) ∈ F → WestNormal F z) ∧ ((0,1) ∈ F → SouthNormal F z) := by
  obtain ⟨⟨l, hL⟩, ⟨r, hR⟩, ⟨b, hB⟩, ⟨t, hT⟩⟩ := hs
  have hx0 : 0 ≤ z.1 := (hf hz).1.1
  have hy0 : 0 ≤ z.2 := (hf hz).2.1
  have hx1 : z.1 < 1 := by
    by_contra! hge
    apply hc.2.1
    exact Prod.ext (show z.1 = 1 by linarith only [hge, hy0, hl])
      (show z.2 = 0 by linarith only [hge, hy0, hl])
  have hy1 : z.2 < 1 := by
    by_contra! hge
    apply hc.1
    exact Prod.ext (show z.1 = 0 by linarith only [hge, hx0, hl])
      (show z.2 = 1 by linarith only [hge, hx0, hl])
  have hw : ∀ u v : ℝ, PlanarSupport F z u v → 0 < u →
      ∀ a : ℝ, (a,0) ∈ F →
        a < 1 ∧ z.2 ≤ z.1 ∧ (z.1 = z.2 → a = 0) := by
    intro u v h hu a ha
    refine support_axis_test (x := z.1) (y := z.2) (u := u) (v := v)
      (r := r) (t := t) (a := a) hy0 hx1 hy1 hl
      (hf hR).2 (hf hT).1.1 (hf ha).1.1 ?_ hu
      (h (1,r) hR) (h (t,1) hT) (h (a,0) ha)
    intro he hr ht
    subst r
    subst t
    exact hc.2.2 he ⟨hT, hR⟩
  have hsouth : ∀ u v : ℝ, PlanarSupport F z u v → 0 < v →
      ∀ a : ℝ, (0,a) ∈ F →
        a < 1 ∧ z.1 ≤ z.2 ∧ (z.2 = z.1 → a = 0) := by
    intro u v h hv a ha
    refine support_axis_test (x := z.2) (y := z.1) (u := v) (v := u)
      (r := t) (t := r) (a := a) hx0 hy1 hx1
      (by linarith only [hl]) (hf hT).1 (hf hR).2.1 (hf ha).2.1
      ?_ hv ?_ ?_ ?_
    · intro he ht hr
      subst t
      subst r
      exact hc.2.2 (by linarith only [he]) ⟨hT, hR⟩
    · rw [add_comm]
      exact h (t,1) hT
    · rw [add_comm]
      exact h (1,r) hR
    · rw [add_comm]
      exact h (0,a) ha
  refine ⟨?_, ?_, ?_⟩
  · by_cases hwest : WestNormal F z
    · exact Or.inl hwest
    right
    intro p q hp
    by_contra! hq
    apply hwest
    intro u v h
    by_contra! hu
    have he : z.1 = z.2 :=
      le_antisymm (hsouth p q hp hq l hL).2.1 (hw u v h hu b hB).2.1
    have hb0 : b = 0 := (hw u v h hu b hB).2.2 he
    rw [hb0] at hB
    obtain ⟨⟨c,d⟩, hcd, hne, hside⟩ := hi hB
    change c = 0 ∨ d = 0 at hside
    apply hne
    rcases hside with hc0 | hd0
    · subst c
      have hd0 : d = 0 := (hsouth p q hp hq d hcd).2.2 he.symm
      rw [hd0]
    · subst d
      have hc0 : c = 0 := (hw u v h hu c hcd).2.2 he
      rw [hc0]
  · intro h10 u v h
    by_contra! hu
    exact (lt_irrefl (1 : ℝ)) (hw u v h hu 1 h10).1
  · intro h01 u v h
    by_contra! hv
    exact (lt_irrefl (1 : ℝ)) (hsouth u v h hv 1 h01).1

end ParallelPlanes
