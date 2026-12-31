-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma cardinal_sign_aux {δ u v : ℝ} (a b : ℝ)
    (hd : 0 < δ) (hu : u ≤ 0) (hne : ¬(u = 0 ∧ v = 0))
    (ha : a ≤ 1) (hb : δ ≤ b) (hs : u * a + v * b ≤ 0) :
    u + δ/2 * v < 0 := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have h : δ/2 * v < 0 := mul_neg_of_pos_of_neg (half_pos hd) hv
    linarith only [hu, h]
  · rw [hv, mul_zero, add_zero]
    exact lt_of_le_of_ne hu (fun h => hne ⟨h, hv⟩)
  · have hbound : u + δ * v ≤ 0 := by
      calc
        u + δ * v = u * 1 + v * δ := by ring
        _ ≤ u * a + v * b :=
          add_le_add (mul_le_mul_of_nonpos_left ha hu)
            (mul_le_mul_of_nonneg_left hb hv.le)
        _ ≤ 0 := hs
    have hstrict : δ/2 * v < δ * v :=
      mul_lt_mul_of_pos_right (half_lt_self hd) hv
    linarith only [hbound, hstrict]

theorem cardinal_signs {F : Set Z} {z : Z} {δ u v : ℝ}
    (hs : FourSides F) (hf : F ⊆ square) (hz : z ∈ F) (hd : 0 < δ)
    (hn : PlanarSupport F z u v) (hne : ¬(u = 0 ∧ v = 0)) :
    (u ≤ 0 → δ ≤ 1-z.2 → u + δ/2 * v < 0) ∧
    (v ≤ 0 → δ ≤ 1-z.1 → δ/2 * u + v < 0) ∧
    (0 ≤ u → δ ≤ z.2 → -u - δ/2 * v < 0) ∧
    (0 ≤ v → δ ≤ z.1 → -(δ/2 * u) - v < 0) := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩, ⟨b, hb⟩, ⟨t, ht⟩⟩ := hs
  have hx : z.1 ∈ Icc (0 : ℝ) 1 := (hf hz).1
  have hy : z.2 ∈ Icc (0 : ℝ) 1 := (hf hz).2
  have hne' : ¬(v = 0 ∧ u = 0) := fun h => hne ⟨h.2, h.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu hδ
    have ht' : t ≤ 1 := (hf ht).1.2
    exact cardinal_sign_aux (t - z.1) (1 - z.2) hd hu hne
      (by linarith only [ht', hx.1]) hδ (hn (t, 1) ht)
  · intro hv hδ
    have hr' : r ≤ 1 := (hf hr).2.2
    rw [add_comm]
    refine cardinal_sign_aux (r - z.2) (1 - z.1) hd hv hne'
      (by linarith only [hr', hy.1]) hδ ?_
    rw [add_comm]
    exact hn (1, r) hr
  · intro hu hδ
    have hb' : 0 ≤ b := (hf hb).1.1
    have htest : -u * (z.1 - b) + -v * z.2 ≤ 0 := by
      calc
        -u * (z.1 - b) + -v * z.2 =
            u * (b - z.1) + v * (0 - z.2) := by ring
        _ ≤ 0 := hn (b, 0) hb
    have h := cardinal_sign_aux (z.1 - b) z.2 hd (neg_nonpos.mpr hu)
      (show ¬(-u = 0 ∧ -v = 0) by simpa only [neg_eq_zero] using hne)
      (by linarith only [hx.2, hb']) hδ htest
    simpa only [mul_neg, sub_eq_add_neg] using h
  · intro hv hδ
    have hl' : 0 ≤ l := (hf hl).2.1
    have htest : -v * (z.2 - l) + -u * z.1 ≤ 0 := by
      calc
        -v * (z.2 - l) + -u * z.1 =
            u * (0 - z.1) + v * (l - z.2) := by ring
        _ ≤ 0 := hn (0, l) hl
    have h := cardinal_sign_aux (z.2 - l) z.1 hd (neg_nonpos.mpr hv)
      (show ¬(-v = 0 ∧ -u = 0) by simpa only [neg_eq_zero] using hne')
      (by linarith only [hy.2, hl']) hδ htest
    rw [add_comm] at h
    simpa only [mul_neg, sub_eq_add_neg] using h

end ParallelPlanes
