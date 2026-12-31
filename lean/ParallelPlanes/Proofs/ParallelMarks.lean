-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParallelBand

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

variable {T H p : ℝ}

private theorem positive_pair {s t a b : ℝ} (hne : s ≠ 0 ∨ t ≠ 0) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) : 0 < s*a + t*b := by
  rcases hne with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (hs.lt_of_ne h.symm) ha) (mul_nonneg ht hb.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs ha.le) (mul_pos (ht.lt_of_ne h.symm) hb)

theorem band_bottom (ha : Cap A 1 h l r) (hm : Band M T H)
    (h0 : Blocks A (l,-h) M (0,0)) (h1 : Blocks A (l,-h) M (1,0)) : False := by
  by_cases hl : l < 1
  · obtain ⟨s,t,hn,hs,ht⟩ := h0
    have hx : 0 ≤ s := by simpa using ht _ hm.right
    have hy : 0 ≤ t := by
      have hh : 0 ≤ t*T := by simpa using ht _ hm.low
      exact nonneg_of_mul_nonneg_left hh hm.thick
    have hh := positive_pair hn hx hy (sub_pos.mpr hl) ha.height
    have hh' := hs _ ha.endPt
    dsimp at hh'
    linarith
  · obtain ⟨s,t,hn,hs,ht⟩ := h1
    have hx : 0 ≤ -s := by simpa using ht _ hm.left
    have hy : 0 ≤ t := by
      have hh : 0 ≤ t*T := by simpa using ht _ hm.high
      exact nonneg_of_mul_nonneg_left hh hm.thick
    have hn' : -s ≠ 0 ∨ t ≠ 0 := by simpa using hn
    have hh := positive_pair hn' hx hy (show 0 < l by linarith) ha.height
    have hh' := hs _ ha.origin
    dsimp at hh'
    linarith

theorem band_left (ha : Cap A 1 h 0 r) (hm : Band M T H) (hp : (p,H) ∈ M)
    (hb : Blocks A (0,0) M (p,H)) : p = 1 := by
  have he : p ≤ 1 := (hm.limits _ hp).2.1
  apply he.eq_or_lt.resolve_right
  intro hlt
  obtain ⟨s,t,hn,hs,ht⟩ := hb
  have hx : 0 ≤ -s := by simpa using hs _ ha.endPt
  have hy : 0 ≤ t := by
    have hh : 0 ≤ t*h := by simpa using hs _ ha.start
    exact nonneg_of_mul_nonneg_left hh ha.height
  have hn' : -s ≠ 0 ∨ t ≠ 0 := by simpa using hn
  have hh := positive_pair hn' hx hy (sub_pos.mpr hlt) (hm.thick.trans hm.short)
  have hh' := ht _ hm.right
  dsimp at hh'
  linarith

theorem band_right (ha : Cap A 1 h l 1) (hm : Band M T H) (hp : (p,H) ∈ M)
    (hb : Blocks A (1,0) M (p,H)) : p = 0 := by
  have he : 0 ≤ p := (hm.limits _ hp).1
  apply Eq.symm
  apply he.eq_or_lt.resolve_right
  intro hlt
  obtain ⟨s,t,hn,hs,ht⟩ := hb
  have hx : 0 ≤ s := by simpa using hs _ ha.origin
  have hy : 0 ≤ t := by
    have hh : 0 ≤ t*h := by simpa using hs _ ha.stop
    exact nonneg_of_mul_nonneg_left hh ha.height
  have hh := positive_pair hn hx hy hlt (hm.thick.trans hm.short)
  have hh' := ht _ hm.left
  dsimp at hh'
  linarith

end ParallelPlanes
