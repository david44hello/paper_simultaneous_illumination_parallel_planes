-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.SouthUp
public import ParallelPlanes.Proofs.SouthDown

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z} {t q : ℝ}
theorem south_four (h : GridFiber F) (hs : South F)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : (t,1) ∈ F)
    {r l a b : ℝ} (hr : 0 < r) (hr' : t ≤ r) (hl : 0 < l) (hl' : 1-t ≤ l)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 1)
    {V : Finset Z} (hV : (r,1) ∈ V ∧ (-l,1) ∈ V ∧ (-a,-1) ∈ V ∧ (b,-1) ∈ V) :
    Works F V := by
  rintro ⟨x, y⟩ hz
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ : (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) := h.sub hz
  rcases hV with ⟨hVr, hVl, hVa, hVb⟩
  by_cases hypos : 0 < y
  · by_cases hax : a * y ≤ x
    · exact ⟨(-a, -1), hVa, south_down_left hs hx1 hypos ha (by linarith) hax⟩
    · have hax' : x < a * y := not_le.mp hax
      have hxy : x + b * y ≤ 1 := by
        have h1 : (a + b) * y ≤ 1 * y := mul_le_mul_of_nonneg_right hab hy0
        have h2 : a * y + b * y = (a + b) * y := by ring
        linarith
      exact ⟨(b, -1), hVb, south_down_right hs hx0 hypos hb (by linarith) hxy⟩
  · have hyz : y = 0 := le_antisymm (not_lt.mp hypos) hy0
    subst hyz
    by_cases hxlt : x < 1
    · exact ⟨(r, 1), hVr, south_up_right h.convex hs ht ht' ⟨hx0, hxlt⟩ hr hr'⟩
    · have hx1' : x = 1 := le_antisymm hx1 (not_lt.mp hxlt)
      subst hx1'
      exact ⟨(-l, 1), hVl, south_up_left h.convex hs ht ht' ⟨zero_lt_one, le_rfl⟩ hl hl'⟩

theorem south_opposed (h : GridFiber F) (hs : South F) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hp : (t,1) ∈ F) : Works F (OpposedRays t q) := by
  refine south_four h hs ⟨le_of_lt ht.1, le_of_lt ht.2⟩ hp
    (r := t) (l := 1 - t) (a := 1 - q) (b := q)
    ht.1 le_rfl (by linarith [ht.2]) le_rfl (by linarith [hq.2]) hq.1 (by linarith) ?_
  rw [show -(1 - t) = t - 1 by ring, show -(1 - q) = q - 1 by ring]
  simp [OpposedRays]

theorem south_extra (h : GridFiber F) (hs : South F) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) : ∃ v, Works F (insert v (OpposedRays t q)) := by
  obtain ⟨s, hs01, hsy⟩ := h.ver
  have hs1 : (s, 1) ∈ F := hsy 1 ⟨zero_le_one, le_rfl⟩
  by_cases hst : s ≤ t
  · refine ⟨(-2, 1), south_four h hs hs01 hs1 (r := t) (l := 2) (a := 1 - q) (b := q)
      ht.1 hst (by norm_num) (by linarith [hs01.1]) (by linarith [hq.2]) hq.1 (by linarith) ?_⟩
    rw [show -(1 - q) = q - 1 by ring]
    simp [OpposedRays]
  · refine ⟨(2, 1), south_four h hs hs01 hs1 (r := 2) (l := 1 - t) (a := 1 - q) (b := q)
      (by norm_num) (by linarith [hs01.2]) (by linarith [ht.2]) (by linarith [not_le.mp hst])
      (by linarith [hq.2]) hq.1 (by linarith) ?_⟩
    rw [show -(1 - t) = t - 1 by ring, show -(1 - q) = q - 1 by ring]
    simp [OpposedRays]

end ParallelPlanes
