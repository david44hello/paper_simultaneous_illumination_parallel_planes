-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem crossed_sides {n : ℕ} {H : Set (Euc n)} {K : Set (Space n)}
    (hH : H.Nonempty) (hc : Crossed H K) :
    HitsSides (convexHull ℝ H) K ∧
    (∀ p ∈ (convexHull ℝ H).extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c) ∧
    (Crosses K (fun z => z.1 + z.2 - 1) ∨ Crosses K (fun z => z.1 - z.2)) := by
  have hext : (convexHull ℝ H).extremePoints ℝ ⊆ H :=
    extremePoints_convexHull_subset
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, ⟨a, _, ha⟩, ⟨b, _, hb⟩⟩ := hc p (hext hp)
    exact ⟨⟨a, ha 0 h0⟩, ⟨a, ha 1 h1⟩, ⟨b, hb 0 h0⟩, ⟨b, hb 1 h1⟩⟩
  · intro p hp c _ hmem
    obtain ⟨hs, ⟨a, _, ha⟩, _⟩ := hc p (hext hp)
    have hx : c.1 ∈ Icc (0 : ℝ) 1 := (hs hmem).1
    by_cases hy : a = c.2
    · by_cases hx0 : c.1 = 0
      · refine ⟨(1, a), ha 1 h1, ?_, Or.inr hy⟩
        intro e
        have he : (1 : ℝ) = c.1 := congrArg Prod.fst e
        exact one_ne_zero (he.trans hx0)
      · refine ⟨(0, a), ha 0 h0, ?_, Or.inr hy⟩
        intro e
        have he : (0 : ℝ) = c.1 := congrArg Prod.fst e
        exact hx0 he.symm
    · refine ⟨(c.1, a), ha c.1 hx, ?_, Or.inl rfl⟩
      intro e
      exact hy (congrArg Prod.snd e)
  · obtain ⟨p, hp⟩ := hH
    obtain ⟨_, ⟨a, _, ha⟩, ⟨b, _, hb⟩⟩ := hc p hp
    have hL : (p, (0, a)) ∈ K := ha 0 h0
    have hR : (p, (1, a)) ∈ K := ha 1 h1
    have hB : (p, (b, 0)) ∈ K := hb 0 h0
    have hT : (p, (b, 1)) ∈ K := hb 1 h1
    by_cases ha1 : a < 1
    · by_cases hb0 : 0 < b
      · left
        refine ⟨⟨(p, (0, a)), hL, ?_⟩, ⟨(p, (b, 1)), hT, ?_⟩⟩
        · change 0 + a - 1 < 0
          linarith
        · change 0 < b + 1 - 1
          linarith
      · right
        refine ⟨⟨(p, (b, 1)), hT, ?_⟩, ⟨(p, (1, a)), hR, ?_⟩⟩
        · change b - 1 < 0
          linarith
        · change 0 < 1 - a
          linarith
    · by_cases hb0 : 0 < b
      · right
        refine ⟨⟨(p, (0, a)), hL, ?_⟩, ⟨(p, (b, 0)), hB, ?_⟩⟩
        · change 0 - a < 0
          linarith
        · change 0 < b - 0
          linarith
      · left
        refine ⟨⟨(p, (b, 0)), hB, ?_⟩, ⟨(p, (1, a)), hR, ?_⟩⟩
        · change b + 0 - 1 < 0
          linarith
        · change 0 < 1 + a - 1
          linarith

end ParallelPlanes
