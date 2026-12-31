-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {α : Type} {A B : α → ℝ}

private def nextShift (r a : ℝ) : ℤ :=
  ⌊(r - a) / 360⌋ + 1

private lemma nextShift_spec (r a : ℝ) :
    r < a + (nextShift r a : ℝ) * 360 ∧
    ∀ m : ℤ, r < a + m * 360 → nextShift r a ≤ m := by
  constructor
  · unfold nextShift
    rw [Int.cast_add, Int.cast_one]
    linarith only [Int.lt_floor_add_one ((r - a) / 360)]
  · intro m hm
    have h : (⌊(r - a) / 360⌋ : ℝ) < (m : ℝ) := by
      linarith only [Int.floor_le ((r - a) / 360), hm]
    have hi : ⌊(r - a) / 360⌋ < m := by
      exact_mod_cast h
    unfold nextShift
    omega

private lemma greedy_step [Nonempty α] (ha : (Set.range A).Finite)
    (hb : (Set.range B).Finite) (r : ℝ) :
    ∃ x : α, ∀ (y : α) (m : ℤ), r < A y + m * 360 →
      B x + (nextShift r (A x) : ℝ) * 360 ≤ B y + m * 360 := by
  let f : ℝ × ℝ → ℝ := fun p =>
    p.2 + (nextShift r p.1 : ℝ) * 360
  let g : α → ℝ := fun x => f (A x, B x)
  have hg : (Set.range g).Finite := by
    apply ((ha.prod hb).image f).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨(A x, B x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
  let s := hg.toFinset
  have hs : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty α›
    exact ⟨g x₀, hg.mem_toFinset.mpr ⟨x₀, rfl⟩⟩
  have hmem : s.min' hs ∈ Set.range g :=
    hg.mem_toFinset.mp (s.min'_mem hs)
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, ?_⟩
  intro y m hy
  have hmin : g x ≤ g y := by
    rw [hx]
    exact s.min'_le (g y) (hg.mem_toFinset.mpr ⟨y, rfl⟩)
  have hshift : (nextShift r (A y) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (nextShift_spec r (A y)).2 m hy
  calc
    B x + (nextShift r (A x) : ℝ) * 360
        ≤ B y + (nextShift r (A y) : ℝ) * 360 := hmin
    _ ≤ B y + m * 360 :=
      add_le_add (le_refl (B y))
        (mul_le_mul_of_nonneg_right hshift (by norm_num))

theorem greedy_exists [Nonempty α] (ha : (Set.range A).Finite) (hb : (Set.range B).Finite) :
    ∀ u : ℝ, ∃ w : Walk A B, w.r 0 = u := by
  intro u
  choose pick hpick using greedy_step ha hb
  let step : ℝ → ℝ := fun t =>
    B (pick t) + (nextShift t (A (pick t)) : ℝ) * 360
  let r : ℕ → ℝ :=
    Nat.rec (motive := fun _ => ℝ) u (fun _ t => step t)
  refine ⟨{
    r := r
    label := fun i => pick (r i)
    shift := fun i => nextShift (r i) (A (pick (r i)))
    sep := fun i => (nextShift_spec (r i) (A (pick (r i)))).1
    stop := fun i => rfl
    first := fun i => hpick (r i)
  },rfl⟩

end ParallelPlanes
