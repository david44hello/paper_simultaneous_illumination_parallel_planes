-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {α : Type} {A B : α → ℝ}

theorem walk_count (w : Walk A B) {m : ℕ} (hm : StrictMono w.r)
    (hs : w.r m < w.r 0 + 720) (q : ℝ) :
    ((Finset.range m).filter (fun i => Inside (A (w.label i)) (B (w.label i)) q)).card ≤ 2 := by
  let s := (Finset.range m).filter (fun i => Inside (A (w.label i)) (B (w.label i)) q)
  change s.card ≤ 2
  have hshift : ∀ i : ℕ, ∃ z : ℤ, i ∈ s →
      w.r i < q + (z : ℝ) * 360 ∧ q + (z : ℝ) * 360 ≤ w.r (i + 1) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨k, ha, hb⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨k + w.shift i, fun _ => ?_⟩
      rw [Int.cast_add]
      constructor
      · linarith only [w.sep i, ha]
      · linarith only [w.stop i, hb]
    · exact ⟨0, fun h => (hi h).elim⟩
  choose z hz using hshift
  have hstep : ∀ i ∈ s, ∀ j ∈ s, i < j → z j = z i + 1 := by
    intro i hi j hj hij
    have hij' : i + 1 ≤ j := Nat.succ_le_of_lt hij
    have hjm : j + 1 ≤ m :=
      Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hlo : (z i : ℝ) < (z j : ℝ) := by
      linarith only [(hz i hi).2, hm.monotone hij', (hz j hj).1]
    have hhi : (z j : ℝ) < (z i : ℝ) + 2 := by
      linarith only [(hz i hi).1, (hz j hj).2, hm.monotone (Nat.zero_le i),
        hm.monotone hjm, hs]
    have hlo' : z i < z j := by exact_mod_cast hlo
    have hhi' : z j < z i + 2 := by exact_mod_cast hhi
    omega
  let f : ℕ → ℤ := fun i => z i % 2
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro i hi j hj he
    change z i % 2 = z j % 2 at he
    rcases lt_trichotomy i j with hij | hij | hji
    · have h := hstep i hi j hj hij
      omega
    · exact hij
    · have h := hstep j hj i hi hji
      omega
  have hsub : s.image f ⊆ ({0, 1} : Finset ℤ) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton, f]
    omega
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({0, 1} : Finset ℤ).card := Finset.card_le_card hsub
    _ = 2 := by simp

theorem walk_count_start (w : Walk A B) {m : ℕ} (hm : StrictMono w.r)
    (hs : w.r m < w.r 0 + 720) (q : ℝ) (hq : w.r 0 = q) :
    ((Finset.range m).filter (fun i => Inside (A (w.label i)) (B (w.label i)) q)).card ≤ 1 := by
  subst q
  let s := (Finset.range m).filter (fun i => Inside (A (w.label i)) (B (w.label i)) (w.r 0))
  have hcross (i : ℕ) (hi : i ∈ s) : w.r i < w.r 0 + 360 ∧ w.r 0 + 360 ≤ w.r (i+1) := by
    obtain ⟨him,k,ha,hb⟩ := Finset.mem_filter.mp hi
    let z := k + w.shift i
    have he : w.r i < w.r 0 + (z : ℝ)*360 ∧ w.r 0 + (z : ℝ)*360 ≤ w.r (i+1) := by
      simp only [z, Int.cast_add]
      exact ⟨by linarith [w.sep i], by linarith [w.stop i]⟩
    have h1 : (0:ℝ) < z := by linarith [hm.monotone (Nat.zero_le i)]
    have h2 : (z:ℝ) < 2 := by
      linarith [hm.monotone (show i+1 ≤ m from Finset.mem_range.mp him)]
    have hz : z = 1 := by
      have : 0 < z := by exact_mod_cast h1
      have : z < 2 := by exact_mod_cast h2
      omega
    simpa [hz] using he
  apply Finset.card_le_one.mpr
  intro i hi j hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (not_lt_of_ge ((hcross i hi).2.trans (hm.monotone h)) (hcross j hj).1)
  · exact h
  · exact False.elim (not_lt_of_ge ((hcross j hj).2.trans (hm.monotone h)) (hcross i hi).1)

end ParallelPlanes
