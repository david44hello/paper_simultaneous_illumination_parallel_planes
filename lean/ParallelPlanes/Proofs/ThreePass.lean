-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.WalkCount

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem three_pass {α : Type} {A B : α → ℝ} (w : Walk A B) {m : ℕ}
    (hm : StrictMono w.r) (hs : w.r m < w.r 0 + 1080) (q : ℝ) :
    ((Finset.range m).filter (fun i => Inside (A (w.label i)) (B (w.label i)) q)).card ≤ 3 := by
  set S := (Finset.range m).filter (fun i => Inside (A (w.label i)) (B (w.label i)) q)
  have hex : ∀ i ∈ S, ∃ n : ℤ, w.r i < q + (n : ℝ) * 360 ∧ q + (n : ℝ) * 360 ≤ w.r (i + 1) := by
    intro i hi
    have hinside : Inside (A (w.label i)) (B (w.label i)) q := (Finset.mem_filter.mp hi).2
    rcases hinside with ⟨k, hk1, hk2⟩
    refine ⟨k + w.shift i, ?_, ?_⟩
    · have hsep := w.sep i
      rw [Int.cast_add]
      linarith
    · have hstop := w.stop i
      rw [Int.cast_add]
      linarith
  by_contra hcard
  have hS4 : 4 ≤ S.card := by omega
  have h0ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i0 := S.min' h0ne
  have hi0 : i0 ∈ S := Finset.min'_mem S h0ne
  let S1 := S.erase i0
  have hS1 : S1.card = S.card - 1 := Finset.card_erase_of_mem hi0
  have h1ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  let i1 := S1.min' h1ne
  have hi1_S1 : i1 ∈ S1 := Finset.min'_mem S1 h1ne
  have hi1 : i1 ∈ S := Finset.mem_of_mem_erase hi1_S1
  have h01 : i0 < i1 := lt_of_le_of_ne (Finset.min'_le S i1 hi1)
    (Ne.symm (Finset.ne_of_mem_erase hi1_S1))
  let S2 := S1.erase i1
  have hS2 : S2.card = S1.card - 1 := Finset.card_erase_of_mem hi1_S1
  have h2ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  let i2 := S2.min' h2ne
  have hi2_S2 : i2 ∈ S2 := Finset.min'_mem S2 h2ne
  have hi2_S1 : i2 ∈ S1 := Finset.mem_of_mem_erase hi2_S2
  have hi2 : i2 ∈ S := Finset.mem_of_mem_erase hi2_S1
  have h12 : i1 < i2 := lt_of_le_of_ne (Finset.min'_le S1 i2 hi2_S1)
    (Ne.symm (Finset.ne_of_mem_erase hi2_S2))
  let S3 := S2.erase i2
  have hS3 : S3.card = S2.card - 1 := Finset.card_erase_of_mem hi2_S2
  have h3ne : S3.Nonempty := Finset.card_pos.mp (by omega)
  let i3 := S3.min' h3ne
  have hi3_S3 : i3 ∈ S3 := Finset.min'_mem S3 h3ne
  have hi3_S2 : i3 ∈ S2 := Finset.mem_of_mem_erase hi3_S3
  have hi3_S1 : i3 ∈ S1 := Finset.mem_of_mem_erase hi3_S2
  have hi3 : i3 ∈ S := Finset.mem_of_mem_erase hi3_S1
  have h23 : i2 < i3 := lt_of_le_of_ne (Finset.min'_le S2 i3 hi3_S2)
    (Ne.symm (Finset.ne_of_mem_erase hi3_S3))
  obtain ⟨n0, hn0_lo, hn0_hi⟩ := hex i0 hi0
  obtain ⟨n1, hn1_lo, hn1_hi⟩ := hex i1 hi1
  obtain ⟨n2, hn2_lo, hn2_hi⟩ := hex i2 hi2
  obtain ⟨n3, hn3_lo, hn3_hi⟩ := hex i3 hi3
  have hr01 : w.r (i0 + 1) ≤ w.r i1 := hm.monotone (by omega)
  have hr12 : w.r (i1 + 1) ≤ w.r i2 := hm.monotone (by omega)
  have hr23 : w.r (i2 + 1) ≤ w.r i3 := hm.monotone (by omega)
  have hn01 : n0 < n1 := Int.cast_lt.mp (by linarith : (n0 : ℝ) < (n1 : ℝ))
  have hn12 : n1 < n2 := Int.cast_lt.mp (by linarith : (n1 : ℝ) < (n2 : ℝ))
  have hn23 : n2 < n3 := Int.cast_lt.mp (by linarith : (n2 : ℝ) < (n3 : ℝ))
  have hn03 : n0 + 3 ≤ n3 := by omega
  have hn03R : ((n0 + 3 : ℤ) : ℝ) ≤ (n3 : ℝ) := Int.cast_le.mpr hn03
  rw [Int.cast_add] at hn03R
  have h3R : ((3 : ℤ) : ℝ) = 3 := by norm_num
  rw [h3R] at hn03R
  have hr0 : w.r 0 ≤ w.r i0 := hm.monotone (Nat.zero_le i0)
  have hi3_lt : i3 < m := Finset.mem_range.mp (Finset.mem_filter.mp hi3).1
  have hrm : w.r (i3 + 1) ≤ w.r m := hm.monotone (by omega)
  linarith

end ParallelPlanes
