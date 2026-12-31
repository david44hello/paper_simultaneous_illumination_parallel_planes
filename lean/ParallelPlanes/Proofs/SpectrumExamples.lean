-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.GridCode

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem equal_3 {t : ℕ} (ht : 1 ≤ t) : Occurs t 3 3 := by
  exact code_equal (n := 3) ![0,120,240] ![0,0,0]
    (by decide) ht (by decide +kernel)

theorem equal_4 {t : ℕ} (ht : 1 ≤ t) : Occurs t 4 4 := by
  exact code_equal (n := 4) ![0,90,180,270] ![0,0,0,0]
    (by decide) ht (by decide +kernel)

theorem equal_5 {t : ℕ} (ht : 2 ≤ t) : Occurs t 5 5 := by
  exact code_equal (n := 5) ![0,60,120,180,240] ![0,1,0,1,0]
    (by decide) ht (by decide +kernel)

theorem equal_6 {t : ℕ} (ht : 2 ≤ t) : Occurs t 6 6 := by
  exact code_equal (n := 6) ![0,60,120,180,240,300] ![0,1,0,1,0,1]
    (by decide) ht (by decide +kernel)

theorem equal_7 {t : ℕ} (ht : 3 ≤ t) : Occurs t 7 7 := by
  exact code_equal (n := 7) ![0,45,90,180,225,270,315] ![0,1,0,2,0,1,2]
    (by decide) ht (by decide +kernel)

theorem equal_9 {t : ℕ} (ht : 4 ≤ t) : Occurs t 9 9 := by
  exact code_equal (n := 9) ![0,60,90,120,180,210,240,300,330] ![0,1,2,0,3,1,0,2,3]
    (by decide) ht (by decide +kernel)

theorem gap_2 {t : ℕ} (ht : 1 ≤ t) : Occurs t 2 3 := by
  exact code_gap (n := 5) ![0,72,144,216,288] ![0,0,0,0,0]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_3 {t : ℕ} (ht : 2 ≤ t) : Occurs t 3 4 := by
  exact code_gap (n := 7) ![0,60,120,180,225,270,315] ![0,0,1,0,1,0,1]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_4 {t : ℕ} (ht : 3 ≤ t) : Occurs t 4 5 := by
  exact code_gap (n := 9) ![0,40,80,120,160,200,240,280,320] ![0,1,2,0,1,2,0,1,2]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_5 {t : ℕ} (ht : 4 ≤ t) : Occurs t 5 6 := by
  exact code_gap (n := 11) ![0,30,60,120,150,180,210,240,270,300,330] ![0,1,2,0,1,2,3,0,1,2,3]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_6 {t : ℕ} (ht : 6 ≤ t) : Occurs t 6 7 := by
  exact code_gap (n := 13) ![0,30,60,84,120,150,180,204,216,240,270,324,336] ![0,1,4,3,0,2,5,1,4,0,3,2,5]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_7 {t : ℕ} (ht : 7 ≤ t) : Occurs t 7 8 := by
  exact code_gap (n := 15) ![0,30,60,84,96,120,150,180,204,216,240,270,300,324,336] ![0,1,4,3,6,0,2,5,1,4,0,3,6,2,5]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_8 {t : ℕ} (ht : 8 ≤ t) : Occurs t 8 9 := by
  exact code_gap (n := 17) ![0,30,60,72,84,96,120,150,180,204,216,228,240,270,300,324,336] ![0,1,4,7,3,6,0,2,5,1,4,7,0,3,6,2,5]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_9 {t : ℕ} (ht : 9 ≤ t) : Occurs t 9 10 := by
  exact code_gap (n := 19) ![0,30,60,72,84,96,120,150,180,192,204,216,228,240,270,300,324,336,348] ![0,1,4,7,3,6,0,2,5,8,1,4,7,0,3,6,2,5,8]
    (by decide) (by decide) ht (by decide +kernel)

theorem gap_10 {t : ℕ} (ht : 10 ≤ t) : Occurs t 10 11 := by
  exact code_gap (n := 21) ![0,30,60,72,84,96,108,120,150,180,192,204,216,228,240,270,300,312,324,336,348] ![0,1,4,7,3,6,9,0,2,5,8,1,4,7,0,3,6,9,2,5,8]
    (by decide) (by decide) ht (by decide +kernel)

theorem equal_examples {t s : ℕ} (ht : 1 ≤ t) (hs : 3 ≤ s) (hu : s ≤ planarValue t) :
    Occurs t s s := by
  unfold planarValue at hu
  by_cases h : s ≤ t+s/2
  · obtain ⟨x,hx,c,hc⟩ := regular_grid hs h (le_refl 1) (by omega)
    exact grid_equal hx hc
  have he : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 9 := by split_ifs at hu <;> omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact equal_3 ht
  · exact equal_4 ht
  · exact equal_5 (by split_ifs at hu <;> omega)
  · exact equal_6 (by split_ifs at hu <;> omega)
  · exact equal_7 (by split_ifs at hu <;> omega)
  · exact equal_9 (by split_ifs at hu <;> omega)

theorem gap_examples {t s : ℕ} (ht : 1 ≤ t) (hs : 2 ≤ s) (hu : s < threshold t) :
    Occurs t s (s+1) := by
  unfold threshold at hu
  by_cases h : s+1 ≤ t
  · obtain ⟨x,hx,c,hc⟩ := regular_grid (n := 2*s+1) (t := t) (k := 2)
      (by omega) (by omega) (by omega) (by omega)
    exact grid_gap hx rfl hc
  have he : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 :=
    by split_ifs at hu <;> omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gap_2 (by split_ifs at hu <;> omega)
  · exact gap_3 (by split_ifs at hu <;> omega)
  · exact gap_4 (by split_ifs at hu <;> omega)
  · exact gap_5 (by split_ifs at hu <;> omega)
  · exact gap_6 (by split_ifs at hu <;> omega)
  · exact gap_7 (by split_ifs at hu <;> omega)
  · exact gap_8 (by split_ifs at hu <;> omega)
  · exact gap_9 (by split_ifs at hu <;> omega)
  · exact gap_10 (by split_ifs at hu <;> omega)

theorem spectrum_examples {t s m : ℕ} (ht : 1 ≤ t) (h : Spectrum t s m) : Occurs t s m := by
  rcases h with ⟨hs,hu,rfl⟩|⟨hs,hu,rfl⟩
  · exact equal_examples ht hs hu
  exact gap_examples ht hs hu

end ParallelPlanes
