-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Grid

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n t : ℕ} {x : ℤ → ℝ} {y : Fin n → ℕ}

def midGap (x : ℤ → ℝ) (j : ℤ) := (x j + x (j+1))/2

theorem grid_represent (hx : CyclicGrid n x) (j : ℤ) :
    ∃ (i : Fin n) (m : ℤ), j = (i.val : ℤ) + m*n := by
  have hn : 0 < (n : ℤ) := by have := hx.pos; omega
  have h0 := Int.emod_nonneg j hn.ne'
  have h1 := Int.emod_lt_of_pos j hn
  refine ⟨⟨(j%n).toNat,by omega⟩,j/n,?_⟩
  simp only [Int.toNat_of_nonneg h0]
  rw [mul_comm]
  exact (Int.emod_add_mul_ediv j n).symm

theorem grid_mid (hx : CyclicGrid n x) (i : Fin n) (m : ℤ) :
    midGap x (i.val + m*n) = gridSample n x i + m*360 := by
  unfold midGap gridSample
  rw [show (i.val : ℤ) + m*n + 1 = (i.val+1 : ℤ) + m*n by ring,hx.shift,hx.shift]
  ring

theorem mid_bounds (hx : CyclicGrid n x) (j : ℤ) :
    x j < midGap x j ∧ midGap x j < x (j+1) := by
  have hh := hx.strict (show j < j+1 by omega)
  unfold midGap
  constructor <;> linarith

theorem grid_two (hx : CyclicGrid n x) {p q : ℝ} (j : ℤ)
    (hp : p < midGap x j) (hq : midGap x (j+1) < q) :
    TwoSamples (gridSample n x) p q := by
  obtain ⟨u,r,hr⟩ := grid_represent hx j
  obtain ⟨v,s,hs⟩ := grid_represent hx (j+1)
  have hne : u ≠ v := by
    rintro rfl
    have h1 : (s-r) * (n : ℤ) = 1 := by linarith
    have hn := hx.pos
    have hp : 0 < (n : ℤ) := by omega
    rcases le_or_gt (s-r) 0 with h|h
    · have := mul_nonpos_of_nonpos_of_nonneg h hp.le
      omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ s-r by omega) hp.le
      omega
  have hlt := (mid_bounds hx j).2.trans (mid_bounds hx (j+1)).1
  exact ⟨u,v,hne,⟨r,by rw [← grid_mid hx,← hr]; exact hp,
    by rw [← grid_mid hx,← hr]; exact hlt.trans hq⟩,
    s,by rw [← grid_mid hx,← hs]; exact hp.trans hlt,
    by rw [← grid_mid hx,← hs]; exact hq⟩

theorem grid_semi_two (hx : CyclicGrid n x) (hs : ∀ j, x (j+2) < x j + 180)
    (p : ℝ) : TwoSamples (gridSample n x) p (p+180) := by
  obtain ⟨j,hj,hj'⟩ := hx.bracket p
  rcases lt_or_ge p (midGap x j) with h|h
  · apply grid_two hx j h
    have hm := (mid_bounds hx (j+1)).2
    rw [show j+1+1 = j+2 by ring] at hm
    linarith [hs j]
  apply grid_two hx (j+1) (hj'.trans (mid_bounds hx (j+1)).1)
  have h1 := hs (j+1)
  rw [show j+1+1 = j+2 by ring]
  rw [show j+1+2 = j+2+1 by ring] at h1
  unfold midGap at *
  linarith [hs j]

theorem grid_semi_one (hx : CyclicGrid n x) (hs : ∀ j, x (j+1) < x j + 180)
    (p : ℝ) : ∃ i, OpenArc p (p+180) (gridSample n x i) := by
  obtain ⟨j,hj,hj'⟩ := hx.bracket p
  suffices ∃ k, p < midGap x k ∧ midGap x k < p+180 by
    obtain ⟨k,hk,hk'⟩ := this
    obtain ⟨i,m,hm⟩ := grid_represent hx k
    rw [hm,grid_mid hx] at hk hk'
    exact ⟨i,m,hk,hk'⟩
  rcases lt_or_ge p (midGap x j) with h|h
  · exact ⟨j,h,by linarith [hs j,(mid_bounds hx j).2]⟩
  refine ⟨j+1,hj'.trans (mid_bounds hx (j+1)).1,?_⟩
  unfold midGap at *
  linarith [hs j,hs (j+1)]

end ParallelPlanes
