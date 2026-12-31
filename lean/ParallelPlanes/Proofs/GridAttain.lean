-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.GridSamples

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n t : ℕ} {x : ℤ → ℝ} {y : Fin n → ℕ}

theorem grid_index (hx : CyclicGrid n x) {i j : Fin n} {m r : ℤ}
    (he : (i.val : ℤ) + m*n = (j.val : ℤ) + r*n) : i = j := by
  have hn : 0 ≤ (n : ℤ) := by positivity
  rcases lt_trichotomy m r with h|h|h
  · have := mul_le_mul_of_nonneg_right (show m+1 ≤ r by omega) hn
    rw [add_mul,one_mul] at this
    omega
  · subst r
    exact Fin.ext (by omega)
  · have := mul_le_mul_of_nonneg_right (show r+1 ≤ m by omega) hn
    rw [add_mul,one_mul] at this
    omega

theorem grid_bounds (hx : CyclicGrid n x) {i : Fin n} {j : ℤ} {k : ℕ} {q : ℝ}
    (hj : x j ≤ q) (hj' : q < x (j+1))
    (h : OpenArc (gridStart n x i) (gridStop n x k i) q) :
    ∃ m : ℤ, (i.val : ℤ) + m*n ≤ j ∧ j < (i.val : ℤ) + m*n+k := by
  obtain ⟨m,h1,h2⟩ := h
  unfold gridStart at h1
  unfold gridStop at h2
  refine ⟨-m,?_⟩
  have h3 : x (i.val + -m*n) < x (j+1) := by
    rw [hx.shift,Int.cast_neg]
    linarith
  have h4 : x j < x ((i.val : ℤ) + k + -m*n) := by
    rw [hx.shift,Int.cast_neg]
    linarith
  have h5 := hx.strict.lt_iff_lt.mp h3
  have h6 := hx.strict.lt_iff_lt.mp h4
  omega

theorem grid_two_hits (hx : CyclicGrid n x) (q : ℝ) :
    ∃ i j : Fin n, ∀ k, OpenArc (gridStart n x k) (gridStop n x 2 k) q → k = i ∨ k = j := by
  obtain ⟨z,hz,hz'⟩ := hx.bracket q
  obtain ⟨i,m,hi⟩ := grid_represent hx z
  obtain ⟨j,r,hj⟩ := grid_represent hx (z-1)
  refine ⟨i,j,?_⟩
  intro k hk
  obtain ⟨s,hs,hs'⟩ := grid_bounds hx hz hz' hk
  by_cases he : (k.val : ℤ) + s*n = z
  · exact .inl (grid_index hx (he.trans hi))
  exact .inr (grid_index hx ((show (k.val : ℤ) + s*n = z-1 by omega).trans hj))

theorem grid_short {k : ℕ} (hx : CyclicGrid n x) {c : Fin n → Fin t}
    (hc : ArcColors (gridStart n x) (gridStop n x k) c) (j : ℤ) :
    x (j+k) < x j + 180 := by
  obtain ⟨i,m,rfl⟩ := grid_represent hx j
  have h := (hc.1 i).2
  unfold gridStart gridStop at h
  rw [show (i.val : ℤ)+m*n+k = (i.val : ℤ)+k+m*n by ring,hx.shift,hx.shift]
  linarith

theorem grid_gap {s : ℕ} {c : Fin n → Fin t} (hx : CyclicGrid n x) (hs : n = 2*s+1)
    (hc : ArcColors (gridStart n x) (gridStop n x 2) c) : Occurs t s (s+1) := by
  obtain ⟨C,hC⟩ := realize_arcs hc
  refine traces_gap hC hs (gridSample n x) ?_ (grid_semi_two hx ?_) (grid_two_hits hx)
  · intro i
    apply grid_two hx (i.val : ℤ) (mid_bounds hx _).1
    unfold gridStop
    convert (mid_bounds hx ((i.val : ℤ)+1)).2 using 2
    norm_num
    ring_nf
  · intro j
    simpa using grid_short hx hc j

theorem grid_equal {c : Fin n → Fin t} (hx : CyclicGrid n x)
    (hc : ArcColors (gridStart n x) (gridStop n x 1) c) : Occurs t n n := by
  obtain ⟨C,hC⟩ := realize_arcs hc
  refine traces_equal hC (gridSample n x) ?_ (grid_semi_one hx ?_) ?_
  · intro i
    have h := mid_bounds hx (i.val : ℤ)
    refine ⟨0,?_⟩
    simpa [gridSample,midGap,gridStart,gridStop] using h
  · intro j
    simpa using grid_short hx hc j
  · intro q i j hi hj
    obtain ⟨p,hp,hp'⟩ := hx.bracket q
    obtain ⟨m,hm,hm'⟩ := grid_bounds hx hp hp' hi
    obtain ⟨r,hr,hr'⟩ := grid_bounds hx hp hp' hj
    exact grid_index hx (m := m) (r := r) (by omega)

end ParallelPlanes
