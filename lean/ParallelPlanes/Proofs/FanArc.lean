-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanCore
public import ParallelPlanes.Proofs.RouteCombine

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

/-- All closed sides from vertex i to vertex j can reach the full square
region by translation in a single direction. -/
def Steer (B : Set Plane) (K : Set (Space 2)) (a : ℕ → ℝ) (i j : ℕ) :=
  ∃ u : Plane, u ≠ 0 ∧ ∀ m, i < m → m ≤ j →
    ∀ w ∈ sideAt B (a m), OnRoute (FullCore B K) u w

namespace FanChain

variable (h : FanChain B k a v)
include h

theorem rising {i j : ℕ} {q : ℝ} (hij : i ≤ j) (hl : q < a (i+1)) (hr : a j < q+180) :
    leftForm q (v i) ≤ leftForm q (v j) := by
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  exact (h.ordered hlt hl hr).le

theorem side_rise {i m j : ℕ} {q : ℝ} (him : i < m) (hmj : m ≤ j)
    (hl : q < a (i+1)) (hr : a j < q+180) {w : Plane} (hw : w ∈ sideAt B (a m)) :
    leftForm q (v i) ≤ leftForm q w ∧ leftForm q w ≤ leftForm q (v j) := by
  cases m with
  | zero => omega
  | succ m =>
    have h1 := hl.trans_le (h.inc.monotone (show i+1 ≤ m+1 by omega))
    have h2 := (h.inc.monotone hmj).trans_lt hr
    have hpos := fan_pos h1 h2
    obtain ⟨r,hr',he⟩ := h.forward m hw
    obtain ⟨s,hs,he'⟩ := h.backward m hw
    refine ⟨(h.rising (by omega : i ≤ m) hl ((h.inc m.lt_succ_self).trans h2)).trans ?_,
      le_trans ?_ (h.rising hmj (h1.trans (h.inc (m+1).lt_succ_self)) hr)⟩
    · rw [he,map_add,map_smul,smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg hr' hpos.le)
    rw [he',map_add,map_smul,smul_eq_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hs hpos.le)

variable (hs : InSquare B K) (hc : EdgeContacts B K)
include hs hc

theorem steer_arc {i j : ℕ} {q : ℝ}
    (hl : q < a (i+3)) (hr : a j < q + 180)
    (h1 : leftForm q (v i) ≤ leftForm q (v (i+2)))
    (h2 : leftForm q (v (i+1)) ≤ leftForm q (v (i+2)))
    (h3 : leftForm q (v j) ≤ leftForm q (v (j+1)))
    (h4 : leftForm q (v j) ≤ leftForm q (v (j+2))) :
    Steer B K a (i+2) j := by
  obtain ⟨p,hp,hp'⟩ := h.depth_level hs hc i _ h1 h2 le_rfl
  obtain ⟨z,hz,hz'⟩ := h.depth_upper hs hc j _ le_rfl h3 h4
  refine ⟨-unitVecDeg q,neg_ne_zero.mpr (fan_unit q),?_⟩
  intro m him hmj w hw
  obtain ⟨hw1,hw2⟩ := h.side_rise him hmj hl hr hw
  exact route_level (core_convex hs) (fun _ hx => hx.1)
    (hl.trans_le (h.inc.monotone (by omega))) ((h.inc.monotone hmj).trans_lt hr)
    hp hz hw (hp'.trans hw1) (hw2.trans hz')

theorem short_arc (i : ℕ) : Steer B K a (i+2) (i+k-1) := by
  have hk := h.count
  have hl := h.inc (show i+1 < i+2 by omega)
  have hr : a (i+k) < a (i+1)+180 := h.short (by omega)
  apply h.steer_arc hs hc (q := a (i+1)) (h.inc (by omega)) (h.short (by omega))
  · have he := side_eq (h.right i) (h.left (i+1))
    rw [he]
    exact (h.ordered (by omega) hl (h.short (by omega))).le
  · exact (h.ordered (by omega) hl (h.short (by omega))).le
  · exact (h.ordered (by omega) (h.inc (by omega)) (h.short (by omega))).le
  · have he := side_eq (h.right (i+k)) (h.left (i+k+1))
    rw [show i+k+1=i+1+k by omega,h.shift,fan_half,LinearMap.neg_apply,LinearMap.neg_apply] at he
    rw [show i+k-1+2=i+1+k by omega, ← neg_inj.mp he]
    exact (h.ordered (by omega) (h.inc (by omega)) hr).le

end FanChain

end ParallelPlanes
