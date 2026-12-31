-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanArc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

namespace FanChain

variable (h : FanChain B k a v)
include h

private theorem cross_angle (i : ℕ) :
    ∃ q, a (i+1) < q ∧ q < a (i+2) ∧ leftForm q (v i) = leftForm q (v (i+2)) := by
  let f (q : ℝ) := leftForm q (v (i+2)) - leftForm q (v i)
  have hk := h.count
  have h1 := h.inc (i+1).lt_succ_self
  have h2 : a (i+2) < a (i+1)+180 := h.short (by omega)
  have hp : 0 < f (a (i+1)) := by
    unfold f
    rw [side_eq (h.right i) (h.left (i+1))]
    exact sub_pos.mpr (h.ordered (by omega) h1 h2)
  have hn : f (a (i+2)) < 0 := by
    obtain ⟨r,hr,he⟩ := h.step i
    unfold f
    rw [← side_eq (h.right (i+1)) (h.left (i+2)),he,map_add,map_smul,smul_eq_mul]
    linarith [mul_neg_of_pos_of_neg hr (fan_neg h1 h2)]
  have hf : Continuous f := by
    unfold f
    simp only [leftForm,LinearMap.coe_mk,AddHom.coe_mk,unitVecDeg,degToRad]
    fun_prop
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc' h1.le hf.continuousOn ⟨hn.le,hp.le⟩
  refine ⟨q,lt_of_le_of_ne hq.1 (fun he => hp.ne (he.symm ▸ hq'.symm)),
    lt_of_le_of_ne hq.2 (fun he => hn.ne (he ▸ hq')), (sub_eq_zero.mp hq').symm⟩

variable (hs : InSquare B K) (hc : EdgeContacts B K)
include hs hc

theorem extend_arc {i : ℕ} {q : ℝ} (hl : a (i+1) < q) (hr : q < a (i+2))
    (h1 : leftForm q (v i) ≤ leftForm q (v (i+2)))
    (h2 : leftForm q (v (i+k)) ≤ leftForm q (v (i+k+2))) :
    Steer B K a (i+2) (i+k) := by
  have hk := h.count
  have ht : a (i+k+1) < q+180 := by
    rw [show i+k+1=i+1+k by omega,h.shift]; linarith
  have hh := (h.inc (show i+k < i+k+1 by omega)).trans ht
  exact h.steer_arc hs hc (hr.trans (h.inc (by omega))) hh h1
    (h.ordered (by omega) hr ((h.inc.monotone (by omega)).trans_lt hh)).le
    (h.ordered (by omega) (hr.trans (h.inc (by omega))) ht).le h2

/-- The short diagonal through the first three vertices gives a direction
which works for at least one of the two opposite starting positions. -/
theorem opposite_arcs (i : ℕ) : Steer B K a (i+2) (i+k) ∨ Steer B K a (i+k+2) (i+k+k) := by
  obtain ⟨q,hl,hr,he⟩ := h.cross_angle i
  rcases le_total (leftForm q (v (i+k))) (leftForm q (v (i+k+2))) with ht|ht
  · exact .inl (h.extend_arc hs hc hl hr he.le ht)
  right
  apply h.extend_arc hs hc (q := q+180)
  · rw [show i+k+1=i+1+k by omega,h.shift]; linarith
  · rw [show i+k+2=i+2+k by omega,h.shift]; linarith
  · simpa only [fan_half,LinearMap.neg_apply,neg_le_neg_iff] using ht
  rw [show i+k+k+2=i+2+2*k by omega,show i+k+k=i+2*k by omega,
    h.periodic,h.periodic,fan_half,LinearMap.neg_apply,LinearMap.neg_apply,he]

end FanChain

end ParallelPlanes
