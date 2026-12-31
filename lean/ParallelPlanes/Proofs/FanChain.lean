-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanDual

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

structure FanChain (B : Set Plane) (k : ℕ) (a : ℕ → ℝ) (v : ℕ → Plane)
    : Prop extends PairedList B k a where
  vertex : ∀ i, v i ∈ vertSet B
  meet : ∀ i, ∀ q ∈ Icc (a i) (a (i+1)), v i ∈ sideAt B q

theorem make_chain (hb : IsConvexBody B) (hp : Paired B k) (hk : 2 ≤ k) :
    ∃ a v, FanChain B k a v := by
  obtain ⟨a,h⟩ := paired_list hb hp hk
  choose v hv ht using fun i => open_fan hb hp.1 (h.inc (Nat.lt_succ_self i)) (h.gap i)
  exact ⟨a,v,h,hv,ht⟩

namespace FanChain

variable (h : FanChain B k a v)
include h

theorem left (i : ℕ) : v i ∈ sideAt B (a i) := h.meet i _ (left_mem_Icc.mpr (h.inc i.lt_succ_self).le)
theorem right (i : ℕ) : v i ∈ sideAt B (a (i+1)) :=
  h.meet i _ (right_mem_Icc.mpr (h.inc i.lt_succ_self).le)

theorem short {i j : ℕ} (hij : j < i+k) : a j < a i + 180 := by
  rw [← h.shift]; exact h.inc hij

theorem turn (i : ℕ) : a (i+2*k) = a i + 360 := by
  rw [show i+2*k=i+k+k by omega,h.shift,h.shift]
  ring

theorem periodic (i : ℕ) : v (i+2*k) = v i := by
  have hk := h.count
  have hr := h.right (i+2*k)
  rw [show i+2*k+1=i+1+2*k by omega,h.turn,fan_period] at hr
  have hl := h.left (i+2*k)
  rw [h.turn,fan_period] at hl
  exact axis_unique (h.inc i.lt_succ_self) (h.short (by omega))
    (side_eq hl (h.left i)) (side_eq hr (h.right i))

theorem forward (i : ℕ) {p : Plane} (hp : p ∈ sideAt B (a (i+1))) :
    ∃ r : ℝ, 0 ≤ r ∧ p = v i + r • unitVecDeg (a (i+1)) := by
  obtain ⟨r,hr⟩ := fan_line (side_eq (h.right i) hp)
  have hs := (h.left i).2 _ hp.1
  have hk := h.count
  rw [hr,map_add,map_smul,smul_eq_mul] at hs
  have hpos := fan_pos (h.inc i.lt_succ_self) (h.short (by omega))
  exact ⟨r,nonneg_of_mul_nonneg_left (by linarith) hpos,hr⟩

theorem backward (i : ℕ) {p : Plane} (hp : p ∈ sideAt B (a (i+1))) :
    ∃ r : ℝ, r ≤ 0 ∧ p = v (i+1) + r • unitVecDeg (a (i+1)) := by
  obtain ⟨r,hr⟩ := fan_line (side_eq (h.left (i+1)) hp)
  have hs := (h.right (i+1)).2 _ hp.1
  have hk := h.count
  rw [hr,map_add,map_smul,smul_eq_mul] at hs
  have hneg := fan_neg (h.inc (i+1).lt_succ_self) (h.short (by omega))
  exact ⟨r,le_of_not_gt (fun hgt => by linarith [mul_neg_of_pos_of_neg hgt hneg]),hr⟩

theorem step (i : ℕ) : ∃ r : ℝ, 0 < r ∧ v (i+1) = v i + r • unitVecDeg (a (i+1)) := by
  obtain ⟨r,hr,he⟩ := h.forward i (h.left (i+1))
  refine ⟨r,lt_of_le_of_ne hr ?_,he⟩
  intro heq
  rw [← heq,zero_smul,add_zero] at he
  have eq (p) (hp : p ∈ sideAt B (a (i+1))) : p = v i := by
    obtain ⟨s,hs,hse⟩ := h.forward i hp
    obtain ⟨t,ht,hte⟩ := h.backward i hp
    rw [he, hse] at hte
    have hst := smul_left_injective ℝ (fan_unit _) (add_left_cancel hte)
    rw [hse,show s = 0 by linarith,zero_smul,add_zero]
  obtain ⟨x,hx,y,hy,hxy⟩ : (sideAt B (a (i+1))).Nontrivial := h.side _
  exact hxy ((eq x hx).trans (eq y hy).symm)

theorem ordered {i j : ℕ} {q : ℝ} (hij : i < j) (hl : q < a (i+1)) (hr : a j < q+180) :
    leftForm q (v i) < leftForm q (v j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    obtain ⟨r,hp,he⟩ := h.step i
    rw [he,map_add,map_smul,smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos hp (fan_pos hl hr))
  | succ j hj ih =>
    obtain ⟨r,hp,he⟩ := h.step j
    have hh := ih ((h.inc j.lt_succ_self).trans hr)
    rw [he,map_add,map_smul,smul_eq_mul]
    exact hh.trans (lt_add_of_pos_right _ (mul_pos hp
      (fan_pos (hl.trans_le (h.inc.monotone (by omega))) hr)))

theorem distinct {i j : ℕ} (hij : i < j) (hjk : j ≤ i+k) : v i ≠ v j := by
  let q := (a i+a (i+1))/2
  have hi := h.inc i.lt_succ_self
  have hj := h.inc.monotone hjk
  rw [h.shift] at hj
  intro he
  have hl := h.ordered (q := q) hij (by dsimp [q]; linarith) (by dsimp [q]; linarith)
  rw [he] at hl
  exact lt_irrefl _ hl

theorem distinctWithin {i j : ℕ} (hij : i < j) (hjk : j < i+2*k) : v i ≠ v j := by
  by_cases hj : j ≤ i+k
  · exact h.distinct hij hj
  rw [← h.periodic i]
  exact Ne.symm (h.distinct hjk (by omega))

end FanChain

end ParallelPlanes
