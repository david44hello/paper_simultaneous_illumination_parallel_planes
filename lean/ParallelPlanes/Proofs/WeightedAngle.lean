-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LargeRegion

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {F : Set Plane}

def Brackets (F : Set Plane) (q : ℝ) (x : Plane) :=
  (∃ p ∈ F, leftForm q p ≤ leftForm q x) ∧ (∃ p ∈ F, leftForm q x ≤ leftForm q p)

namespace FanChain

variable (hf : FanChain B k a v)
include hf

private theorem reverse_angle (i : ℕ) :
    ∃ q, a (i+1) < q ∧ q < a (i+2) ∧ leftForm q (v (i+2)) < leftForm q (v i) := by
  have hk := hf.count
  have h1 := hf.inc (i+1).lt_succ_self
  have he : leftForm (a (i+2)) (v (i+2)) < leftForm (a (i+2)) (v i) := by
    obtain ⟨r,hr,he⟩ := hf.step i
    rw [← side_eq (hf.right (i+1)) (hf.left (i+2)),he,map_add,map_smul,smul_eq_mul]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr (fan_neg h1 (hf.short (by omega))))
  have hh : a (i+2) ∈ closure (Ioo (a (i+1)) (a (i+2))) := by
    rw [closure_Ioo h1.ne]
    exact right_mem_Icc.mpr h1.le
  have ho : IsOpen {q | leftForm q (v (i+2)) < leftForm q (v i)} := by
    apply isOpen_lt <;> simp only [leftForm,LinearMap.coe_mk,AddHom.coe_mk,unitVecDeg,degToRad] <;>
      fun_prop
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp hh _ ho he
  exact ⟨q,hq'.1,hq'.2,hq⟩

theorem mark_angle (hr : HardRegion B F) (i : ℕ) :
    ∃ q, a (i+1) < q ∧ q < a (i+2) ∧
      (∃ p ∈ F, leftForm q p < leftForm q (v (i+2))) ∧
      (∃ p ∈ F, leftForm q (v (i+k)) < leftForm q p) := by
  have hk := hf.count
  rcases hf.hard_column hr (i+1) with h|h
  · obtain ⟨t,h1,h2,he⟩ := hf.reverse_angle (i+k)
    let q := t-180
    rw [show i+k+1=i+1+k by omega,hf.shift] at h1
    rw [show i+k+2=i+2+k by omega,hf.shift] at h2
    have hq : q < a (i+2) := by unfold q; linarith
    have hq' : a (i+1) < q := by unfold q; linarith
    have hh : a (i+2) < a (i+1)+180 := hf.short (by omega)
    refine ⟨q,hq',hq,⟨_,h,hf.ordered (by omega) hq (by linarith)⟩,?_⟩
    obtain ⟨p,hp,hp'⟩ := hf.mark_side hr (i+k+2)
    obtain ⟨r,hr',he'⟩ := hf.backward (i+k+1) hp'
    have hl : leftForm t p < leftForm t (v (i+k)) := by
      apply lt_of_le_of_lt _ he
      rw [he',map_add,map_smul,smul_eq_mul]
      have ha : a (i+k+1+1) = a (i+2)+180 := by rw [show i+k+1+1=i+2+k by omega,hf.shift]
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg hr' (fan_pos (by linarith) (by linarith)).le)
    rw [show t=q+180 by dsimp [q]; ring,fan_half,LinearMap.neg_apply,LinearMap.neg_apply,
      neg_lt_neg_iff] at hl
    exact ⟨p,hp,hl⟩
  obtain ⟨q,h1,h2,he⟩ := hf.run_angle i
  refine ⟨q,h1,h2,hf.low_strict hr h1 h2 he,_,h,?_⟩
  rw [show i+1+k=i+k+1 by omega]
  apply hf.ordered (by omega) (h2.trans (hf.inc (by omega)))
  rw [show i+k+1=i+1+k by omega,hf.shift]; linarith

theorem run_brackets (hr : HardRegion B F) {i m : ℕ} {q : ℝ}
    (h1 : a (i+1) < q) (h2 : q < a (i+2)) (hl : i+2 ≤ m) (hh : m ≤ i+k) :
    Brackets F q (v m) := by
  have hk := hf.count
  have ht : a (i+k+1) < q+180 := by
    rw [show i+k+1=i+1+k by omega,hf.shift]; linarith
  obtain ⟨x,hx,hx'⟩ := hf.low_witness hr h1 h2
  obtain ⟨y,hy,hy'⟩ := hf.mark_side hr (i+k+1)
  obtain ⟨r,hr',he⟩ := hf.forward (i+k) hy'
  have hv : leftForm q (v (i+k)) ≤ leftForm q y := by
    rw [he,map_add,map_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg hr'
      (fan_pos (h2.trans (hf.inc (by omega))) ht).le)
  have inc (j l : ℕ) (hj : i+2 ≤ j) (hjl : j ≤ l) (hl' : l ≤ i+k) :=
    hf.rising hjl (h2.trans (hf.inc (by omega))) ((hf.inc (by omega)).trans ht)
  exact ⟨⟨x,hx,hx'.trans (inc _ _ le_rfl hl hh)⟩,y,hy,(inc _ _ hl hh le_rfl).trans hv⟩

end FanChain

end ParallelPlanes
