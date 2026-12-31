-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanChain
public import ParallelPlanes.Proofs.FanSupport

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

private theorem support_block (i : ℕ) {x : Plane} {g : Plane →ₗ[ℝ] ℝ}
    (hg : IsOutwardNormal B x g) :
    ∃ m q r, i < m ∧ m ≤ i+2*k ∧ a m ≤ q ∧ q < a (m+1) ∧
      0 < r ∧ (∀ u, g u = -r * leftForm q u) ∧ x ∈ sideAt B (a m) ∧
      (a m < q → x ∈ sideAt B (a (m+1))) := by
  obtain ⟨p,_,r,hr,he⟩ := support_angle g hg.2.1
  obtain ⟨q,hq,hq',_,heq⟩ := fan_wrap B (a (i+1)) p
  have hhigh : q < a (i+1+2*k) := by rw [h.turn]; exact hq'
  have hex : ∃ n, q < a n := ⟨_,hhigh⟩
  let n := Nat.find hex
  have hn : q < a n := Nat.find_spec hex
  have hn' : n ≤ i+1+2*k := Nat.find_min' hex hhigh
  have hlo := h.inc.lt_iff_lt.mp (hq.trans_lt hn)
  let m := n-1
  have hm : m+1=n := by unfold m; omega
  have hl : a m ≤ q := le_of_not_gt (fun hgt => by
    have : n ≤ m := Nat.find_min' hex hgt
    omega)
  rw [← hm] at hn
  have hx : x ∈ sideAt B q := by
    refine ⟨hg.1,fun y hy => ?_⟩
    have hlt := hg.2.2 _ hy
    rw [he y,he x,neg_mul,neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ hr] at hlt
    rwa [heq]
  have hu : a m < q → x = v m := by
    intro hlt
    by_contra hne
    exact h.gap m q hlt hn ⟨x,hx,v m,h.meet m q ⟨hl,hn.le⟩,hne⟩
  refine ⟨m,q,r,by omega,by omega,hl,hn,hr,fun u => by rw [heq,he],?_,?_⟩
  · rcases hl.eq_or_lt with he'|hlt
    · rwa [he']
    rw [hu hlt]; exact h.left m
  intro hlt
  rw [hu hlt]
  exact h.right m

theorem boundary_side (i : ℕ) {x : Plane} (hx : x ∈ frontier B) :
    ∃ m, i < m ∧ m ≤ i+2*k ∧ x ∈ sideAt B (a m) := by
  obtain ⟨_,hg⟩ := boundary_support h.body hx
  obtain ⟨m,_,_,hm,hm',_,_,_,_,hx',_⟩ := h.support_block i hg
  exact ⟨m,hm,hm',hx'⟩

/-- The portion missed by any k consecutive closed sides has a common
inward direction. This includes points on the remaining open edges. -/
theorem remaining_direction (i : ℕ) :
    ∃ u, ∀ x ∈ B, (∀ m, i < m → m ≤ i+k → x ∉ sideAt B (a m)) →
        Illuminates B u x := by
  obtain ⟨t,hl,hr⟩ := exists_between (h.inc (show i+2*k < i+k+1+k by omega))
  rw [h.shift] at hr
  refine ⟨unitVecDeg t,?_⟩
  intro x hx hm
  by_cases hi : x ∈ interior B
  · exact illuminates_of_mem_interior (fan_unit _) hi
  have hf : x ∈ frontier B := by rw [h.body.frontier_eq_sdiff]; exact ⟨hx,hi⟩
  apply (illuminates_iff_forall_outwardNormal_neg h.body hf (fan_unit _)).mpr
  intro g hg
  obtain ⟨m,q,r,h1,h2,h3,h4,h5,he,ha,hb⟩ := h.support_block i hg
  have hlow : i+k < m := lt_of_not_ge (fun he' => hm m h1 he' ha)
  have hhigh : q ≤ a (i+2*k) := by
    rcases h2.eq_or_lt with h'|h'
    · subst m
      apply le_of_not_gt
      intro hlt
      have hu := hb hlt
      rw [show i+2*k+1=i+1+2*k by omega,h.turn,fan_period] at hu
      have hk := h.count
      exact hm _ (by omega : i < i+1) (by omega) hu
    exact h4.le.trans (h.inc.monotone h')
  have ht := (h.inc.monotone (show i+k+1 ≤ m from hlow)).trans h3
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr h5) (fan_pos (hhigh.trans_lt hl) (by linarith))

end FanChain

end ParallelPlanes
