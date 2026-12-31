-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanChain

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

theorem sector (i : ℕ) {x : Plane} (hx : x ∈ B) :
    ∃ s t : ℝ, 0 ≤ s ∧ t ≤ 0 ∧
      x = v i + s • unitVecDeg (a (i+1)) + t • unitVecDeg (a i) := by
  have hk := h.count
  have hpos := fan_pos (h.inc i.lt_succ_self) (h.short (by omega))
  have hneg := fan_neg (h.inc i.lt_succ_self) (h.short (by omega))
  let s := (leftForm (a i) x - leftForm (a i) (v i)) / leftForm (a i) (unitVecDeg (a (i+1)))
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr ((h.left i).2 _ hx)) hpos.le
  have he : leftForm (a i) (v i + s • unitVecDeg (a (i+1))) = leftForm (a i) x := by
    rw [map_add,map_smul,smul_eq_mul]
    dsimp only [s]
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  obtain ⟨t,ht⟩ := fan_line he
  refine ⟨s,t,hs,?_,ht⟩
  have hw := (h.right i).2 _ hx
  rw [ht,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fan_zero] at hw
  exact le_of_not_gt (fun hgt => by linarith [mul_neg_of_pos_of_neg hgt hneg])

theorem peak (i : ℕ) {g : Plane →ₗ[ℝ] ℝ} (hl : 0 < g (unitVecDeg (a i)))
    (hr : g (unitVecDeg (a (i+1))) < 0) {x : Plane} (hx : x ∈ B) (hne : v i ≠ x) :
    g x < g (v i) := by
  obtain ⟨s,t,hs,ht,hx'⟩ := h.sector i hx
  have hn : 0 < s ∨ t < 0 := by
    by_contra! h'
    exact hne (by rw [hx',le_antisymm h'.1 hs,le_antisymm ht h'.2,zero_smul,zero_smul,
      add_zero,add_zero])
  rw [hx',map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases hn with h'|h'
  · linarith [mul_neg_of_pos_of_neg h' hr,mul_nonpos_of_nonpos_of_nonneg ht hl.le]
  linarith [mul_nonpos_of_nonneg_of_nonpos hs hr.le,mul_neg_of_neg_of_pos h' hl]

theorem side_contact (hct : EdgeContacts B K) {c : Z} (hc : c ∈ corners)
    (i : ℕ) {g : Plane →ₗ[ℝ] ℝ} {r : ℝ} (hg : ∀ x ∈ locus K c, g x < r)
    (hv : r ≤ g (v i)) : g (unitVecDeg (a (i+1))) < 0 := by
  obtain ⟨x,hx,hl⟩ := hct _ (side_edge h.body (h.side (i+1))) c hc
  obtain ⟨s,hs,he⟩ := h.forward i hx
  have hlt := hg x hl
  rw [he,map_add,map_smul,smul_eq_mul] at hlt
  exact lt_of_not_ge (fun hge => by linarith [mul_nonneg hs hge])

theorem side_contact_prev (hct : EdgeContacts B K) {c : Z} (hc : c ∈ corners)
    (i : ℕ) {g : Plane →ₗ[ℝ] ℝ} {r : ℝ} (hg : ∀ x ∈ locus K c, g x < r)
    (hv : r ≤ g (v (i+1))) : 0 < g (unitVecDeg (a (i+1))) := by
  obtain ⟨x,hx,hl⟩ := hct _ (side_edge h.body (h.side (i+1))) c hc
  obtain ⟨s,hs,he⟩ := h.backward i hx
  have hlt := hg x hl
  rw [he,map_add,map_smul,smul_eq_mul] at hlt
  exact lt_of_not_ge (fun hle => by linarith [mul_nonneg_of_nonpos_of_nonpos hs hle])

theorem contact_peak (hct : EdgeContacts B K) {c : Z} (hc : c ∈ corners)
    (i : ℕ) {g : Plane →ₗ[ℝ] ℝ} {r : ℝ} (hg : ∀ x ∈ locus K c, g x < r)
    (hv : r ≤ g (v i)) {x : Plane} (hx : x ∈ B) (hne : v i ≠ x) :
    g x < g (v i) := by
  have hk := h.count
  rw [← h.periodic i] at hv hne ⊢
  apply h.peak _ _ (h.side_contact hct hc _ hg hv) hx hne
  have he : i+2*k = i+2*k-1+1 := by omega
  rw [he] at hv ⊢
  exact h.side_contact_prev hct hc _ hg hv

theorem single_high (hct : EdgeContacts B K) {c : Z} (hc : c ∈ corners)
    {g : Plane →ₗ[ℝ] ℝ} {r : ℝ} (hg : ∀ x ∈ locus K c, g x < r)
    (i j : ℕ) (hi : r ≤ g (v i)) (hj : r ≤ g (v j)) : v i = v j := by
  by_contra hne
  exact lt_asymm (h.contact_peak hct hc i hg hi (h.left j).1 hne)
    (h.contact_peak hct hc j hg hj (h.left i).1 (Ne.symm hne))

end FanChain

end ParallelPlanes
