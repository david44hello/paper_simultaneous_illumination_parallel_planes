-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.MixedBound

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {F : Set Plane}

theorem mark_region (h : InSquare B K) {c : Z} (hm : LargeMark B K c) :
    HardRegion B (locus K c) :=
  ⟨h.1.1.isCompact.of_isClosed_subset (core_locus h c).2 (locus_subset h c),locus_subset h c,hm⟩

namespace FanChain

variable (hf : FanChain B k a v)
include hf

theorem mark_side (hr : HardRegion B F) (i : ℕ) :
    ∃ p ∈ F, p ∈ sideAt B (a i) := by
  by_contra! hn
  have hd := Set.disjoint_left.mpr hn
  obtain ⟨x,hx⟩ := fixed_opposite hf.body hr hd
  have hh := hf.side (i+k)
  rw [hf.shift] at hh
  change (sideAt B (a i+180)).Nontrivial at hh
  rw [hx.self_of_nhds] at hh
  exact Set.subsingleton_singleton.not_nontrivial hh

theorem mark_body (hk : 3 ≤ k) (hc : Convex ℝ F) (hr : HardRegion B F) :
    IsConvexBody F := by
  have get (i : ℕ) : ∃ j, (j = i ∨ j = i+k) ∧ v j ∈ F := by
    rcases hf.hard_column hr i with h|h
    · exact ⟨i,.inl rfl,h⟩
    exact ⟨i+k,.inr rfl,h⟩
  obtain ⟨i,hi,h1⟩ := get 0
  obtain ⟨j,hj,h2⟩ := get 1
  obtain ⟨l,hl,h3⟩ := get 2
  have ne (m n : ℕ) (hm : m < 2*k) (hn : n < 2*k) (he : m ≠ n) : v m ≠ v n := by
    rcases lt_or_gt_of_ne he with h|h
    · exact hf.distinctWithin h (by omega)
    exact Ne.symm (hf.distinctWithin h (by omega))
  refine ⟨hc,hr.1,three_interior hf.body.convex hc (hf.vertex i) (hf.vertex j) (hf.vertex l)
    (ne _ _ ?_ ?_ ?_) (ne _ _ ?_ ?_ ?_) (ne _ _ ?_ ?_ ?_) h1 h2 h3⟩ <;> omega

theorem low_witness (hr : HardRegion B F) {i : ℕ} {q : ℝ}
    (h1 : a (i+1) < q) (h2 : q < a (i+2)) :
    ∃ p ∈ F, leftForm q p ≤ leftForm q (v (i+2)) := by
  have hk := hf.count
  obtain ⟨p,hp,hp'⟩ := hf.mark_side hr (i+2)
  obtain ⟨s,hs,he⟩ := hf.backward (i+1) hp'
  refine ⟨p,hp,?_⟩
  rw [he,map_add,map_smul,smul_eq_mul]
  apply add_le_of_nonpos_right
  have hh : a (i+2) < a (i+1)+180 := hf.short (by omega)
  exact mul_nonpos_of_nonpos_of_nonneg hs (fan_pos h2 (by linarith)).le

theorem low_strict (hr : HardRegion B F) {i : ℕ} {q : ℝ}
    (h1 : a (i+1) < q) (h2 : q < a (i+2)) (he : leftForm q (v i) < leftForm q (v (i+2))) :
    ∃ p ∈ F, leftForm q p < leftForm q (v (i+2)) := by
  have hk := hf.count
  obtain ⟨p,hp,hp'⟩ := hf.mark_side hr (i+1)
  obtain ⟨s,hs,hs'⟩ := hf.forward i hp'
  refine ⟨p,hp,lt_of_le_of_lt ?_ he⟩
  rw [hs',map_add,map_smul,smul_eq_mul]
  have hh : a (i+2) < a (i+1)+180 := hf.short (by omega)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs (fan_neg h1 (h2.trans hh)).le)

end FanChain

end ParallelPlanes
