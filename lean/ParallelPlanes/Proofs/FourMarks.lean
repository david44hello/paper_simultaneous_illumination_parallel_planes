-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.UpperSix

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

private theorem square_span {F : Set Z} (hc : Convex ℝ F) (h : corners ⊆ F) : square ⊆ F := by
  have horizontal (b : ℝ) (hb : b ∈ ({0,1} : Set ℝ)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (x,b) ∈ F := by
    have h0 : (0,b) ∈ F := h ⟨by simp,hb⟩
    have h1 : (1,b) ∈ F := h ⟨by simp,hb⟩
    have he := hc h0 h1 (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel _ _)
    simpa [Prod.smul_mk,Prod.mk_add_mk,← add_mul] using he
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have he := hc (horizontal 0 (by simp) x hx) (horizontal 1 (by simp) x hx)
    (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel _ _)
  simpa [Prod.smul_mk,Prod.mk_add_mk,← add_mul] using he

theorem FanChain.four_twelve (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hm : ∀ c ∈ corners, LargeMark B K c) : illuminationNumber K ≤ 12 := by
  let D : Finset Z := {(0,0),(1,0),(0,1),(1,1)}
  have hc : D.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have he : (D : Set Z) = corners := by
    ext z
    simp only [D,corners,Set.mem_prod,Set.mem_insert_iff,Set.mem_singleton_iff,Finset.mem_coe,
      Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff]
    tauto
  obtain ⟨U,hU,hu⟩ := hf.weighted_count hk h (D := D) (fun b hb => hm b (he ▸ (show b ∈ (D : Set Z) from hb))) hc
  rw [he] at hu
  rw [← minLights_body h.1.2.1]
  refine (minLights_le_of_illuminatesSet (U := U) ?_).trans (by omega)
  intro x hx
  exact hu x ⟨(h.2 hx).1,square_span (convex_convexHull ℝ _) (subset_convexHull ℝ _) (h.2 hx).2⟩

theorem FanChain.edge_nine (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hm : LowerMarks B K) (hs : HitsSides B K) (hi : ∀ p ∈ B.extremePoints ℝ,
      (1,1) ∈ slice K p → (0,1) ∈ slice K p) (hb : illuminationNumber B ≤ 3) :
    illuminationNumber K ≤ 15 := by
  let S := {p | ∃ x : ℝ, x < 1 ∧ (p,x,1) ∈ K}
  have hc : Convex ℝ S := by
    rintro p ⟨x,hx,hx'⟩ q ⟨y,hy,hy'⟩ r s hr hs' hrs
    have hh := h.1.2.1.convex hx' hy' hr hs' hrs
    change (r • p+s • q,r*x+s*y,r*1+s*1) ∈ K at hh
    rw [mul_one,mul_one,hrs] at hh
    refine ⟨_,?_,hh⟩
    rcases hr.eq_or_lt with he|he
    · rw [← he,zero_mul,show s=1 by linarith,one_mul,zero_add]
      exact hy
    linarith [mul_lt_mul_of_pos_left hx he,mul_le_mul_of_nonneg_left hy.le hs']
  have he : B.extremePoints ℝ ⊆ S := by
    intro p hp
    obtain ⟨x,hx⟩ := (hs _ hp).2.2.2
    rcases (show x ≤ 1 from (slice_square h _ hx).1.2).eq_or_lt with he|he
    · subst x; exact ⟨0,zero_lt_one,hi p hp hx⟩
    exact ⟨x,he,hx⟩
  have hsub : B ⊆ S := by
    rw [← convexHull_extremePoints_eq h.1.1.isCompact h.1.1.convex]
    exact convexHull_min he hc
  apply hf.triple_fifteen hk h hs hb hm
  intro p hp _
  obtain ⟨x,hx,hx'⟩ := hsub hp
  exact ⟨(x,1),hx',fun heq => hx.ne (congrArg Prod.fst heq),.inr rfl⟩

end ParallelPlanes
