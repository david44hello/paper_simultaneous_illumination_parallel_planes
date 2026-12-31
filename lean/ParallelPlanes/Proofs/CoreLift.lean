-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Polygon

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem all_corners (h : InSquare B K) {p : Plane} (hi : p ∈ interior B)
    (hp : ∀ c ∈ corners, p ∈ locus K c) : p ∈ FullCore B K := by
  refine ⟨hi,?_⟩
  have horizontal (b : ℝ) (hb : b ∈ ({0,1} : Set ℝ)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (p,x,b) ∈ K := by
    have h0 : (p,0,b) ∈ K := hp _ ⟨by simp,hb⟩
    have h1 : (p,1,b) ∈ K := hp _ ⟨by simp,hb⟩
    have he := h.1.2.1.convex h0 h1 (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel _ _)
    simpa [Prod.smul_mk,Prod.mk_add_mk,← add_smul,← add_mul] using he
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have he := h.1.2.1.convex (horizontal 0 (by simp) x hx) (horizontal 1 (by simp) x hx)
    (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel _ _)
  simpa [Prod.smul_mk,Prod.mk_add_mk,← add_smul,← add_mul] using he

theorem core_convex (h : InSquare B K) : Convex ℝ (FullCore B K) := by
  intro x hx y hy r s hr hs hrs
  refine ⟨h.1.1.convex.interior hx.1 hy.1 hr hs hrs,?_⟩
  intro z hz
  have hh := h.1.2.1.convex (hx.2 z hz) (hy.2 z hz) hr hs hrs
  simpa [Prod.smul_mk,Prod.mk_add_mk,← add_smul,hrs] using hh

theorem core_locus (h : InSquare B K) (c : Z) :
    Convex ℝ (locus K c) ∧ IsClosed (locus K c) := by
  constructor
  · intro x hx y hy r s hr hs hrs
    have hh := h.1.2.1.convex (show (x,c) ∈ K from hx) (show (y,c) ∈ K from hy) hr hs hrs
    simpa [locus,Prod.smul_mk,Prod.mk_add_mk,← add_smul,hrs] using hh
  exact h.1.2.1.isClosed.preimage (continuous_id.prodMk (continuous_const (y := c)))

end ParallelPlanes
