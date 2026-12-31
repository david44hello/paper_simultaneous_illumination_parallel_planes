-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TriangleArcs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

private theorem extreme_between (hs : Convex ℝ B) {p q r : Plane} (hp : p ∈ B) (hq : q ∈ B.extremePoints ℝ)
    (hr : r ∈ B) (hpq : p ≠ q) (hqr : q ≠ r) (hw : Wbtw ℝ p q r) : False := by
  have he : q ∈ (segment ℝ p r).extremePoints ℝ := by
    refine ⟨hw.mem_segment,?_⟩
    intro x hx y hy hxy
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
    obtain ⟨c,d,hc,hd,hcd,rfl⟩ := hy
    exact hq.2 (hs hp hr ha hb hab) (hs hp hr hc hd hcd) hxy
  rw [← convexHull_pair] at he
  rcases extremePoints_convexHull_subset he with h|h
  · exact hpq h.symm
  exact hqr h

theorem three_interior {F : Set Plane} (hb : Convex ℝ B) (hc : Convex ℝ F)
    {p q r : Plane} (hp : p ∈ B.extremePoints ℝ) (hq : q ∈ B.extremePoints ℝ)
    (hr : r ∈ B.extremePoints ℝ) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (hp' : p ∈ F) (hq' : q ∈ F) (hr' : r ∈ F) : (interior F).Nonempty := by
  have ha : AffineIndependent ℝ ![p,q,r] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hl
    rcases hl.wbtw_or_wbtw_or_wbtw with hh|hh|hh
    · exact extreme_between hb hp.1 hq hr.1 hpq hqr hh
    · exact extreme_between hb hq.1 hr hp.1 hqr hpr.symm hh
    exact extreme_between hb hr.1 hp hq.1 hpr.symm hpq hh
  have hs : range ![p,q,r] ⊆ F := by
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact hp'
    · exact hq'
    exact hr'
  apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
  apply top_unique
  have he : affineSpan ℝ (range ![p,q,r]) = ⊤ :=
    ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane,Euc])
  exact he ▸ affineSpan_mono ℝ hs

namespace FanChain

variable {F : Set Plane} (hf : FanChain B k a v)
include hf

theorem parity_interior (hk : 3 ≤ k) (hc : Convex ℝ F)
    (i : ℕ) (hm : ∀ n, v (i+2*n) ∈ F) : (interior F).Nonempty := by
  apply three_interior hf.body.convex hc (hf.vertex (i+2*0)) (hf.vertex (i+2*1))
    (hf.vertex (i+2*2)) _ _ _ (hm _) (hm _) (hm _)
  all_goals exact hf.distinctWithin (by omega) (by omega)

end FanChain

end ParallelPlanes
