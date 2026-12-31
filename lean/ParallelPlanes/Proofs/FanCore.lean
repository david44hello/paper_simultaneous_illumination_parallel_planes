-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanPeak
public import ParallelPlanes.Proofs.DepthInterior
public import ParallelPlanes.Proofs.FourDepth
public import ParallelPlanes.Proofs.CoreLift

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

namespace FanChain

variable (h : FanChain B k a v) (hs : InSquare B K) (hc : EdgeContacts B K)
include h hs hc

/-- A point in all four triangles cannot be separated from a corner locus.
Every strict separating half-plane would contain at least two vertices. -/
theorem depth_core {f : Fin 4 → ℕ} (hi : Function.Injective (v ∘ f))
    {p : Plane} (hp : ∀ j : Fin 4, p ∈ convexHull ℝ ((v ∘ f) '' {i | i ≠ j})) :
    p ∈ FullCore B K := by
  apply all_corners hs (depth_interior h.body hi (fun i => h.vertex (f i)) hp)
  intro c hcorner
  by_contra hp'
  obtain ⟨hconv,hclosed⟩ := core_locus hs c
  obtain ⟨g,r,hg,hgt⟩ := geometric_hahn_banach_closed_point hconv hclosed hp'
  have aux (j : Fin 4) : ∃ i, i ≠ j ∧ r ≤ g (v (f i)) := by
    by_contra! hle
    have hsub : (v ∘ f) '' {i | i ≠ j} ⊆ {x | g x ≤ r} := by
      rintro _ ⟨i,hij,rfl⟩
      exact (hle _ hij).le
    have hh : Convex ℝ {x | g x ≤ r} := convex_halfSpace_le g.toLinearMap.isLinear r
    exact hgt.not_ge (convexHull_min hsub hh (hp j))
  obtain ⟨i,_,hi'⟩ := aux 0
  obtain ⟨j,hji,hj⟩ := aux i
  exact hji (hi (h.single_high hc hcorner (g := g.toLinearMap) hg _ _ hj hi'))

theorem depth_level (i : ℕ) (g : Plane →ₗ[ℝ] ℝ) {r : ℝ}
    (h1 : g (v i) ≤ r) (h2 : g (v (i+1)) ≤ r) (h3 : g (v (i+2)) ≤ r) :
    ∃ p ∈ FullCore B K, g p ≤ r := by
  let f : Fin 4 → ℕ := fun j => i+j.val
  have hi : Function.Injective (v ∘ f) := by
    intro j l he
    have hk := h.count
    change v (i+j.val) = v (i+l.val) at he
    rcases lt_trichotomy j l with hn|hn|hn
    · exact (h.distinctWithin (by omega) (by omega) he).elim
    · exact hn
    exact (h.distinctWithin (by omega) (by omega) he.symm).elim
  obtain ⟨p,hp⟩ := four_depth hi
  have hv : (v ∘ f) '' {j | j ≠ (3 : Fin 4)} ⊆ {x | g x ≤ r} := by
    rintro _ ⟨j,hj,rfl⟩
    change j ≠ 3 at hj
    fin_cases j
    · exact h1
    · exact h2
    · exact h3
    exact (hj rfl).elim
  exact ⟨p,h.depth_core hs hc hi hp,convexHull_min hv (convex_halfSpace_le g.isLinear r) (hp 3)⟩

theorem depth_upper (i : ℕ) (g : Plane →ₗ[ℝ] ℝ) {r : ℝ}
    (h1 : r ≤ g (v i)) (h2 : r ≤ g (v (i+1))) (h3 : r ≤ g (v (i+2))) :
    ∃ p ∈ FullCore B K, r ≤ g p := by
  simpa only [LinearMap.neg_apply,neg_le_neg_iff] using
    (h.depth_level hs hc i (-g) (r := -r) (neg_le_neg h1) (neg_le_neg h2) (neg_le_neg h3))

theorem core_pair (hk : 8 ≤ k) : (FullCore B K).Nontrivial := by
  let g := leftForm (a 0)
  have inc (i j : ℕ) (hij : i < j) (hj : j ≤ 5) : g (v i) < g (v j) :=
    h.ordered hij (h.inc (by omega)) (h.short (by omega))
  obtain ⟨p,hp,hp'⟩ := h.depth_level hs hc 0 g (r := g (v 2))
    (inc 0 2 (by decide) (by decide)).le (inc 1 2 (by decide) (by decide)).le le_rfl
  obtain ⟨q,hq,hq'⟩ := h.depth_upper hs hc 3 g (r := g (v 3))
    le_rfl (inc 3 4 (by decide) (by decide)).le (inc 3 5 (by decide) (by decide)).le
  exact ⟨p,hp,q,hq,fun he => ((hp'.trans_lt (inc 2 3 (by decide) (by decide))).trans_le hq').ne
    (congrArg g he)⟩

theorem core_cross : Crosses K (fun z => z.1+z.2-1) := by
  obtain ⟨p,hp,_⟩ := h.depth_level hs hc 0 0 (r := 0) le_rfl le_rfl le_rfl
  exact ⟨⟨(p,0,0),hp.2 _ (by simp [square]),by norm_num⟩,
    ⟨(p,1,1),hp.2 _ (by simp [square]),by norm_num⟩⟩

end FanChain

end ParallelPlanes
