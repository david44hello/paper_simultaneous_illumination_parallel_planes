-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParityInterior

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {F : Set Plane}

/-- Strict bounds in the hull can be attained weakly in its interior. -/
private theorem inner_bounds (hc : IsConvexBody F) (g : Plane →ₗ[ℝ] ℝ)
    {p q : Plane} (hp : p ∈ F) (hq : q ∈ F) {r : ℝ} (hl : g p < r) (hr : r < g q) :
    ∃ x ∈ interior F, ∃ y ∈ interior F, g x ≤ r ∧ r ≤ g y := by
  have hcont := g.continuous_of_finiteDimensional
  rw [← hc.closure_interior_eq] at hp hq
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hp {x | g x < r} (isOpen_lt hcont continuous_const) hl
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hq {y | r < g y} (isOpen_lt continuous_const hcont) hr
  exact ⟨x,hx',y,hy',le_of_lt hx,le_of_lt hy⟩

namespace FanChain

variable (hf : FanChain B k a v)
include hf

/-- A small rotation of the first side makes the short diagonal
strictly increasing, while keeping the last side increasing too. -/
theorem run_angle (i : ℕ) :
    ∃ q, a (i+1) < q ∧ q < a (i+2) ∧ leftForm q (v i) < leftForm q (v (i+2)) := by
  have hk := hf.count
  have h1 := hf.inc (i+1).lt_succ_self
  have he : leftForm (a (i+1)) (v i) < leftForm (a (i+1)) (v (i+2)) := by
    rw [side_eq (hf.right i) (hf.left (i+1))]
    exact hf.ordered (by omega) h1 (hf.short (by omega))
  have hh : a (i+1) ∈ closure (Ioo (a (i+1)) (a (i+2))) := by
    rw [closure_Ioo h1.ne]
    exact left_mem_Icc.mpr h1.le
  have ho : IsOpen {q | leftForm q (v i) < leftForm q (v (i+2))} := by
    apply isOpen_lt <;> simp only [leftForm,LinearMap.coe_mk,AddHom.coe_mk,unitVecDeg,degToRad] <;>
      fun_prop
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp hh _ ho he
  exact ⟨q,hq'.1,hq'.2,hq⟩

theorem parity_run (hc : IsConvexBody F) (hs : F ⊆ B)
    (i : ℕ) (hi : v i ∈ F) (hj : v (i+k+1) ∈ F) :
    ∃ u : Plane, ∀ m, i+2 ≤ m → m ≤ i+k → OnRoute (interior F) u (v m) := by
  obtain ⟨q,hq,hq',he⟩ := hf.run_angle i
  have ht : a (i+k+1) < q+180 := by
    rw [show i+k+1=i+1+k by omega,hf.shift]; linarith
  refine ⟨-unitVecDeg q,?_⟩
  intro m hm hm'
  have hs' : q < a m := hq'.trans_le (hf.inc.monotone hm)
  have ht' : a m < q+180 := (hf.inc (by omega)).trans ht
  have hle := he.trans_le (hf.rising hm (hq'.trans (hf.inc (by omega))) ht')
  have hge := hf.ordered (by omega : m < i+k+1) (hs'.trans (hf.inc m.lt_succ_self)) ht
  obtain ⟨x,hx,y,hy,hx',hy'⟩ := inner_bounds hc _ hi hj hle hge
  exact route_level hc.convex.interior (interior_mono hs) hs' ht' hx hy (hf.left m) hx' hy'

theorem parity_vertices (hk : 3 ≤ k) (hodd : Odd k) (hc : IsConvexBody F)
    (hs : F ⊆ B) (i : ℕ) (hm : ∀ n, v (i+2*n) ∈ F) :
    ∃ U : Finset Plane, U.card ≤ 3 ∧
      ∀ m, i+2 ≤ m → m ≤ i+2*k+1 → ∃ u ∈ U, OnRoute (interior F) u (v m) := by
  obtain ⟨j,hj⟩ := hodd
  have hit (m : ℕ) (he : ∃ n, m=i+2*n) : v m ∈ F := by
    obtain ⟨n,rfl⟩ := he
    exact hm n
  obtain ⟨u,hu⟩ := hf.parity_run hc hs i (hit _ ⟨0,by omega⟩) (hit _ ⟨j+1,by omega⟩)
  obtain ⟨w,hw⟩ := hf.parity_run hc hs (i+k-1) (hit _ ⟨j,by omega⟩) (hit _ ⟨k,by omega⟩)
  obtain ⟨z,hz⟩ := hf.parity_run hc hs (i+2*k-2) (hit _ ⟨2*j,by omega⟩) (hit _ ⟨k+j,by omega⟩)
  refine ⟨{u,w,z},(Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))),?_⟩
  intro m h1 h2
  rcases le_or_gt m (i+k) with h3|h3
  · exact ⟨u,by simp,hu m h1 h3⟩
  rcases le_or_gt m (i+2*k-1) with h4|h4
  · exact ⟨w,by simp,hw m (by omega) (by omega)⟩
  exact ⟨z,by simp,hz m (by omega) (by omega)⟩

end FanChain

end ParallelPlanes
