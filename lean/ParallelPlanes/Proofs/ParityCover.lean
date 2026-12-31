-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParityRun

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {F : Set Plane}

private theorem parity_edge (hc : IsConvexBody F) {U : Finset Plane} {x y : Plane}
    (hx : ∃ u ∈ U, OnRoute (interior F) u x)
    (hy : ∃ u ∈ U, OnRoute (interior F) u y) (hm : x ∈ F ∨ y ∈ F)
    {p : Plane} (hp : p ∈ segment ℝ x y) : ∃ u ∈ U, OnRoute (interior F) u p := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hp
  rcases hr.eq_or_lt with he|he
  · rw [← he,zero_smul,show s=1 by linarith,one_smul,zero_add]
    exact hy
  rcases hs.eq_or_lt with he'|he'
  · rw [← he',zero_smul,show r=1 by linarith,one_smul,add_zero]
    exact hx
  rcases hm with h|h
  · obtain ⟨u,hu,t,ht,ht'⟩ := hy
    refine ⟨u,hu,s*t,mul_pos he' ht,?_⟩
    rw [add_assoc,← smul_smul,← smul_add]
    exact hc.convex.combo_self_interior_mem_interior h ht' hr he' hrs
  obtain ⟨u,hu,t,ht,ht'⟩ := hx
  refine ⟨u,hu,r*t,mul_pos he ht,?_⟩
  rw [add_right_comm,← smul_smul,← smul_add]
  exact hc.convex.combo_interior_self_mem_interior ht' h he hs hrs

theorem FanChain.parity_cover (hf : FanChain B k a v) (hk : 3 ≤ k) (hodd : Odd k)
    (hc : Convex ℝ F) (hcl : IsClosed F) (hs : F ⊆ B)
    (i : ℕ) (hm : ∀ n, v (i+2*n) ∈ F) :
    ∃ U : Finset Plane, U.card ≤ 3 ∧ ∀ p ∈ B, ∃ u ∈ U, OnRoute (interior F) u p := by
  have hi := hf.parity_interior hk hc i hm
  have hb : IsConvexBody F := ⟨hc,hf.body.isCompact.of_isClosed_subset hcl hs,hi⟩
  obtain ⟨U,hU,hr⟩ := hf.parity_vertices hk hodd hb hs i hm
  have hnt : (interior F).Nontrivial := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨_,t,ht,ht'⟩ := illuminates_of_mem_interior (fan_unit 0) hx
    exact ⟨x,hx,_,ht',fun he => (smul_ne_zero ht.ne' (fan_unit 0))
      (add_left_cancel (he.symm.trans (add_zero x).symm))⟩
  refine ⟨U,hU,route_interior hf.body hc.interior hnt ?_⟩
  intro x hx
  obtain ⟨m,h1,h2,hx'⟩ := hf.boundary_side (i+2) hx
  cases m with
  | zero => omega
  | succ m =>
    have hy : ∃ u ∈ U, OnRoute (interior F) u (v (m+1)) := by
      by_cases hle : m+1 ≤ i+2*k+1
      · exact hr _ (by omega) hle
      rw [show m+1=i+2+2*k by omega,hf.periodic]
      exact hr _ (by omega) (by omega)
    apply parity_edge hb (hr m (by omega) (by omega)) hy _ (hf.side_segment m hx')
    by_cases he : (m-i)%2 = 0
    · exact .inl (by rw [show m=i+2*((m-i)/2) by omega]; exact hm _)
    exact .inr (by rw [show m+1=i+2*((m+1-i)/2) by omega]; exact hm _)

theorem FanChain.every_vertex (hf : FanChain B k a v) (i : ℕ) {p : Plane}
    (hp : p ∈ B.extremePoints ℝ) : ∃ m, i ≤ m ∧ m ≤ i+2*k ∧ p = v m := by
  have hfr := hf.body.extremePoints_subset_frontier hp
  obtain ⟨m,h1,h2,hx⟩ := hf.boundary_side i hfr
  cases m with
  | zero => omega
  | succ m =>
    have he : p ∈ (segment ℝ (v m) (v (m+1))).extremePoints ℝ := by
      have hsub := hf.body.convex.segment_subset (hf.left m).1 (hf.left (m+1)).1
      exact ⟨hf.side_segment m hx,fun _ hu _ hw hw' => hp.2 (hsub hu) (hsub hw) hw'⟩
    rw [← convexHull_pair] at he
    rcases extremePoints_convexHull_subset he with h'|h'
    · exact ⟨m,by omega,by omega,h'⟩
    exact ⟨m+1,by omega,by omega,h'⟩

end ParallelPlanes
