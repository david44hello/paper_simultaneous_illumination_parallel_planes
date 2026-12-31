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

theorem open_fan (hb : IsConvexBody B) (hp : IsPolytope B) {x y : ℝ} (hxy : x < y)
    (hn : ∀ q, x < q → q < y → q ∉ edgeAngles B) :
    ∃ z ∈ vertSet B, ∀ q ∈ Icc x y, z ∈ sideAt B q := by
  let V := B.extremePoints ℝ
  have hvne : V.Nonempty := by
    by_contra hn'
    have he : convexHull ℝ V = B := hp.convexHull_extremePoints
    rw [Set.not_nonempty_iff_eq_empty.mp hn',convexHull_empty] at he
    exact hb.nonempty.ne_empty he.symm
  have hvf : V.Finite := hp.extremePoints_finite
  let W (u : Plane) := {q | u ∈ sideAt B q}
  have hex (q : ℝ) : ∃ u ∈ V, q ∈ W u := by
    obtain ⟨u,hu,hmin⟩ := hvf.isCompact.exists_isMinOn hvne
      (leftForm q).continuous_of_finiteDimensional.continuousOn
    refine ⟨u,hu,hu.1,fun z hz => ?_⟩
    have hsub : V ⊆ {w | leftForm q u ≤ leftForm q w} := fun _ hw => hmin hw
    have hh := convexHull_min hsub (convex_halfSpace_ge (leftForm q).isLinear _)
    rw [show convexHull ℝ V = B from hp.convexHull_extremePoints] at hh
    exact hh hz
  have hclosed (u) (hu : u ∈ V) : IsClosed (W u) := by
    have he : W u = ⋂ z ∈ B, {q | leftForm q u ≤ leftForm q z} := by
      ext; simp [W,sideAt,hu.1]
    rw [he]
    apply isClosed_biInter
    intro z _
    apply isClosed_le <;> simp only [leftForm,LinearMap.coe_mk,AddHom.coe_mk,unitVecDeg,degToRad] <;>
      fun_prop
  obtain ⟨q,hq⟩ := Set.nonempty_Ioo.mpr hxy
  obtain ⟨z,hz,hz'⟩ := hex q
  refine ⟨z,hz,?_⟩
  let U := ⋃ u ∈ V \ {z}, W u
  have hu : IsClosed U := hvf.sdiff.isClosed_biUnion (fun _ h => hclosed _ h.1)
  have hs : Ioo x y ⊆ W z ∪ U := by
    intro s _
    obtain ⟨w,hw,hw'⟩ := hex s
    by_cases he : w = z
    · exact Or.inl (he ▸ hw')
    exact Or.inr (mem_iUnion₂.mpr ⟨w,⟨hw,he⟩,hw'⟩)
  have hsub : Ioo x y ⊆ W z := by
    intro s hs'
    rcases hs hs' with he|he
    · exact he
    obtain ⟨r,hr,hr',hr''⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo
      (W z) U (hclosed z hz) hu hs ⟨q,hq,hz'⟩ ⟨s,hs',he⟩
    obtain ⟨w,hw,hw'⟩ := mem_iUnion₂.mp hr''
    exact (hn r hr.1 hr.2 ⟨w,hw',z,hr',hw.2⟩).elim
  have hall := closure_minimal hsub (hclosed z hz)
  rw [closure_Ioo hxy.ne] at hall
  exact fun r hr => hall hr

end ParallelPlanes
