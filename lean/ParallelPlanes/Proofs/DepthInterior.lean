-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanSupport
public import ParallelPlanes.Proofs.LineFace
public import HadwigerChromatic.Core.FiberTiltBridge

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem depth_interior (h : IsConvexBody B) {v : Fin 4 → Plane}
    (hv : Function.Injective v) (hvB : ∀ i, v i ∈ vertSet B) {p : Plane}
    (hp : ∀ i : Fin 4, p ∈ convexHull ℝ (v '' {j | j ≠ i})) : p ∈ interior B := by
  let S (i : Fin 4) := v '' {j | j ≠ i}
  let T (i : Fin 4) := convexHull ℝ (S i)
  have hsub (i) : T i ⊆ B := by
    apply convexHull_min _ h.convex
    rintro _ ⟨j,_,rfl⟩
    exact (hvB j).1
  have hneq (i) : p ≠ v i := by
    intro he
    have hx : v i ∈ (T i).extremePoints ℝ := by
      refine ⟨he ▸ (show p ∈ T i from hp i),?_⟩
      exact fun x hx y hy hxy => (hvB i).2 (hsub i hx) (hsub i hy) hxy
    obtain ⟨j,hj,hij⟩ := extremePoints_convexHull_subset hx
    exact hj (hv hij)
  have hB := hsub 0 (hp 0)
  by_contra hn
  obtain ⟨g,_,hg,hg'⟩ := boundary_support h (x := p)
    (by rw [h.frontier_eq_sdiff]; exact ⟨hB,hn⟩)
  let F := {x ∈ B | ∀ y ∈ B, g y ≤ g x}
  have hF : p ∈ F := ⟨hB,hg'⟩
  have hmem (i : Fin 4) : p ∈ convexHull ℝ (S i ∩ F) := by
    let G := {x ∈ T i | ∀ y ∈ T i, g y ≤ g x}
    have hface : HadwigerChromatic.IsExposedFace (T i) G :=
      ⟨fun _ hx => hx.1,g,rfl⟩
    have hf : (S i).Finite := (Set.toFinite _).image _
    have ht : IsPolytope (T i) := ⟨hf.toFinset,by rw [hf.coe_toFinset]⟩
    have hG : p ∈ G := ⟨hp i,fun y hy => hg' _ (hsub i hy)⟩
    have hgg : p ∈ convexHull ℝ (vertSet (T i) ∩ G) := by
      rw [← (exposedFace_isPolytope_and_verts ht hface).1]; exact hG
    refine convexHull_mono ?_ hgg
    rintro z ⟨hz,hz'⟩
    exact ⟨extremePoints_convexHull_subset hz,hsub i hz'.1,
      fun y hy => (hg' y hy).trans (hz'.2 p (hp i))⟩
  have hne (i) : (S i ∩ F).Nonempty := by
    by_contra hno
    have := hmem i
    rw [Set.not_nonempty_iff_eq_empty.mp hno,convexHull_empty] at this
    exact this
  obtain ⟨z,⟨j,hj,rfl⟩,hz⟩ := hne 0
  obtain ⟨_,x,y,hxy,he⟩ := line_face h g hg ⟨p,hF,_,hz,hneq j⟩
  change F = segment ℝ x y at he
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, x ∉ S i := by
    by_cases h : ∃ i, v i = x
    · obtain ⟨i,rfl⟩ := h
      exact ⟨i,by rintro ⟨l,hl,h⟩; exact hl (hv h)⟩
    exact ⟨0,by rintro ⟨l,_,h'⟩; exact h ⟨l,h'⟩⟩
  have hbound : S i ∩ F ⊆ {y} := by
    rintro _ ⟨⟨l,hl,rfl⟩,hF'⟩
    have hext : v l ∈ F.extremePoints ℝ :=
      ⟨hF',fun _ ha _ hb hseg => (hvB l).2 ha.1 hb.1 hseg⟩
    rw [he,← convexHull_pair] at hext
    rcases extremePoints_convexHull_subset hext with heq|heq
    · exact (hi ⟨l,hl,heq⟩).elim
    exact heq
  obtain ⟨_,⟨l,hl,rfl⟩,hy⟩ := hne i
  have hpy : p ∈ ({y} : Set Plane) := convexHull_min hbound (convex_singleton y) (hmem i)
  exact hneq l ((show p = y from hpy).trans (show v l = y from hbound ⟨⟨l,hl,rfl⟩,hy⟩).symm)

end ParallelPlanes
