-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FaceClose
public import ParallelPlanes.Proofs.ClosestFace
public import ParallelPlanes.Proofs.SpanRay
public import ParallelPlanes.Proofs.ProjectionBase

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

open Filter Topology

/-- In a polytope one can move a positive distance from a point directly
away from any member of its smallest face. Otherwise a closest point gives
an exposing functional that must be constant along the line. -/
theorem face_ray (hb : IsConvexBody B) (ht : IsPolytope B)
    (hp : p ∈ B) (hv : v ∈ minExposedFace B p) : ∃ q ∈ B, p ∈ openSegment ℝ v q := by
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp (face_close ht p)
  let x (t : ℝ) := p + t • (p-v)
  have htend : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hcont : Continuous x := by unfold x; fun_prop
    simpa [x] using ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hx⟩ := (hpos.and
    (htend.eventually (Metric.ball_mem_nhds p (half_pos hr)))).exists
  change 0 < t at ht
  change dist (x t) p < r / 2 at hx
  have hm : x t ∈ B := by
    by_contra hn
    obtain ⟨q,hq,hd,f,hf,hlt⟩ := closest_face hb hn
    have hdist : dist q p < r := by
      have h := dist_triangle q (x t) p
      rw [dist_comm q (x t)] at h
      linarith [hd p hp]
    let F := {z ∈ B | ∀ y ∈ B, f y ≤ f z}
    have hF : IsExposedFace B F := ⟨fun _ hz => hz.1,f,rfl⟩
    have hv' : v ∈ F := hnear hdist hq hv F ⟨hF,hq,hf⟩
    have hvq := hv'.2 q hq
    change f q ≤ f v at hvq
    simp only [x,map_add,map_smul,map_sub,smul_eq_mul] at hlt
    nlinarith [hf p hp]
  refine ⟨x t,hm,t/(1+t),1/(1+t),by positivity,by positivity,by field_simp; ring,?_⟩
  have ht' : 1+t ≠ 0 := by positivity
  apply (smul_right_injective (Euc n) ht')
  dsimp only
  rw [smul_add, smul_smul, smul_smul,mul_div_cancel₀ _ ht',mul_div_cancel₀ _ ht']
  unfold x
  module

theorem face_full (h : FiniteProjection P K B) (ht : IsPolytope B)
    (hp : p ∈ locations P K) (hv : v ∈ minExposedFace B p) (hd : v ∈ sites P K 2) :
    p ∈ sites P K 2 := by
  obtain ⟨hb,hsub⟩ := projection_body h
  obtain ⟨q,hq,hs⟩ := face_ray hb ht (hsub hp) hv
  exact ⟨hp, le_antisymm (projection_fiberDim_le h p) (hd.2.ge.trans (span_ray h hq hs))⟩

theorem face_inward (hn : 1 ≤ n) (h : FiniteProjection P K B) (ht : IsPolytope B)
    (hp : p ∈ locations P K) (hv : v ∈ minExposedFace B p) (hx : v ∈ vertSet B) :
    ∃ u, Illuminates B u p ∧ Illuminates B u v := by
  obtain ⟨hb,hsub⟩ := projection_body h
  have he := h.2.2.1
  subst B
  obtain ⟨z,_,y,_,hu,hu'⟩ := exists_vertex_inward_lift hn P h.1 h.2.1 hb ht hx
  exact ⟨_,hu' p (hsub hp) hv,hu⟩

end ParallelPlanes
