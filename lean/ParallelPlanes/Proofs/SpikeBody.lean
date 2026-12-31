-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SpikeCap
public import ParallelPlanes.Proofs.UnitTest
public import ParallelPlanes.Proofs.ArcDual
public import ParallelPlanes.Proofs.CoincidentAngle
public import ParallelPlanes.Proofs.SmoothSpike

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A S : Set Plane} {x u : Plane}

theorem spiked_body (hs : S.Finite) : IsConvexBody (spiked S) := by
  let D := Metric.closedBall (0 : Plane) 1
  have hc : IsCompact D := isCompact_closedBall _ _
  have hd : Convex ℝ D := convex_closedBall _ _
  have hcomp : IsCompact (spiked S) := by
    change IsCompact (convexHull ℝ (D ∪ S))
    rcases S.eq_empty_or_nonempty with he|hn
    · rw [he,union_empty,hd.convexHull_eq]
      exact hc
    have hd' : D.Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    rw [convexHull_union hd' hn,hd.convexHull_eq]
    let F (p : ℝ × Plane × Plane) := p.1 • p.2.1 + (1-p.1) • p.2.2
    have he : convexJoin ℝ D (convexHull ℝ S) =
        F '' (Icc (0 : ℝ) 1 ×ˢ D ×ˢ convexHull ℝ S) := by
      ext z
      rw [mem_convexJoin]
      constructor
      · rintro ⟨x,hx,y,hy,r,t,hr,ht,hrt,rfl⟩
        exact ⟨(r,x,y),⟨⟨hr,by linarith⟩,hx,hy⟩,by simp [F,show 1-r=t by linarith]⟩
      · rintro ⟨⟨r,x,y⟩,⟨⟨hr,hr'⟩,hx,hy⟩,rfl⟩
        exact ⟨x,hx,y,hy,r,1-r,hr,sub_nonneg.mpr hr',by ring,rfl⟩
    rw [he]
    exact (isCompact_Icc.prod (hc.prod (hs.isCompact_convexHull ℝ))).image
      (show Continuous F by unfold F; fun_prop)
  refine ⟨convex_convexHull ℝ _,hcomp,0,?_⟩
  refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self one_pos)
  intro y hy
  exact subset_convexHull ℝ _ (Or.inl (Metric.ball_subset_closedBall hy))

theorem unit_front (ha : IsConvexBody A) (hx : x ∈ A) (hu : PlanarUnitSupport A x u) :
    x ∈ frontier A := by
  rw [ha.frontier_eq_sdiff]
  refine ⟨hx,?_⟩
  intro hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hh : x + (r/2) • u ∈ A := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hu.1,mul_one,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have h := hu.2 _ hh
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu.1] at h
  linarith

theorem support_spike (hx : x ∈ S) (hu : ‖u‖ = 1) :
    PlanarUnitSupport (spiked S) x u ↔
      1 ≤ inner ℝ u x ∧ ∀ y ∈ S, inner ℝ u y ≤ inner ℝ u x := by
  constructor
  · intro h
    have hm : u ∈ spiked S := subset_convexHull ℝ _ (Or.inl (by
      rw [Metric.mem_closedBall,dist_zero_right,hu]))
    have h1 := h.2 _ hm
    rw [real_inner_self_eq_norm_sq,hu,one_pow] at h1
    exact ⟨h1,fun y hy => h.2 y (subset_convexHull ℝ _ (Or.inr hy))⟩
  rintro ⟨h1,hs⟩
  refine ⟨hu,?_⟩
  let D := {y : Plane | inner ℝ u y ≤ inner ℝ u x}
  have hD : Convex ℝ D := by
    intro y hy z hz s t hs ht he
    change inner ℝ u y ≤ inner ℝ u x at hy
    change inner ℝ u z ≤ inner ℝ u x at hz
    change inner ℝ u _ ≤ inner ℝ u x
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hy hs,mul_le_mul_of_nonneg_left hz ht,
      congrArg (fun v => v * inner ℝ u x) he]
  suffices spiked S ⊆ D from fun _ hy => this hy
  refine convexHull_min ?_ hD
  rintro y (hy|hy)
  · rw [Metric.mem_closedBall,dist_zero_right] at hy
    exact (real_inner_le_norm u y).trans (by rw [hu,one_mul]; exact hy.trans h1)
  · exact hs _ hy

variable {ι : Type} [Finite ι] {a b : ι → ℝ}

def spikeBody (a b : ι → ℝ) := spiked (range (fun i => spike (a i) (b i)))

theorem spike_body (a b : ι → ℝ) : IsConvexBody (spikeBody a b) :=
  spiked_body (finite_range _)

theorem spike_support (h : SeparatedArcs a b) (i : ι) :
    PlanarUnitSupport (spikeBody a b) (spike (a i) (b i)) u ↔
      ∃ θ ∈ Icc (b i-270) (a i-90), unitVecDeg θ = u := by
  have hi : spike (a i) (b i) ∈ range (fun i => spike (a i) (b i)) := ⟨i,rfl⟩
  constructor
  · intro hs
    exact (spike_cap (h.1 i).1 (h.1 i).2 hs.1).1.mp ((support_spike hi hs.1).mp hs).1
  rintro ⟨θ,hθ,rfl⟩
  have hu := unitVecDeg_norm θ
  have h1 := (spike_cap (h.1 i).1 (h.1 i).2 hu).1.mpr ⟨θ,hθ,rfl⟩
  refine (support_spike hi hu).mpr ⟨h1,?_⟩
  rintro _ ⟨j,rfl⟩
  by_cases hj : i = j
  · subst j
    exact le_rfl
  refine le_trans (le_of_not_gt ?_) h1
  intro hgt
  obtain ⟨φ,hφ,he⟩ := (spike_cap (h.1 j).1 (h.1 j).2 hu).2 hgt
  obtain ⟨m,hm⟩ := coincident_angle he.symm
  rcases h.2 i j hj m with hh|hh <;> linarith [hθ.1,hθ.2,hφ.1,hφ.2]

theorem spike_vertex (h : SeparatedArcs a b) (i : ι) :
    spike (a i) (b i) ∈ frontier (spikeBody a b) ∧
      ∀ q, Illuminates (spikeBody a b) (unitVecDeg q) (spike (a i) (b i)) ↔ OpenArc (a i) (b i) q := by
  have hi : spike (a i) (b i) ∈ spikeBody a b :=
    subset_convexHull ℝ _ (Or.inr ⟨i,rfl⟩)
  have hbody := spike_body a b
  have hf := unit_front hbody hi ((spike_support h i).mpr
    ⟨a i - 90,⟨by linarith [(h.1 i).2],le_rfl⟩,rfl⟩)
  refine ⟨hf,?_⟩
  intro q
  rw [unit_test hbody hf,arc_dual (h.1 i).1 (h.1 i).2.le]
  constructor
  · exact fun hh θ hθ => hh _ ((spike_support h i).mpr ⟨θ,hθ,rfl⟩)
  · intro hh u hu
    obtain ⟨θ,hθ,rfl⟩ := (spike_support h i).mp hu
    exact hh θ hθ

end ParallelPlanes
