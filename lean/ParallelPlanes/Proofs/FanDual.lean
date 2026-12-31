-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanBasic
public import ParallelPlanes.Proofs.PlaneVertices

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {p q : ℝ}

theorem fan_wrap (B : Set Plane) (p q : ℝ) :
    ∃ r, p ≤ r ∧ r < p+360 ∧ sideAt B r = sideAt B q ∧ leftForm r = leftForm q := by
  let m : ℤ := -⌊(q-p)/360⌋
  refine ⟨q+m*360,?_,?_,?_⟩
  · unfold m; rw [Int.cast_neg]; linarith [Int.floor_le ((q-p)/360)]
  · unfold m; rw [Int.cast_neg]; linarith [Int.lt_floor_add_one ((q-p)/360)]
  have he : leftForm (q+m*360) = leftForm q := by
    apply LinearMap.ext
    intro x
    simp [leftForm,angle_periodic]
  exact ⟨by rw [sideAt,sideAt,he],he⟩

theorem edge_normal (hb : IsConvexBody B) {L : Set Plane} (he : Edge B L) :
    ∃ q ∈ Ico (0 : ℝ) 360, q ∈ edgeAngles B ∧ sideAt B q = L := by
  obtain ⟨⟨_,g,hg⟩,x,y,hxy,hL⟩ := he
  have hn : g ≠ 0 := by
    intro hz
    have h : B = convexHull ℝ ({x,y} : Set Plane) := by
      rw [convexHull_pair,← hL,hg,hz]
      simp
    have hsub : B.extremePoints ℝ ⊆ ({x,y} : Set Plane) := by
      rw [h]; exact extremePoints_convexHull_subset
    have hfin := Set.finite_singleton y |>.insert x
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair hxy] at hle
    have := plane_vertices hb (hfin.subset hsub)
    omega
  obtain ⟨q,hq,r,hr,hg'⟩ := support_angle g hn
  have hs : sideAt B q = L := by
    rw [hg]
    ext z
    simp only [sideAt,mem_ofPred_eq,hg',neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ hr]
  refine ⟨q,hq,?_,hs⟩
  change (sideAt B q).Nontrivial
  rw [hs,hL]
  exact ⟨x,left_mem_segment _ _ _,y,right_mem_segment _ _ _,hxy⟩

theorem fan_parallel (hp : p ∈ edgeAngles B) (hl : p < q) (hr : q < p+360)
    (he : vectorSpan ℝ (sideAt B p) = vectorSpan ℝ (sideAt B q)) : q = p+180 := by
  obtain ⟨x,hx,y,hy,hxy⟩ : (sideAt B p).Nontrivial := hp
  have hker : vectorSpan ℝ (sideAt B q) ≤ LinearMap.ker (leftForm q) := by
    unfold vectorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,w,hw,rfl⟩
    change leftForm q (z-w) = 0
    rw [map_sub,side_eq hz hw,sub_self]
  rw [← he] at hker
  have h : leftForm q (x-y) = 0 := hker (vsub_mem_vectorSpan ℝ hx hy)
  rw [map_sub,sub_eq_zero] at h
  rcases lt_trichotomy q (p+180) with hq|hq|hq
  · exact (hxy (axis_unique hl hq (side_eq hx hy) h)).elim
  · exact hq
  exact (hxy (axis_unique hq (by linarith) (by rw [fan_half,LinearMap.neg_apply,
    LinearMap.neg_apply,side_eq hx hy]) h)).elim

theorem fan_opposite (hb : IsConvexBody B) (hp : Paired B k)
    (q : ℝ) (hq : q ∈ edgeAngles B) : q+180 ∈ edgeAngles B := by
  obtain ⟨M,hM,hne,he⟩ := hp.2.2 _ (side_edge hb hq)
  obtain ⟨r,_,_,hr⟩ := edge_normal hb hM
  obtain ⟨u,hu,hu',hs,_⟩ := fan_wrap B q r
  rw [hr] at hs
  have hlt : q < u := lt_of_le_of_ne hu (fun h => hne (by rw [h,hs]))
  have h := fan_parallel hq hlt hu' (by rw [hs,he])
  change (sideAt B (q+180)).Nontrivial
  rw [← h,hs]
  obtain ⟨_,x,y,hxy,hm⟩ := hM
  rw [hm]
  exact ⟨x,left_mem_segment _ _ _,y,right_mem_segment _ _ _,hxy⟩

theorem edge_bij (hb : IsConvexBody B) :
    BijOn (sideAt B) (edgeAngles B ∩ Ico 0 360) {L | Edge B L} := by
  have hi {p q : ℝ} (h : p ∈ edgeAngles B ∩ Ico 0 360) (h' : q ∈ edgeAngles B ∩ Ico 0 360)
      (hlt : p < q) (he : sideAt B p = sideAt B q) : False := by
    obtain ⟨x,hx,_⟩ : (sideAt B p).Nontrivial := h.1
    have hq := fan_parallel h.1 hlt (by linarith [h.2.1,h'.2.2]) (by rw [he])
    rw [hq] at he
    exact side_disjoint hb hx (he ▸ hx)
  have he : BijOn (sideAt B) (edgeAngles B ∩ Ico 0 360) {L | Edge B L} := by
    refine ⟨fun _ h => side_edge hb h.1,?_,?_⟩
    · intro x hx y hy heq
      exact le_antisymm (le_of_not_gt (fun h => hi hy hx h heq.symm))
        (le_of_not_gt (fun h => hi hx hy h heq))
    intro L hL
    obtain ⟨q,hq,ha,hr⟩ := edge_normal hb hL
    exact ⟨q,⟨ha,hq⟩,hr⟩
  exact he

theorem paired_list (hb : IsConvexBody B) (hp : Paired B k) (hk : 2 ≤ k) :
    ∃ a, PairedList B k a := by
  have he := edge_bij hb
  have hs (q : ℝ) : q ∈ edgeAngles B ↔ q+180 ∈ edgeAngles B := by
    refine ⟨fan_opposite hb hp q,fun h => ?_⟩
    have h' := fan_opposite hb hp _ h
    change (sideAt B (q+180+180)).Nontrivial at h'
    rw [show q+180+180 = q+360 by ring,fan_period] at h'
    exact h'
  obtain ⟨a,hm,hh,ha,hg⟩ := half_enumeration (by omega) (he.ncard_eq.trans hp.2.1) hs
  exact ⟨a,hb,hp.1,hk,hm,hh,ha,hg⟩

end ParallelPlanes
