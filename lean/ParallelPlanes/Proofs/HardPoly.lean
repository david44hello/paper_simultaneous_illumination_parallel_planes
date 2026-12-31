-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanFinite
public import ParallelPlanes.Proofs.FanSupport
public import ParallelPlanes.Proofs.FanDual
public import ParallelPlanes.Proofs.ExtremeProduct

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

variable {B R S : Set Plane} {x y : Plane} {p q : ℝ}

namespace HardPair

variable (h : HardPair B R S)
include h

theorem constant_between (hpq : p ≤ q)
    (hn : ∀ w ∈ Icc p q, w ∉ edgeAngles B) : sideAt B p = sideAt B q := by
  let W := {t | sideAt B t = sideAt B p}
  have hs : Icc p q ⊆ interior W ∪ interior Wᶜ := by
    intro t ht
    obtain ⟨x,hx⟩ := h.fixed (hn t ht)
    by_cases he : ({x} : Set Plane) = sideAt B p
    · left
      apply mem_interior_iff_mem_nhds.mpr
      exact hx.mono fun r hr => hr.trans he
    right
    apply mem_interior_iff_mem_nhds.mpr
    exact hx.mono fun r hr heq => he (hr.symm.trans heq)
  by_contra he
  have hp : p ∈ interior W := (hs (left_mem_Icc.mpr hpq)).resolve_right
    (fun h' => (interior_subset h' : p ∉ W) rfl)
  have hq : q ∈ interior Wᶜ := (hs (right_mem_Icc.mpr hpq)).resolve_left
    (fun h' => he (interior_subset h' : sideAt B q = sideAt B p).symm)
  obtain ⟨r,_,hr,hr'⟩ := isPreconnected_Icc (interior W) (interior Wᶜ)
    isOpen_interior isOpen_interior hs ⟨p,left_mem_Icc.mpr hpq,hp⟩ ⟨q,right_mem_Icc.mpr hpq,hq⟩
  exact (interior_subset hr' : r ∉ W) (interior_subset hr)

theorem finite_faces : (sideAt B '' Ico (0 : ℝ) 360).Finite := by
  let E := edgeAngles B ∩ Ico 0 360
  let F (D : Set ℝ) := {L | ∃ p ∈ Ico 0 360, p ∉ edgeAngles B ∧ E ∩ Iio p = D ∧ sideAt B p = L}
  have eq {p q : ℝ} (hp : p ∈ Ico 0 360) (hq : q ∈ Ico 0 360)
      (hn : q ∉ edgeAngles B) (hpq : p ≤ q) (he : E ∩ Iio p = E ∩ Iio q) :
      sideAt B p = sideAt B q := by
    apply h.constant_between hpq
    rintro w ⟨hw,hw'⟩ ha
    have hwq := lt_of_le_of_ne hw' (fun heq => hn (heq ▸ ha))
    have hew : w ∈ E ∩ Iio q := ⟨⟨ha,hp.1.trans hw,hw'.trans_lt hq.2⟩,hwq⟩
    rw [← he] at hew
    exact hw.not_gt hew.2
  have hf (D) : (F D).Subsingleton := by
    rintro _ ⟨p,hp,hp',hd,rfl⟩ _ ⟨q,hq,hq',hd',rfl⟩
    rcases le_total p q with hle|hle
    · exact eq hp hq hq' hle (hd.trans hd'.symm)
    exact (eq hq hp hp' hle (hd'.trans hd.symm)).symm
  have hm : (⋃ D ∈ 𝒫 E, F D).Finite := h.finite.powerset.biUnion (fun _ _ => (hf _).finite)
  apply ((h.finite.image (sideAt B)).union hm).subset
  rintro _ ⟨p,hp,rfl⟩
  by_cases he : p ∈ edgeAngles B
  · exact .inl ⟨p,⟨he,hp⟩,rfl⟩
  exact .inr (mem_iUnion₂.mpr ⟨E ∩ Iio p,inter_subset_left,p,hp,he,rfl,rfl⟩)

theorem poly : IsPolytope B := by
  let V (L : Set Plane) := L.extremePoints ℝ
  have hf (L) (hL : L ∈ sideAt B '' Ico 0 360) : (V L).Finite := by
    obtain ⟨q,_,rfl⟩ := hL
    by_cases hq : q ∈ edgeAngles B
    · obtain ⟨_,x,y,_,he⟩ := side_edge h.body hq
      unfold V
      rw [he,← convexHull_pair]
      exact ((Set.finite_singleton y).insert x).subset extremePoints_convexHull_subset
    exact (Set.not_nontrivial_iff.mp hq).finite.subset extremePoints_subset
  have hv : (B.extremePoints ℝ).Finite := by
    apply (h.finite_faces.biUnion hf).subset
    intro z hz
    obtain ⟨g,_,hg,hg'⟩ := boundary_support h.body (h.body.extremePoints_subset_frontier hz)
    obtain ⟨q,hq,r,hr,he⟩ := support_angle g hg
    have hm : z ∈ sideAt B q := by
      refine ⟨hz.1,fun y hy => ?_⟩
      have hl := hg' y hy
      rwa [he y,he z,neg_mul,neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ hr] at hl
    refine mem_iUnion₂.mpr ⟨_,⟨q,hq,rfl⟩,hm,?_⟩
    exact fun _ ha _ hb hseg => hz.2 ha.1 hb.1 hseg
  refine ⟨hv.toFinset,?_⟩
  rw [hv.coe_toFinset,convexHull_extremePoints_eq h.body.isCompact h.body.convex]

end HardPair

end ParallelPlanes
