-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.WeightedSide

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {D : Finset Z} {c : Z}

theorem light_from_boundary (h : InSquare B K) {U : Finset (Space 2)} {c : Z}
    (hne : (locus K c).Nontrivial)
    (hc : ∀ p ∈ frontier B, ∃ d ∈ U, Illuminates K d (p,c)) :
    ∀ p ∈ B, ∃ d ∈ U, Illuminates K d (p,c) := by
  have hb := h.1.1
  let T := locus K c
  intro p hp
  obtain ⟨x,hx,y,hy,hxy⟩ := hne
  obtain ⟨z,hz,hzp⟩ : ∃ z ∈ T, p ≠ z := by
    by_cases h : p = x
    · exact ⟨y,hy,h.symm ▸ hxy⟩
    exact ⟨x,hx,h⟩
  let d := p-z
  have hd : d ≠ 0 := sub_ne_zero.mpr hzp
  have hdn := norm_pos_iff.mpr hd
  let A := {t : ℝ | 1 ≤ t ∧ z + t • d ∈ B}
  have hA : IsClosed A := isClosed_Ici.inter
    (hb.isClosed.preimage (show Continuous (fun t : ℝ => z + t • d) by fun_prop))
  have h1 : (1 : ℝ) ∈ A := ⟨le_rfl,by simpa [d] using hp⟩
  obtain ⟨b,_,hmax⟩ := hb.isCompact.exists_isMaxOn hb.nonempty
    (show ContinuousOn (fun q : Plane => ‖q-z‖) B by fun_prop)
  have hs : A ⊆ Icc 1 (‖b-z‖/‖d‖) := by
    rintro r ⟨hr,hz'⟩
    have hh : ‖z+r • d-z‖ ≤ ‖b-z‖ := hmax hz'
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ r)] at hh
    exact ⟨hr,(le_div_iff₀ hdn).mpr hh⟩
  obtain ⟨r,hr,hm⟩ := (isCompact_Icc.of_isClosed_subset hA hs).exists_isMaxOn
    ⟨1,h1⟩ continuous_id.continuousOn
  have hr1 := hr.1
  have hrpos : 0 < r := by linarith
  have hf : z + r • d ∈ frontier B := by
    rw [hb.frontier_eq_sdiff]
    refine ⟨hr.2,fun hi => ?_⟩
    obtain ⟨_,s,hs',hs''⟩ := illuminates_of_mem_interior hd hi
    have hle : r+s ≤ r := hm (show r+s ∈ A from
      ⟨by linarith,by rw [add_smul,← add_assoc]; exact interior_subset hs''⟩)
    linarith
  have hh := lit_mix h.1.2.1.convex (hc _ hf) (show (z,c) ∈ K from hz)
    (inv_pos.mpr hrpos) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1)) (by ring)
  have he : r⁻¹ • (z+r • d,c) + (1-r⁻¹) • (z,c) = (p,c) := by
    apply Prod.ext
    · change r⁻¹ • (z+r • d) + (1-r⁻¹) • z = p
      rw [smul_add,smul_smul,inv_mul_cancel₀ hrpos.ne',one_smul,add_right_comm,← add_smul,
        show r⁻¹+(1-r⁻¹)=1 by ring,one_smul]
      dsimp [d]; abel
    change r⁻¹ • c+(1-r⁻¹) • c=c
    rw [← add_smul,show r⁻¹+(1-r⁻¹)=1 by ring,one_smul]
  rwa [he] at hh

theorem hull_locus (h : InSquare B K) (hd : ∀ b ∈ D, (locus K b).Nontrivial) :
    ∀ z ∈ convexHull ℝ (D : Set Z), (locus K z).Nontrivial := by
  let T := {z | (locus K z).Nontrivial}
  have hc : Convex ℝ T := by
    intro x hx y hy r s hr hs hrs
    rcases hr.eq_or_lt with he|he
    · rwa [← he,zero_smul,show s=1 by linarith,one_smul,zero_add]
    obtain ⟨p,hp,q,hq,hpq⟩ := hx
    obtain ⟨w,hw,_⟩ := hy
    refine ⟨r • p+s • w,h.1.2.1.convex (show (p,x) ∈ K from hp) (show (w,y) ∈ K from hw)
      hr hs hrs,r • q+s • w,h.1.2.1.convex (show (q,x) ∈ K from hq) (show (w,y) ∈ K from hw)
        hr hs hrs,?_⟩
    exact fun hh => hpq (smul_right_injective _ he.ne' (add_right_cancel hh))
  exact fun _ hz => convexHull_min (show (D : Set Z) ⊆ T from fun b hb => hd b hb) hc hz

theorem FanChain.mark_three (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hd : ∀ b ∈ D, LargeMark B K b) (hc : c ∈ D) :
    ∃ U : Finset (Space 2), U.card ≤ 3 ∧ ∀ p ∈ B,
      ∀ z ∈ convexHull ℝ (D : Set Z), ∃ d ∈ U, Illuminates K d (p,weighted c z) := by
  obtain ⟨u,hu⟩ := hf.weighted_side (by omega) h hd hc 0
  obtain ⟨w,hw⟩ := hf.weighted_side (by omega) h hd hc (k-2)
  obtain ⟨t,ht⟩ := hf.weighted_side (by omega) h hd hc (2*k-4)
  have hl (b) (hb : b ∈ D) : (locus K b).Nontrivial := by
    have hr := mark_region h (hd _ hb)
    obtain ⟨i,hi⟩ : ∃ i, (i=0 ∨ i=k) ∧ v i ∈ locus K b := by
      rcases hf.hard_column hr 0 with hh|hh
      · exact ⟨0,.inl rfl,hh⟩
      exact ⟨k,.inr rfl,by simpa using hh⟩
    have hii := hi.1
    rcases hf.hard_column hr 1 with hh|hh
    · refine ⟨_,hi.2,_,hh,?_⟩
      rcases hii with rfl|rfl
      · exact hf.distinctWithin (by omega) (by omega)
      exact Ne.symm (hf.distinctWithin (by omega) (by omega))
    exact ⟨_,hi.2,_,hh,hf.distinctWithin (by omega) (by omega)⟩
  refine ⟨{u,w,t},(Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))),?_⟩
  intro p hp z hz
  have hz' : weighted c z ∈ convexHull ℝ (D : Set Z) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ hc) hz (by norm_num : (0 : ℝ) ≤ 1/4)
      (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
  refine light_from_boundary h (hull_locus h hl _ hz') ?_ p hp
  intro x hx
  obtain ⟨m,h1,h2,hx'⟩ := hf.boundary_side 2 hx
  rcases le_or_gt m k with h3|h3
  · exact ⟨u,by simp,hu m h1 (by omega) x hx' z hz⟩
  rcases le_or_gt m (2*k-2) with h4|h4
  · exact ⟨w,by simp,hw m (by omega) (by omega) x hx' z hz⟩
  exact ⟨t,by simp,ht m (by omega) (by omega) x hx' z hz⟩

end ParallelPlanes
