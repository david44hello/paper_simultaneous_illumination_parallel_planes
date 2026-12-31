-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanBasic

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

variable {B R S : Set Plane} {x y : Plane} {p q : ℝ}

def HardRegion (B R : Set Plane) :=
  IsCompact R ∧ R ⊆ B ∧ 2 < minLights B R

private theorem missed_pair (hb : IsConvexBody B) (hx : x ∈ B)
    (hl : p < q) (hr : q < p+180)
    (hy : y ∈ interior B) (hyp : leftForm p y < leftForm p x) (hyq : leftForm q y < leftForm q x)
    (h1 : ¬ Illuminates B (unitVecDeg p) x)
    (h2 : ¬ Illuminates B (-unitVecDeg q) x) :
    x ∈ sideAt B (p+180) ∧ x ∈ sideAt B (q+180) := by
  let f (z : Plane) := max (leftForm p z - leftForm p x) (leftForm q z - leftForm q x)
  have hc : Continuous f := ((leftForm p).continuous_of_finiteDimensional.sub
    continuous_const).max ((leftForm q).continuous_of_finiteDimensional.sub continuous_const)
  have hf : interior B ⊆ {z | f z ≤ 0} := by
    intro z hz
    change f z ≤ 0
    by_contra! hpos
    obtain ⟨w,hw,he⟩ := hb.convex.interior.isPreconnected.intermediate_value hy hz hc.continuousOn
      (show (0 : ℝ) ∈ Icc (f y) (f z) from
        ⟨max_le (sub_nonpos.mpr hyp.le) (sub_nonpos.mpr hyq.le),hpos.le⟩)
    have hne : w ≠ x := by
      rintro rfl
      exact h1 (illuminates_of_mem_interior (fan_unit _) hw)
    unfold f at he
    rcases le_total (leftForm q w - leftForm q x) (leftForm p w - leftForm p x) with h|h
    · rw [max_eq_left h,sub_eq_zero] at he
      obtain ⟨r,rfl⟩ := fan_line he.symm
      apply h1
      refine ⟨fan_unit p,r,?_,hw⟩
      rw [he,sub_self,map_add,map_smul,smul_eq_mul] at h
      rcases lt_trichotomy r 0 with hn|hn|hn
      · linarith [mul_pos_of_neg_of_neg hn (fan_neg hl hr)]
      · exact (hne (by rw [hn,zero_smul,add_zero])).elim
      exact hn
    rw [max_eq_right h,sub_eq_zero] at he
    obtain ⟨r,rfl⟩ := fan_line he.symm
    apply h2
    refine ⟨neg_ne_zero.mpr (fan_unit q),-r,?_,by rw [neg_smul,smul_neg,neg_neg]; exact hw⟩
    rw [he,sub_self,map_add,map_smul,smul_eq_mul] at h
    rcases lt_trichotomy r 0 with hn|hn|hn
    · exact neg_pos.mpr hn
    · exact (hne (by rw [hn,zero_smul,add_zero])).elim
    linarith [mul_pos hn (fan_pos hl hr)]
  have hcl := closure_minimal hf (isClosed_le hc continuous_const)
  rw [hb.closure_interior_eq] at hcl
  refine ⟨⟨hx,fun z hz => ?_⟩,⟨hx,fun z hz => ?_⟩⟩
  · rw [fan_half,LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff]
    exact sub_nonpos.mp (max_le_iff.mp (show f z ≤ 0 from hcl hz)).1
  rw [fan_half,LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff]
  exact sub_nonpos.mp (max_le_iff.mp (show f z ≤ 0 from hcl hz)).2

set_option maxHeartbeats 800000 in
theorem min_direction_open (hr : IsCompact R) {z : Plane}
    (hl : ∀ x ∈ R, leftForm p z < leftForm p x) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ R, leftForm q z < leftForm q x := by
  apply hr.eventually_forall_of_forall_eventually (P := fun q x => leftForm q z < leftForm q x)
  intro x hx
  refine (isOpen_lt (f := fun r : ℝ × Plane => leftForm r.1 z)
    (g := fun r => leftForm r.1 r.2) ?_ ?_).mem_nhds (x := (p,x)) (hl x hx)
  all_goals
    simp only [leftForm,LinearMap.coe_mk,AddHom.coe_mk,unitVecDeg,degToRad]
    fun_prop

theorem hard_tangents (hb : IsConvexBody B) (hr : HardRegion B R)
    (hmiss : Disjoint R (sideAt B p)) :
    ∃ a b : ℝ, a < p ∧ p < b ∧ b < a+180 ∧
      ∃ x ∈ R, x ∈ sideAt B (a+180) ∧ x ∈ sideAt B (b+180) := by
  obtain ⟨z,hz,hmin⟩ := hb.isCompact.exists_isMinOn hb.nonempty
    (leftForm p).continuous_of_finiteDimensional.continuousOn
  have hlt (x) (hx : x ∈ R) : leftForm p z < leftForm p x := by
    refine lt_of_le_of_ne (hmin (hr.2.1 hx)) (fun he => ?_)
    exact Set.disjoint_left.mp hmiss hx ⟨hr.2.1 hx,fun y hy => he ▸ (show leftForm p z ≤ leftForm p y from hmin hy)⟩
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (min_direction_open hr.1 hlt)
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min hδ (by norm_num : (0 : ℝ) < 90))
  obtain ⟨hε1,hε2⟩ := lt_min_iff.mp hε'
  let a := p-ε
  let b := p+ε
  have ha := hnear (y := a) (by simp [a,abs_of_pos hε,hε1])
  have hb' := hnear (y := b) (by simp [b,abs_of_pos hε,hε1])
  obtain ⟨x,hx,hn⟩ : ∃ x ∈ R, ¬ ∃ u ∈ ({unitVecDeg a,-unitVecDeg b} : Finset Plane),
      Illuminates B u x := by
    by_contra! hn
    exact hr.2.2.not_ge ((minLights_le_of_illuminatesSet hn).trans
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hz' : z ∈ closure (interior B) := hb.closure_interior_eq.symm ▸ hz
  obtain ⟨y,⟨hy1,hy2⟩,hy⟩ := (mem_closure_iff.mp hz')
    ({w | leftForm a w < leftForm a x} ∩ {w | leftForm b w < leftForm b x})
    ((isOpen_lt (leftForm a).continuous_of_finiteDimensional continuous_const).inter
      (isOpen_lt (leftForm b).continuous_of_finiteDimensional continuous_const)) ⟨ha x hx,hb' x hx⟩
  have h1 : a < p := by dsimp [a]; linarith
  have h2 : p < b := by dsimp [b]; linarith
  have h3 : b < a+180 := by dsimp [a,b]; linarith
  exact ⟨a,b,h1,h2,h3,x,hx,missed_pair hb (hr.2.1 hx) (h1.trans h2) h3 hy hy1 hy2
    (fun hu => hn ⟨_,by simp,hu⟩) (fun hu => hn ⟨_,by simp,hu⟩)⟩

end ParallelPlanes
