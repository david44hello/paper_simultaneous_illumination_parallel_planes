-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ}

private lemma continuous_flag_eval (v : Space n) :
    Continuous (fun a : Flag n => a.2 v) :=
  continuous_snd.clm_apply continuous_const

theorem compact_perturb {S : Set (Flag n)} (hs : IsCompact S) (d v : Space n)
    (h : ∀ a ∈ S, a.2 d ≤ 0 ∧ (a.2 d = 0 → a.2 v < 0)) :
    ∃ t : ℝ, 0 < t ∧ ∀ a ∈ S, a.2 (d + t • v) < 0 := by
  let T := S ∩ {a : Flag n | 0 ≤ a.2 v}
  have hT : IsCompact T :=
    hs.inter_right (isClosed_le continuous_const (continuous_flag_eval v))
  suffices ∃ t : ℝ, 0 < t ∧ ∀ a ∈ T, a.2 d + t * a.2 v < 0 by
    obtain ⟨t, ht, hneg⟩ := this
    refine ⟨t, ht, ?_⟩
    intro a ha
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hav : 0 ≤ a.2 v
    · exact hneg a ⟨ha, hav⟩
    · have htv : t * a.2 v < 0 :=
        mul_neg_of_pos_of_neg ht (lt_of_not_ge hav)
      linarith only [(h a ha).1, htv]
  by_cases hne : T.Nonempty
  · obtain ⟨b, hb, hbd⟩ :=
      hT.exists_isMaxOn hne (continuous_flag_eval d).continuousOn
    obtain ⟨c, hc, hcv⟩ :=
      hT.exists_isMaxOn hne (continuous_flag_eval v).continuousOn
    have hbd_neg : b.2 d < 0 := by
      refine lt_of_le_of_ne (h b hb.1).1 ?_
      intro he
      exact (not_lt_of_ge hb.2) ((h b hb.1).2 he)
    have hc_pos : 0 < c.2 v + 1 :=
      add_pos_of_nonneg_of_pos hc.2 one_pos
    let t : ℝ := -b.2 d / (c.2 v + 1)
    have ht : 0 < t := div_pos (neg_pos.mpr hbd_neg) hc_pos
    have he : t * (c.2 v + 1) = -b.2 d :=
      div_mul_cancel₀ _ hc_pos.ne'
    refine ⟨t, ht, ?_⟩
    intro a ha
    have had : a.2 d ≤ b.2 d := hbd ha
    have hav : a.2 v ≤ c.2 v := hcv ha
    have hmul : t * a.2 v ≤ t * c.2 v :=
      mul_le_mul_of_nonneg_left hav ht.le
    linarith only [had, hmul, he, ht]
  · exact ⟨1, one_pos, fun a ha => (hne ⟨a, ha⟩).elim⟩

open Metric in
theorem compact_support {K : Set (Space n)} (hk : IsCompact K) :
    IsCompact {a : Flag n | UnitSupport K a.1 a.2} := by
  letI : ProperSpace (Dual n) := FiniteDimensional.proper ℝ (Dual n)
  let C (y : Space n) : Set (Flag n) := {a | a.2 y ≤ a.2 a.1}
  have heval : Continuous (fun a : Flag n => a.2 a.1) :=
    continuous_snd.clm_apply continuous_fst
  have hC (y : Space n) : IsClosed (C y) :=
    isClosed_le (continuous_flag_eval y) heval
  have he : {a : Flag n | UnitSupport K a.1 a.2} =
      (K ×ˢ Metric.sphere (0 : Dual n) 1) ∩ (⋂ y ∈ K, C y) := by
    ext a
    simp only [UnitSupport, mem_setOf_eq, mem_inter_iff, mem_prod,
      Metric.mem_sphere, dist_zero_right, mem_iInter, C, and_assoc]
  rw [he]
  exact (hk.prod (isCompact_sphere (0 : Dual n) 1)).inter_right
    (isClosed_iInter fun y => isClosed_iInter fun _ => hC y)

theorem of_unit_support {K : Set (Space n)} (hk : IsConvexBody K) {x d : Space n}
    (hx : x ∈ K) (hd : d ≠ 0) (h : ∀ f, UnitSupport K x f → f d < 0) :
    Illuminates K d x := by
  by_cases hi : x ∈ interior K
  · exact illuminates_of_mem_interior hd hi
  have hfr : x ∈ frontier K := by
    rw [hk.frontier_eq_sdiff]
    exact ⟨hx, hi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hk hfr hd).2
  intro N hN
  let f : Dual n := ⟨N, N.continuous_of_finiteDimensional⟩
  have hf : f ≠ 0 := by
    intro he
    apply hN.2.1
    exact congrArg (fun g : Dual n => g.toLinearMap) he
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hinv : 0 < ‖f‖⁻¹ := inv_pos.mpr hp
  have hu : UnitSupport K x (‖f‖⁻¹ • f) := by
    refine ⟨hx, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv, inv_mul_cancel₀ hp.ne']
    · intro y hy
      change ‖f‖⁻¹ * N y ≤ ‖f‖⁻¹ * N x
      exact mul_le_mul_of_nonneg_left (hN.2.2 y hy) hinv.le
  have hneg := h _ hu
  change ‖f‖⁻¹ * N d < 0 at hneg
  by_contra! hnonneg
  exact (not_lt_of_ge (mul_nonneg hinv.le hnonneg)) hneg

end ParallelPlanes
