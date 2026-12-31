-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma axis_angle {v : Plane} (hv : v ≠ 0) :
    ∃ q : ℝ, ∀ (K : Set Plane) (x : Plane),
      Illuminates K (unitVecDeg q) x ↔ Illuminates K v x := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hn : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  obtain ⟨q, _, hq⟩ := exists_angle_unitVecDeg hn
  refine ⟨q, ?_⟩
  intro K x
  rw [← hq]
  constructor
  · intro hl
    have hl' := illuminates_smul_pos hp hl
    rwa [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at hl'
  · exact illuminates_smul_pos (inv_pos.mpr hp)

private lemma axis_endpoint {K : Set Plane} (hK : IsConvexBody K)
    (g : Plane →ₗ[ℝ] ℝ) {v x : Plane} (hv : v ≠ 0) (hgv : g v = 0)
    (hx : x ∈ K) (hu : ∀ z ∈ K, z ≠ x → g z ≠ g x) :
    x ∈ frontier K ∧ ¬ Illuminates K v x ∧ ¬ Illuminates K (-v) x := by
  have hno : ∀ d : Plane, g d = 0 → ¬ Illuminates K d x := by
    intro d hgd
    rintro ⟨hd, s, hs, hmem⟩
    have hne : x + s • d ≠ x := by
      intro heq
      have hz : s • d = 0 := add_left_cancel (heq.trans (add_zero x).symm)
      exact (smul_ne_zero hs.ne' hd) hz
    apply hu _ (interior_subset hmem) hne
    rw [map_add, map_smul, hgd, smul_zero, add_zero]
  have hn := hno v hgv
  refine ⟨?_, hn, hno (-v) (by rw [map_neg, hgv, neg_zero])⟩
  rw [hK.frontier_eq_sdiff]
  exact ⟨hx, fun hi => hn (illuminates_of_mem_interior hv hi)⟩

theorem missed_extrema {t : ℕ} {C : Family t} (h : Bodies C)
    (g : Plane →ₗ[ℝ] ℝ) (a b : Fin t → Plane) (hg : g ≠ 0)
    (he : ∀ i, a i ∈ C i ∧ b i ∈ C i ∧
      (∀ z ∈ C i, z ≠ a i → g z < g (a i)) ∧ (∀ z ∈ C i, z ≠ b i → g (b i) < g z)) :
    ∃ u v, (AxisMiss C u v).Finite ∧ (AxisMiss C u v).ncard ≤ 2*t ∧
      ∀ i, ∃ x ∈ AxisMiss C u v, x.val = (i,a i) := by
  obtain ⟨v, hv, hgv, hlight⟩ := axis_lights g hg
  obtain ⟨u, hu⟩ := axis_angle hv
  obtain ⟨w, hw⟩ := axis_angle (neg_ne_zero.mpr hv)
  have ha (i : Fin t) :=
    axis_endpoint (h i) g hv hgv (he i).1
      (fun z hz hne => ((he i).2.2.1 z hz hne).ne)
  have hb (i : Fin t) :=
    axis_endpoint (h i) g hv hgv (he i).2.1
      (fun z hz hne => ((he i).2.2.2 z hz hne).ne')
  let A : Fin t → Boundary C := fun i => ⟨(i, a i), (ha i).1⟩
  let B : Fin t → Boundary C := fun i => ⟨(i, b i), (hb i).1⟩
  let F : Fin t ⊕ Fin t → Boundary C := Sum.elim A B
  let S : Finset (Boundary C) := Finset.univ.image F
  have hsub : AxisMiss C u w ⊆ (S : Set (Boundary C)) := by
    rintro ⟨⟨i, z⟩, hz⟩ hmiss
    change ¬ Illuminates (C i) (unitVecDeg u) z ∧
      ¬ Illuminates (C i) (unitVecDeg w) z at hmiss
    change (⟨(i, z), hz⟩ : Boundary C) ∈ Finset.univ.image F
    rw [Finset.mem_image]
    by_cases hza : z = a i
    · subst z
      exact ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
    by_cases hzb : z = b i
    · subst z
      exact ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
    obtain ⟨hai, hbi, hmax, hmin⟩ := he i
    have hzC := (h i).frontier_subset hz
    rcases hlight (C i) (h i) (a i) hai (b i) hbi z hz
        (hmin z hzC hzb) (hmax z hzC hza) with hl | hl
    · exact False.elim (hmiss.1 ((hu (C i) z).mpr hl))
    · exact False.elim (hmiss.2 ((hw (C i) z).mpr hl))
  have hcard : S.card ≤ 2 * t := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin t ⊕ Fin t)).card :=
        Finset.card_image_le
      _ = 2 * t := by simp [Fintype.card_sum, two_mul]
  refine ⟨u, w, S.finite_toSet.subset hsub, ?_, ?_⟩
  · calc
      (AxisMiss C u w).ncard ≤ (S : Set (Boundary C)).ncard :=
        Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := by simp
      _ ≤ 2 * t := hcard
  · intro i
    refine ⟨A i, ?_, rfl⟩
    change ¬ Illuminates (C i) (unitVecDeg u) (a i) ∧
      ¬ Illuminates (C i) (unitVecDeg w) (a i)
    exact ⟨fun hl => (ha i).2.1 ((hu (C i) (a i)).mp hl),
      fun hl => (ha i).2.2 ((hw (C i) (a i)).mp hl)⟩

end ParallelPlanes
