-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SampleHits

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem packing_tuple {t : ℕ} {C : Family t} (hc : Bodies C) (m : ℕ)
    (f : Fin m → Boundary C) (h : ∀ i j, i ≠ j → ¬∃ q, Lit (f i) q ∧ Lit (f j) q) :
    m ≤ packing C := by
  obtain ⟨D, hD⟩ := finite_angles hc
  have hf : Function.Injective (fun i => (f i).val) := by
    intro i j heq
    have he : f i = f j := Subtype.ext heq
    by_contra hij
    obtain ⟨q, _, hq⟩ := hD (f i)
    exact h i j hij ⟨q, hq, he ▸ hq⟩
  let P : Finset (Fin t × Plane) :=
    Finset.univ.image (fun i => (f i).val)
  have hcard : P.card = m := by
    unfold P
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hP : IsPacking C P := by
    constructor
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (f i).property
    · intro a ha b hb hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      have hij : i ≠ j := fun e => hne (congrArg (fun l => (f l).val) e)
      rintro ⟨u, hu, hv⟩
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu.1
      have hunit : ‖(‖u‖)⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      obtain ⟨q, _, hq⟩ := exists_angle_unitVecDeg hunit
      have hi := illuminates_smul_pos (inv_pos.mpr hpos) hu
      have hj := illuminates_smul_pos (inv_pos.mpr hpos) hv
      rw [hq] at hi hj
      exact h i j hij ⟨q, hi, hj⟩
  obtain ⟨U, hU, hs⟩ := simultaneous_attained hc
  have hbound : ∀ Q, IsPacking C Q → Q.card ≤ simultaneous C := by
    intro Q hQ
    have hchoose : ∀ a : ↥Q, ∃ u : ↥U, Illuminates (C a.val.1) u.val a.val.2 := by
      intro a
      obtain ⟨u, hu, hl⟩ := hs a.val.1 a.val.2 (hQ.1 a.val a.property)
      exact ⟨⟨u, hu⟩, hl⟩
    choose g hg using hchoose
    have hinj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      by_contra hne
      apply hQ.2 a.val a.property b.val b.property hne
      refine ⟨(g b).val, ?_, hg b⟩
      rw [← hab]
      exact hg a
    rw [← hU]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj
  unfold packing
  refine le_csSup ?_ ?_
  · refine ⟨simultaneous C, ?_⟩
    rintro n ⟨Q, hQ, rfl⟩
    exact hbound Q hQ
  · exact ⟨P, hP, hcard⟩

end ParallelPlanes
