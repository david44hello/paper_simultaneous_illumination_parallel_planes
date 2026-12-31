-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma tie_plane_ext {x y : Plane} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) :
    x = y := by
  ext j
  fin_cases j
  · exact h₀
  · exact h₁

private def tie_form (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun x := u 0 * x 1 - u 1 * x 0
  map_add' x y := by
    change u 0 * (x 1 + y 1) - u 1 * (x 0 + y 0) =
      (u 0 * x 1 - u 1 * x 0) + (u 0 * y 1 - u 1 * y 0)
    ring
  map_smul' c x := by
    change u 0 * (c * x 1) - u 1 * (c * x 0) =
      c * (u 0 * x 1 - u 1 * x 0)
    ring

private lemma tie_form_ne {u : Plane} (hu : u ≠ 0) : tie_form u ≠ 0 := by
  intro h
  apply hu
  apply tie_plane_ext
  · have he := DFunLike.congr_fun h (WithLp.toLp 2 ![(0 : ℝ), 1] : Plane)
    change u 0 * 1 - u 1 * 0 = 0 at he
    change u 0 = 0
    simpa using he
  · have he := DFunLike.congr_fun h (WithLp.toLp 2 ![(1 : ℝ), 0] : Plane)
    change u 0 * 0 - u 1 * 1 = 0 at he
    change u 1 = 0
    simpa using he

private lemma tie_form_kernel {u x : Plane} (hu : u ≠ 0) (hx : tie_form u x = 0) :
    ∃ r : ℝ, r • u = x := by
  change u 0 * x 1 - u 1 * x 0 = 0 at hx
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro h
      apply hu
      exact tie_plane_ext h₀ h
    refine ⟨x 1 / u 1, tie_plane_ext ?_ ?_⟩
    · change x 1 / u 1 * u 0 = x 0
      rw [div_mul_eq_mul_div, div_eq_iff h₁]
      linarith only [hx]
    · change x 1 / u 1 * u 1 = x 1
      exact div_mul_cancel₀ _ h₁
  · refine ⟨x 0 / u 0, tie_plane_ext ?_ ?_⟩
    · change x 0 / u 0 * u 0 = x 0
      exact div_mul_cancel₀ _ h₀
    · change x 0 / u 0 * u 1 = x 1
      rw [div_mul_eq_mul_div, div_eq_iff h₀]
      linarith only [hx]

private lemma tie_direction {u x : Plane} (hu : u ≠ 0) (hx : x ≠ 0)
    (hg : tie_form u x = 0) : along u x ∨ along u (-x) := by
  obtain ⟨r, hr⟩ := tie_form_kernel hu hg
  have hr₀ : r ≠ 0 := by
    intro h
    apply hx
    rw [← hr, h, zero_smul]
  rcases lt_or_gt_of_ne hr₀ with hn | hp
  · exact Or.inr ⟨-r, neg_pos.mpr hn, by rw [neg_smul, hr]⟩
  · exact Or.inl ⟨r, hp, hr⟩

private lemma tie_transfer {K : Set Plane} {x u v : Plane} (h : along u v)
    (hl : Illuminates K v x ∨ Illuminates K (-v) x) :
    Illuminates K u x ∨ Illuminates K (-u) x := by
  obtain ⟨r, hr, rfl⟩ := h
  rw [← smul_neg] at hl
  have aux : ∀ w : Plane, Illuminates K (r • w) x → Illuminates K w x := by
    intro w hw
    have hw' := illuminates_smul_pos (inv_pos.mpr hr) hw
    rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hw'
  exact hl.imp (aux u) (aux (-u))

private lemma tie_levels {α : Type*} {T : Finset α} (hs : 3 ≤ T.card)
    (f : α → ℝ)
    (h : ∀ z ∈ T, ∀ b ∈ T, ∀ a ∈ T, f b < f z → f z < f a → False) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ f a = f b := by
  have ht : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image T f ht
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image T f ht
  by_contra hno
  have hsub : T ⊆ ({a, b} : Finset α) := by
    intro z hz
    by_cases hza : z = a
    · simp [hza]
    by_cases hzb : z = b
    · simp [hzb]
    have h₁ : f b < f z := by
      refine lt_of_le_of_ne (hbmin z hz) ?_
      intro e
      exact hno ⟨z, hz, b, hb, hzb, e.symm⟩
    have h₂ : f z < f a := by
      refine lt_of_le_of_ne (hamax z hz) ?_
      intro e
      exact hno ⟨z, hz, a, ha, hza, e⟩
    exact (h z hz b hb a ha h₁ h₂).elim
  have htwo : T.card ≤ 2 := by
    calc
      T.card ≤ ({a, b} : Finset α).card := Finset.card_le_card hsub
      _ ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  omega

theorem axis_tie (hc : Bodies C) (hp : IsPacking C P) {T : Finset (Mark t)}
    (ht : T ⊆ P) (hs : 3 ≤ T.card) (i : Fin t) (hi : ∀ a ∈ T, a.1 = i)
    {u : Plane} (hu : u ≠ 0) (hm : ∀ a ∈ T, ¬ CoveredAxis C a u) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ along u (b.2 - a.2) := by
  let g := tie_form u
  obtain ⟨v, hv, hgv, hlight⟩ := axis_lights g (tie_form_ne hu)
  have hfront : ∀ a ∈ T, a.2 ∈ frontier (C i) := by
    intro a ha
    have hf := hp.1 a (ht ha)
    rw [hi a ha] at hf
    exact hf
  have hmid : ∀ z ∈ T, ∀ b ∈ T, ∀ a ∈ T,
      g b.2 < g z.2 → g z.2 < g a.2 → False := by
    intro z hz b hb a ha h₁ h₂
    have hl := hlight (C i) (hc i)
      a.2 ((hc i).frontier_subset (hfront a ha))
      b.2 ((hc i).frontier_subset (hfront b hb))
      z.2 (hfront z hz) h₁ h₂
    apply hm z hz
    change Illuminates (C z.1) u z.2 ∨ Illuminates (C z.1) (-u) z.2
    rw [hi z hz]
    rcases tie_direction hu hv hgv with h | h
    · exact tie_transfer h hl
    · have hl' : Illuminates (C i) (-v) z.2 ∨ Illuminates (C i) (-(-v)) z.2 := by
        rw [neg_neg]
        exact hl.symm
      exact tie_transfer h hl'
  obtain ⟨a, ha, b, hb, hab, he⟩ :=
    tie_levels hs (fun a => g a.2) hmid
  have hne : b.2 - a.2 ≠ 0 := by
    intro hd
    exact hab (Prod.ext ((hi a ha).trans (hi b hb).symm) (sub_eq_zero.mp hd).symm)
  have hzero : g (b.2 - a.2) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he.symm
  rcases tie_direction hu hne hzero with h | h
  · exact ⟨a, ha, b, hb, hab, h⟩
  · rw [neg_sub] at h
    exact ⟨b, hb, a, ha, hab.symm, h⟩

end ParallelPlanes
