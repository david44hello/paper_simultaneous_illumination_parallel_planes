-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private theorem small_outside (S : Finset ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ r ∉ S := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := exists_between hε
    exact ⟨r, hr, hrε, by simp⟩
  | @insert a S _ ih =>
    intro ε hε
    obtain ⟨r, hr, hrε, hrS⟩ := ih ε hε
    by_cases h : r = a
    · subst a
      obtain ⟨s, hs, hsr, hsS⟩ := ih r hr
      exact ⟨s, hs, hsr.trans hrε, by simp [hsr.ne, hsS]⟩
    · exact ⟨r, hr, hrε, by simp [h, hrS]⟩

private theorem perturb_avoiding {W : Set Plane} (ho : IsOpen W)
    {x : Plane} (hx : x ∈ W) (v : Plane) (S : Finset ℝ) :
    ∃ r : ℝ, x + r • v ∈ W ∧ r ∉ S := by
  let f : ℝ → Plane := fun r => x + r • v
  have hf : Continuous f := by
    unfold f
    fun_prop
  have h0 : (0 : ℝ) ∈ f ⁻¹' W := by
    change x + (0 : ℝ) • v ∈ W
    simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (ho.preimage hf) 0 h0
  obtain ⟨r, hr, hrε, hrS⟩ := small_outside S ε hε
  refine ⟨r, ?_, hrS⟩
  change r ∈ f ⁻¹' W
  apply hball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
  exact hrε

theorem generic_ray (P : Finset (Mark t)) {W : Set Plane} (ho : IsOpen W) (hne : W.Nonempty) :
    ∃ u ∈ W, u ≠ 0 ∧ avoids P u := by
  obtain ⟨x, hx⟩ := hne
  let e₀ : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : Plane := WithLp.toLp 2 ![(0 : ℝ), 1]
  obtain ⟨r, hy, hr⟩ := perturb_avoiding ho hx e₀ {-(x 0)}
  let y : Plane := x + r • e₀
  have hy0 : y 0 ≠ 0 := by
    change x 0 + r * 1 ≠ 0
    intro h
    apply hr
    apply Finset.mem_singleton.mpr
    linarith only [h]
  let bad : Mark t × Mark t → ℝ := fun p =>
    let d := p.2.2 - p.1.2
    y 0 * d 1 / d 0 - y 1
  obtain ⟨s, hu, hs⟩ :=
    perturb_avoiding ho hy e₁ ((P.product P).image bad)
  let u : Plane := y + s • e₁
  have hu0 : u 0 = y 0 := by
    change y 0 + s * 0 = y 0
    ring
  have hu1 : u 1 = y 1 + s := by
    change y 1 + s * 1 = y 1 + s
    ring
  refine ⟨u, hu, ?_, ?_⟩
  · intro h
    apply hy0
    calc
      y 0 = u 0 := hu0.symm
      _ = (0 : Plane) 0 := congrArg (fun z : Plane => z 0) h
      _ = 0 := rfl
  · intro a ha b hb _ _ hab
    obtain ⟨c, hc, heq⟩ := hab
    apply hs
    refine Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    change y 0 * (b.2 - a.2) 1 / (b.2 - a.2) 0 - y 1 = s
    rw [← heq]
    change y 0 * (c * u 1) / (c * u 0) - y 1 = s
    rw [hu0, hu1]
    apply sub_eq_iff_eq_add.mpr
    apply (div_eq_iff (mul_ne_zero hc.ne' hy0)).mpr
    ring

theorem generic_lit (hc : Bodies C) (hp : IsPacking C P) {a : Mark t} (ha : a ∈ P) :
    ∃ u ∈ rays C a, u ≠ 0 ∧ avoids P u := by
  refine generic_ray P (W := rays C a)
    (isOpen_illuminating_dirs (C a.1) a.2) ?_
  obtain ⟨y, hy⟩ := (hc a.1).interior_nonempty
  have hx := hp.1 a ha
  rw [(hc a.1).frontier_eq_sdiff] at hx
  refine ⟨y - a.2, ?_⟩
  change Illuminates (C a.1) (y - a.2) a.2
  refine ⟨sub_ne_zero.mpr ?_, 1, one_pos, ?_⟩
  · intro he
    apply hx.2
    rw [← he]
    exact hy
  · rw [one_smul, add_comm, sub_add_cancel]
    exact hy

end ParallelPlanes
