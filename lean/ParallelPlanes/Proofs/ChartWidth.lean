-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.SectionChart

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem chart_width {A : Set Plane} {a b : Plane} (ha : AreAntipodal A a b)
    (e : Plane ≃ᵃ[ℝ] Z) {x X : ℝ} (hX : 0 < X) (hl : e a = (x,0))
    (hr : e b = (x+X,0)) :
    ∃ s : ℝ, ∀ z ∈ e '' A, x ≤ z.1+s*z.2 ∧ z.1+s*z.2 ≤ x+X := by
  obtain ⟨_, _, L, hLab, hL⟩ := ha
  let f : Z →ₗ[ℝ] ℝ := L.comp e.linear.symm.toLinearMap
  have hsub : ∀ p q : Plane, f (e p - e q) = L p - L q := by
    intro p q
    have h1 : e p - e q = e.linear (p - q) := by
      have h2 : e p -ᵥ e q = e.linear (p -ᵥ q) := by
        calc e p -ᵥ e q = e ((p -ᵥ q) +ᵥ q) -ᵥ e q := by rw [vsub_vadd]
          _ = (e.linear (p -ᵥ q) +ᵥ e q) -ᵥ e q := by rw [e.map_vadd]
          _ = e.linear (p -ᵥ q) := by rw [vadd_vsub]
      calc e p - e q = e p -ᵥ e q := Prod.ext rfl rfl
        _ = e.linear (p -ᵥ q) := h2
        _ = e.linear (p - q) := by rw [vsub_eq_sub]
    rw [h1]
    change L (e.linear.symm (e.linear (p - q))) = L p - L q
    rw [e.linear.symm_apply_apply, map_sub]
  have hf_eval : ∀ z : Z, f z = z.1 * f (1, 0) + z.2 * f (0, 1) := by
    intro z
    have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    calc f z = f (z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ))) := congrArg f hz
      _ = z.1 * f (1, 0) + z.2 * f (0, 1) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hba : e b - e a = (X, 0) := by
    rw [hr, hl]
    ext <;> simp
  have hfba : f (X, 0) = L b - L a := by
    rw [← hba, hsub]
  have hfX : X * f (1, 0) = L b - L a := by
    have h1 := hf_eval (X, 0)
    dsimp only at h1
    linarith
  have hc1 : 0 < f (1, 0) := by nlinarith
  let s : ℝ := f (0, 1) / f (1, 0)
  have hs : s * f (1, 0) = f (0, 1) := div_mul_cancel₀ (f (0, 1)) (ne_of_gt hc1)
  refine ⟨s, ?_⟩
  rintro z ⟨w, hw, rfl⟩
  have hwa1 : (e w - e a).1 = (e w).1 - x := by
    rw [hl]; simp
  have hwa2 : (e w - e a).2 = (e w).2 := by
    rw [hl]; simp
  have hkey : ((e w).1 + s * (e w).2 - x) * f (1, 0) = L w - L a := by
    have h1 := hf_eval (e w - e a)
    rw [hsub w a, hwa1, hwa2] at h1
    calc ((e w).1 + s * (e w).2 - x) * f (1, 0)
        = ((e w).1 - x) * f (1, 0) + (e w).2 * (s * f (1, 0)) := by ring
      _ = ((e w).1 - x) * f (1, 0) + (e w).2 * f (0, 1) := by rw [hs]
      _ = L w - L a := h1.symm
  have hlo : 0 ≤ ((e w).1 + s * (e w).2 - x) * f (1, 0) := by
    linarith [(hL w hw).1]
  have hhi : ((e w).1 + s * (e w).2 - x) * f (1, 0) ≤ X * f (1, 0) := by
    linarith [(hL w hw).2]
  exact ⟨by nlinarith, by nlinarith⟩

end ParallelPlanes
