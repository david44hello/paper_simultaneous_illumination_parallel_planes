-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.BaseSupport

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem ready_tie {n : ℕ} {B H : Set (Euc n)} {K : Set (Space n)}
    (h : Over B K) (hc : Crossed H K) (hs : H ⊆ B)
    (hsat : ∃ p ∈ H, slice K p = square)
    {p : Euc n} {z d : Z} {u : Euc n} (hl : Illuminates (convexHull ℝ H) u p)
    (hr : Protects (slice K p) z d) {f : Dual n} (hf : UnitSupport K (p,z) f)
    (he : f (0,d) = 0) : f (u,0) < 0 := by
  let g : Z →ₗ[ℝ] ℝ :=
    { toFun := fun w => f (0, w)
      map_add' := fun w₁ w₂ => by
        have hadd : ((0 : Euc n), w₁ + w₂) = ((0 : Euc n), w₁) + ((0 : Euc n), w₂) :=
          Prod.ext (by simp) (by simp)
        rw [hadd, map_add]
      map_smul' := fun r w => by
        have hsmul : ((0 : Euc n), r • w) = r • ((0 : Euc n), w) :=
          Prod.ext (by simp) (by simp)
        rw [hsmul, map_smul]
        rfl }
  have hsplit : ∀ (q : Euc n) (w : Z), f (q, w) = f (q, 0) + g w := fun q w => by
    have hqw : (q, w) = (q, (0 : Z)) + ((0 : Euc n), w) :=
      Prod.ext (by simp) (by simp)
    rw [hqw, map_add]
    rfl
  have hg_max : ∀ w ∈ slice K p, g w ≤ g z := fun w hw => by
    have hfw : f (p, w) ≤ f (p, z) := hf.2.2 (p, w) hw
    rw [hsplit p w, hsplit p z] at hfw
    linarith
  have hH_hne : (∀ q ∈ H, f (q, 0) ≤ f (p, 0)) ∧ ∃ q : Euc n, f (q, 0) ≠ 0 := by
    by_cases hg : g = 0
    · constructor
      · intro q hq
        have hqB : q ∈ Prod.fst '' K := by
          rw [h.2.2]
          exact hs hq
        obtain ⟨⟨q', w⟩, hqwK, hq'⟩ := hqB
        have hqq : q' = q := hq'
        rw [hqq] at hqwK
        have hfw : f (q, w) ≤ f (p, z) := hf.2.2 (q, w) hqwK
        rw [hsplit q w, hsplit p z, hg] at hfw
        simp only [LinearMap.zero_apply, add_zero] at hfw
        exact hfw
      · by_contra hcontra
        have hzero : ∀ q : Euc n, f (q, 0) = 0 := fun q =>
          Classical.byContradiction fun hq => hcontra ⟨q, hq⟩
        have hf0 : f = 0 := ContinuousLinearMap.ext fun ⟨q, w⟩ => by
          rw [hsplit q w, hzero q, hg]
          simp
        have hfn : ‖f‖ = 1 := hf.2.1
        rw [hf0, norm_zero] at hfn
        linarith
    · obtain ⟨hcross, hsq⟩ := hr g hg hg_max he
      constructor
      · intro q hq
        obtain ⟨hsub, hhor, hver⟩ := hc q hq
        obtain ⟨w, hw, hgw⟩ := hcross (slice K q) hsub hhor hver
        have hfw : f (q, w) ≤ f (p, z) := hf.2.2 (q, w) hw
        rw [hsplit q w, hsplit p z] at hfw
        linarith
      · by_contra hcontra
        have hzero : ∀ q : Euc n, f (q, 0) = 0 := fun q =>
          Classical.byContradiction fun hq => hcontra ⟨q, hq⟩
        obtain ⟨p₀, hp₀H, hsat_eq⟩ := hsat
        obtain ⟨w, hw_sq, hlt⟩ := hsq
        have hwK : (p₀, w) ∈ K := by
          change w ∈ slice K p₀
          rw [hsat_eq]
          exact hw_sq
        have hfw : f (p₀, w) ≤ f (p, z) := hf.2.2 (p₀, w) hwK
        rw [hsplit p₀ w, hsplit p z, hzero p₀, hzero p] at hfw
        linarith
  have hconv : Convex ℝ {q : Euc n | f (q, 0) ≤ f (p, 0)} := by
    intro x hx y hy a b ha hb hab
    change f (x, 0) ≤ f (p, 0) at hx
    change f (y, 0) ≤ f (p, 0) at hy
    change f (a • x + b • y, 0) ≤ f (p, 0)
    have hcomb : (a • x + b • y, (0 : Z)) = a • (x, (0 : Z)) + b • (y, (0 : Z)) :=
      Prod.ext (by simp) (by simp)
    rw [hcomb, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    calc a * f (x, 0) + b * f (y, 0)
        ≤ a * f (p, 0) + b * f (p, 0) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * f (p, 0) := (add_mul a b (f (p, 0))).symm
      _ = f (p, 0) := by rw [hab, one_mul]
  have hm : ∀ q ∈ convexHull ℝ H, f (q, 0) ≤ f (p, 0) := fun q hq =>
    convexHull_min (fun r hr => hH_hne.1 r hr) hconv hq
  exact base_negative f hm hH_hne.2 hl

end ParallelPlanes
