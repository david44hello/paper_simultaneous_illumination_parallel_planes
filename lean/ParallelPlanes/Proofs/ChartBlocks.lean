-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.SectionChart
public import ParallelPlanes.Proofs.SeparateApart

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem chart_blocks {A M : Set Plane} {x y : Plane} (hA : IsConvexBody A) (hM : IsConvexBody M)
    (hx : x ∈ frontier A) (hy : y ∈ frontier M) (hap : Apart A x M y)
    (e f : Plane ≃ᵃ[ℝ] Z) (hef : e.linear = f.linear) :
    Blocks (e '' A) (e x) (f '' M) (f y) := by
  obtain ⟨g, hg, hAg, hMg⟩ := separate_apart hA hM hx hy hap
  let h : Z →ₗ[ℝ] ℝ := g.comp e.linear.symm.toLinearMap
  have heval : ∀ v : Plane, h (e.linear v) = g v := by
    intro v
    simp [h]
  have hval : ∀ z : Z, h z = h (1, 0) * z.1 + h (0, 1) * z.2 := by
    intro ⟨z1, z2⟩
    have hz : (z1, z2) = z1 • ((1 : ℝ), (0 : ℝ)) + z2 • ((0 : ℝ), (1 : ℝ)) :=
      Prod.ext (by simp) (by simp)
    calc
      h (z1, z2) = h (z1 • ((1 : ℝ), (0 : ℝ)) + z2 • ((0 : ℝ), (1 : ℝ))) := by rw [hz]
      _ = z1 * h (1, 0) + z2 * h (0, 1) := by
        simp only [map_add, map_smul, smul_eq_mul]
      _ = h (1, 0) * z1 + h (0, 1) * z2 := by rw [mul_comm z1, mul_comm z2]
  have hnz : h (1, 0) ≠ 0 ∨ h (0, 1) ≠ 0 := by
    by_cases h1 : h (1, 0) = 0
    · right
      intro h2
      apply hg
      ext v
      rw [← heval v, hval (e.linear v), h1, h2]
      simp
    · exact Or.inl h1
  refine ⟨h (1, 0), h (0, 1), hnz, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [← hval (e a), ← hval (e x), ← sub_nonpos, ← map_sub]
    have hsub : e a - e x = e.linear (a - x) := by
      have h1 : e ((a - x) +ᵥ x) = e.linear (a - x) +ᵥ e x := by rw [e.map_vadd]
      have h2 : e a = e.linear (a - x) + e x := by
        simpa only [vadd_eq_add, sub_add_cancel] using h1
      rw [h2]
      abel
    rw [hsub, heval, map_sub, sub_nonpos]
    exact hAg a ha
  · rintro _ ⟨m, hm, rfl⟩
    rw [← hval (f y), ← hval (f m), ← sub_nonneg, ← map_sub]
    have hsub : f m - f y = e.linear (m - y) := by
      have h1 : f ((m - y) +ᵥ y) = f.linear (m - y) +ᵥ f y := by rw [f.map_vadd]
      have h2 : f m = f.linear (m - y) + f y := by
        simpa only [vadd_eq_add, sub_add_cancel] using h1
      rw [hef, h2]
      abel
    rw [hsub, heval, map_sub, sub_nonneg]
    exact hMg m hm

end ParallelPlanes
