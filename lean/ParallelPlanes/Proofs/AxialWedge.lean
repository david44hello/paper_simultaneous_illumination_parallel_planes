-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Seven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

private lemma linear_apply_pair (N : Z →ₗ[ℝ] ℝ) (x y : ℝ) :
    N (x, y) = x * N (1, 0) + y * N (0, 1) := by
  have hxy : ((x, y) : Z) = x • ((1, 0) : Z) + y • ((0, 1) : Z) := by
    apply Prod.ext <;> simp
  rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma linear_ne_zero_coords {N : Z →ₗ[ℝ] ℝ} (hN : N ≠ 0) :
    N (1, 0) ≠ 0 ∨ N (0, 1) ≠ 0 := by
  by_contra h
  have h1 : N (1, 0) = 0 := by
    by_contra hne
    exact h (Or.inl hne)
  have h2 : N (0, 1) = 0 := by
    by_contra hne
    exact h (Or.inr hne)
  apply hN
  refine LinearMap.ext fun z => ?_
  rcases z with ⟨x, y⟩
  rw [linear_apply_pair N x y, h1, h2]
  simp

private lemma illuminates_of_outwardNormal {K : Set Z} (hK : IsConvexBody K)
    {x v : Z} (hx : x ∈ K) (hv : v ≠ 0)
    (hN : ∀ N : Z →ₗ[ℝ] ℝ, IsOutwardNormal K x N → N v < 0) :
    Illuminates K v x := by
  by_cases hxi : x ∈ interior K
  · exact illuminates_of_mem_interior hv hxi
  · have hxf : x ∈ frontier K := by
      rw [hK.frontier_eq_sdiff]
      exact ⟨hx, hxi⟩
    exact (illuminates_iff_forall_outwardNormal_neg hK hxf hv).2 hN

theorem axial_down (hm : Axial M a) {s : ℝ} (hh : 0 < h) (hs : h < s) :
    Illuminates M (-s,h) (a+1,0) := by
  have hv : ((-s, h) : Z) ≠ 0 := by
    intro h0
    have h2 := congrArg Prod.snd h0
    simp at h2
    linarith
  refine illuminates_of_outwardNormal hm.body hm.right hv fun N hN => ?_
  have ha1 : 0 < a + 1 := by linarith [hm.nonneg]
  have hleft : N (a, 0) ≤ N (a + 1, 0) := hN.2.2 (a, 0) hm.left
  have hhigh : N (0, a + 1) ≤ N (a + 1, 0) := hN.2.2 (0, a + 1) hm.high
  rw [linear_apply_pair N a 0, linear_apply_pair N (a + 1) 0] at hleft
  rw [linear_apply_pair N 0 (a + 1), linear_apply_pair N (a + 1) 0] at hhigh
  simp only [add_mul, one_mul, zero_mul, add_zero] at hleft
  simp only [zero_mul, zero_add, add_zero] at hhigh
  have hA : 0 ≤ N (1, 0) := by linarith
  have hBA : N (0, 1) ≤ N (1, 0) := le_of_mul_le_mul_left hhigh ha1
  rw [linear_apply_pair N (-s) h, neg_mul]
  rcases lt_or_eq_of_le hA with hApos | hA0
  · have h1 : h * N (0, 1) ≤ h * N (1, 0) := mul_le_mul_of_nonneg_left hBA hh.le
    have h2 : h * N (1, 0) < s * N (1, 0) := mul_lt_mul_of_pos_right hs hApos
    linarith
  · have hBne : N (0, 1) ≠ 0 := by
      rcases linear_ne_zero_coords hN.2.1 with h1 | h2
      · exact absurd hA0.symm h1
      · exact h2
    have hB0 : N (0, 1) ≤ 0 := by linarith
    have hBneg : N (0, 1) < 0 := lt_of_le_of_ne hB0 hBne
    rw [← hA0, mul_zero, neg_zero, zero_add]
    exact mul_neg_of_pos_of_neg hh hBneg

theorem axial_origin (hm : Axial M 0) : Illuminates M (1,1) (0,0) := by
  have hv : ((1, 1) : Z) ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    simp at h1
  refine illuminates_of_outwardNormal hm.body hm.left hv fun N hN => ?_
  have hright : N (0 + 1, 0) ≤ N (0, 0) := hN.2.2 (0 + 1, 0) hm.right
  have hhigh : N (0, 0 + 1) ≤ N (0, 0) := hN.2.2 (0, 0 + 1) hm.high
  have h0 : N (0, 0) = 0 := by
    rw [linear_apply_pair N 0 0]
    simp
  simp only [zero_add, h0] at hright hhigh
  rw [linear_apply_pair N 1 1]
  simp only [one_mul]
  rcases linear_ne_zero_coords hN.2.1 with h1 | h2
  · have h1' : N (1, 0) < 0 := lt_of_le_of_ne hright h1
    linarith
  · have h2' : N (0, 1) < 0 := lt_of_le_of_ne hhigh h2
    linarith

end ParallelPlanes
