-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.FourLists
public import ParallelPlanes.Proofs.AxialWedge

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

private lemma linear_apply_pair (N : Z →ₗ[ℝ] ℝ) (x y : ℝ) :
    N (x, y) = x * N (1, 0) + y * N (0, 1) := by
  have h : ((x, y) : Z) = x • ((1, 0) : Z) + y • ((0, 1) : Z) :=
    Prod.ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul])
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma linear_ne_zero_coords {N : Z →ₗ[ℝ] ℝ} (hN : N ≠ 0) :
    N (1, 0) ≠ 0 ∨ N (0, 1) ≠ 0 := by
  by_cases h1 : N (1, 0) = 0
  · right
    intro h2
    apply hN
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rw [linear_apply_pair N x y, h1, h2]
    simp
  · exact Or.inl h1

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

theorem corner_rays {b c f : ℝ} (ha : IsConvexBody A) (hab : a < b) (hcf : c < f)
    (hl : (a,c) ∈ A) (hr : (b,c) ∈ A) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ((a,f) ∈ A → Illuminates A (1,1) (a,c)) ∧
    ((b,f) ∈ A → Illuminates A (-s,t) (b,c)) := by
  refine ⟨fun htop => ?_, fun htop => ?_⟩
  · refine illuminates_of_outwardNormal ha hl ?_ fun N hN => ?_
    · intro h0
      have h1 := congrArg Prod.fst h0
      simp at h1
    · have h1 : N (b, c) ≤ N (a, c) := hN.2.2 (b, c) hr
      have h2 : N (a, f) ≤ N (a, c) := hN.2.2 (a, f) htop
      rw [linear_apply_pair N b c, linear_apply_pair N a c] at h1
      rw [linear_apply_pair N a f, linear_apply_pair N a c] at h2
      have hnx : N (1, 0) ≤ 0 := by
        by_contra h
        linarith [mul_pos (sub_pos.2 hab) (not_le.1 h), sub_mul b a (N (1, 0))]
      have hny : N (0, 1) ≤ 0 := by
        by_contra h
        linarith [mul_pos (sub_pos.2 hcf) (not_le.1 h), sub_mul f c (N (0, 1))]
      rw [linear_apply_pair N 1 1]
      rcases linear_ne_zero_coords hN.2.1 with hne | hne
      · have : N (1, 0) < 0 := lt_of_le_of_ne hnx hne
        linarith
      · have : N (0, 1) < 0 := lt_of_le_of_ne hny hne
        linarith
  · refine illuminates_of_outwardNormal ha hr ?_ fun N hN => ?_
    · intro h0
      have h1 := congrArg Prod.snd h0
      simp at h1
      linarith
    · have h1 : N (a, c) ≤ N (b, c) := hN.2.2 (a, c) hl
      have h2 : N (b, f) ≤ N (b, c) := hN.2.2 (b, f) htop
      rw [linear_apply_pair N a c, linear_apply_pair N b c] at h1
      rw [linear_apply_pair N b f, linear_apply_pair N b c] at h2
      have hnx : 0 ≤ N (1, 0) := by
        by_contra h
        linarith [mul_neg_of_pos_of_neg (sub_pos.2 hab) (not_le.1 h), sub_mul b a (N (1, 0))]
      have hny : N (0, 1) ≤ 0 := by
        by_contra h
        linarith [mul_pos (sub_pos.2 hcf) (not_le.1 h), sub_mul f c (N (0, 1))]
      rw [linear_apply_pair N (-s) t, neg_mul]
      rcases linear_ne_zero_coords hN.2.1 with hne | hne
      · have h1' : 0 < s * N (1, 0) := mul_pos hs (lt_of_le_of_ne hnx hne.symm)
        have h2' : t * N (0, 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hny
        linarith
      · have h1' : 0 ≤ s * N (1, 0) := mul_nonneg (le_of_lt hs) hnx
        have h2' : t * N (0, 1) < 0 := mul_neg_of_pos_of_neg ht (lt_of_le_of_ne hny hne)
        linarith

end ParallelPlanes
