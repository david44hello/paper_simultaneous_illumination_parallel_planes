-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma extreme_weighted_eq {d : ℕ} {K : Set (Euc d)}
    {x y z : Euc d} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K.extremePoints ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a • x + b • y = (a + b) • z) : x = z := by
  have hab : 0 < a + b := add_pos ha hb
  have hs : z ∈ openSegment ℝ x y := by
    refine ⟨(a + b)⁻¹ * a, (a + b)⁻¹ * b,
      mul_pos (inv_pos.mpr hab) ha, mul_pos (inv_pos.mpr hab) hb, ?_, ?_⟩
    · rw [← mul_add, inv_mul_cancel₀ hab.ne']
    · rw [mul_smul, mul_smul, ← smul_add, h, ← mul_smul,
        inv_mul_cancel₀ hab.ne', one_smul]
  have he := hz.2
  grind

private lemma extreme_on_line {d : ℕ} {K : Set (Euc d)}
    {x y z : Euc d} (hx : x ∈ K.extremePoints ℝ)
    (hy : y ∈ K.extremePoints ℝ) (hz : z ∈ K.extremePoints ℝ)
    (hxy : x ≠ y) {t : ℝ} (ht : t • (y - x) = z - x) :
    z = x ∨ z = y := by
  have he : z = t • y - t • x + x := by
    rw [← smul_sub, ht, sub_add_cancel]
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · left
    apply extreme_weighted_eq hz.1 hy.1 hx
      (show (0 : ℝ) < 1 from zero_lt_one) (neg_pos.mpr hneg)
    simp only [he, add_smul, one_smul, neg_smul]
    abel
  · left
    simpa [hzero] using he
  · rcases lt_trichotomy t 1 with hlt | hone | hgt
    · left
      symm
      apply extreme_weighted_eq hx.1 hy.1 hz (sub_pos.mpr hlt) hpos
      simp only [sub_add_cancel, one_smul, he, sub_smul]
      abel
    · right
      simpa [hone] using he
    · exfalso
      apply hxy
      apply extreme_weighted_eq hx.1 hz.1 hy (sub_pos.mpr hgt)
        (show (0 : ℝ) < 1 from zero_lt_one)
      simp only [sub_add_cancel, one_smul, he, sub_smul]
      abel

private lemma span_eq_line_of_finrank_le_one {d : ℕ} {F : Set (Euc d)}
    {x y : Euc d} (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) ≤ 1) :
    Submodule.span ℝ ({y - x} : Set (Euc d)) = vectorSpan ℝ F ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 1 := by
  have hmem : y - x ∈ vectorSpan ℝ F :=
    vsub_mem_vectorSpan ℝ hy hx
  have hle : Submodule.span ℝ ({y - x} : Set (Euc d)) ≤ vectorSpan ℝ F := by
    apply Submodule.span_le.mpr
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    rw [hv]
    exact hmem
  have hrank : Module.finrank ℝ
      (Submodule.span ℝ ({y - x} : Set (Euc d))) = 1 := by
    apply finrank_span_singleton
    exact sub_ne_zero.mpr hxy.symm
  have heq : Submodule.span ℝ ({y - x} : Set (Euc d)) = vectorSpan ℝ F := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [hrank]
    exact hd
  refine ⟨heq, ?_⟩
  rw [← heq, hrank]

theorem degenerate_fiber {n : ℕ} (P : Project n) {K : Set (Euc (n+2))} (hk : IsConvexBody K)
    {p : Euc n} (hd : fiberDim (r := 2) P K p ≤ 1) :
    let S := {x ∈ K.extremePoints ℝ | P x = p}
    S.Finite ∧ S.ncard ≤ fiberDim (r := 2) P K p + 1 := by
  let S := {x ∈ K.extremePoints ℝ | P x = p}
  let F := fiber (r := 2) P K p
  change S.Finite ∧ S.ncard ≤ fiberDim (r := 2) P K p + 1
  have hSF : S ⊆ F := by
    intro z hz
    exact ⟨hz.1.1, hz.2⟩
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · rw [hS]
    simp
  by_cases hs : S ⊆ {x}
  · refine ⟨(Set.finite_singleton x).subset hs, ?_⟩
    exact (Set.ncard_le_ncard hs (Set.finite_singleton x)).trans (by simp)
  obtain ⟨y, hy, hyx⟩ := Set.not_subset.mp hs
  have hxy : x ≠ y := by
    intro h
    exact hyx (Set.mem_singleton_iff.mpr h.symm)
  obtain ⟨hline, hrank⟩ :=
    span_eq_line_of_finrank_le_one (hSF hx) (hSF hy) hxy hd
  have hdim : fiberDim (r := 2) P K p = 1 := hrank
  have hsub : S ⊆ ({x, y} : Set (Euc (n+2))) := by
    intro z hz
    have hmem : z - x ∈ vectorSpan ℝ F :=
      vsub_mem_vectorSpan ℝ (hSF hz) (hSF hx)
    rw [← hline] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have h := extreme_on_line hx.1 hy.1 hz.1 hxy ht
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  have hfin : ({x, y} : Set (Euc (n+2))).Finite :=
    (Set.finite_singleton y).insert x
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  rw [hdim, Set.ncard_pair hxy]

end ParallelPlanes
