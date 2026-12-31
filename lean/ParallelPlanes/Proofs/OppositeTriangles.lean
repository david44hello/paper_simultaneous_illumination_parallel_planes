-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.Proofs.PackTuple

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private def triPoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

private def triCoord (i : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma triCoord_continuous (i : Fin 2) :
    Continuous (fun z : Plane => z i) :=
  (triCoord i).continuous_of_finiteDimensional

private def signedTriangle (s : ℝ) : Set Plane :=
  {z | 0 ≤ s * z 0 ∧ 0 ≤ s * z 1 ∧ s * z 0 + s * z 1 ≤ 1}

private lemma signedTriangle_convex (s : ℝ) :
    Convex ℝ (signedTriangle s) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₀, hx₁, hx₂⟩
  rcases hy with ⟨hy₀, hy₁, hy₂⟩
  change 0 ≤ s * (a * x 0 + b * y 0) ∧
    0 ≤ s * (a * x 1 + b * y 1) ∧
    s * (a * x 0 + b * y 0) + s * (a * x 1 + b * y 1) ≤ 1
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_nonneg ha hx₀, mul_nonneg hb hy₀]
  · linarith only [mul_nonneg ha hx₁, mul_nonneg hb hy₁]
  · linarith only [mul_le_mul_of_nonneg_left hx₂ ha,
      mul_le_mul_of_nonneg_left hy₂ hb, hab]

private lemma signedTriangle_closed (s : ℝ) :
    IsClosed (signedTriangle s) := by
  have h₀ : Continuous (fun _ : Plane => (0 : ℝ)) := continuous_const
  have h₁ : Continuous (fun _ : Plane => (1 : ℝ)) := continuous_const
  have hx : Continuous (fun z : Plane => s * z 0) :=
    continuous_const.mul (triCoord_continuous 0)
  have hy : Continuous (fun z : Plane => s * z 1) :=
    continuous_const.mul (triCoord_continuous 1)
  exact (isClosed_le h₀ hx).inter
    ((isClosed_le h₀ hy).inter (isClosed_le (hx.add hy) h₁))

private lemma signedTriangle_compact {s : ℝ} (hs : s * s = 1) :
    IsCompact (signedTriangle s) := by
  have hc : Continuous (fun z : Plane => s • z) :=
    (continuous_const : Continuous (fun _ : Plane => s)).smul continuous_id
  have hb : IsCompact ((fun z : Plane => s • z) '' unitCube 2) :=
    (witness_unitCube_isConvexBody 2).1.isCompact.image hc
  refine hb.of_isClosed_subset (signedTriangle_closed s) ?_
  intro z hz
  rcases hz with ⟨hx, hy, hsum⟩
  refine ⟨s • z, ?_, ?_⟩
  · intro i
    change 0 ≤ s * z i ∧ s * z i ≤ 1
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact ⟨hx, by linarith⟩
    · exact ⟨hy, by linarith⟩
  · change s • s • z = z
    rw [smul_smul, hs, one_smul]

private lemma signedTriangle_interior {s : ℝ} (hs : s * s = 1) :
    (interior (signedTriangle s)).Nonempty := by
  let S : Set Plane :=
    {z | 0 < s * z 0 ∧ 0 < s * z 1 ∧ s * z 0 + s * z 1 < 1}
  have h₀ : Continuous (fun _ : Plane => (0 : ℝ)) := continuous_const
  have h₁ : Continuous (fun _ : Plane => (1 : ℝ)) := continuous_const
  have hx : Continuous (fun z : Plane => s * z 0) :=
    continuous_const.mul (triCoord_continuous 0)
  have hy : Continuous (fun z : Plane => s * z 1) :=
    continuous_const.mul (triCoord_continuous 1)
  have ho : IsOpen S :=
    (isOpen_lt h₀ hx).inter
      ((isOpen_lt h₀ hy).inter (isOpen_lt (hx.add hy) h₁))
  have hsub : S ⊆ signedTriangle s := by
    rintro z ⟨h, k, l⟩
    exact ⟨h.le, k.le, l.le⟩
  have hi : S ⊆ interior (signedTriangle s) := interior_maximal hsub ho
  refine ⟨triPoint (s / 3) (s / 3), hi ?_⟩
  change 0 < s * (s / 3) ∧ 0 < s * (s / 3) ∧
    s * (s / 3) + s * (s / 3) < 1
  have he : s * (s / 3) = 1 / 3 := by
    rw [← mul_div_assoc, hs]
  rw [he]
  norm_num

private lemma signedTriangle_body {s : ℝ} (hs : s * s = 1) :
    IsConvexBody (signedTriangle s) :=
  ⟨signedTriangle_convex s, signedTriangle_compact hs, signedTriangle_interior hs⟩

private lemma signedTriangle_strict {s : ℝ} (hs : s * s = 1)
    {z : Plane} (hz : z ∈ interior (signedTriangle s)) :
    0 < s * z 0 ∧ 0 < s * z 1 ∧ s * z 0 + s * z 1 < 1 := by
  have hn : triPoint s s ≠ 0 := by
    intro h
    have he : s = 0 := congrArg (fun v : Plane => v 0) h
    rw [he] at hs
    norm_num at hs
  obtain ⟨r, hr, hp⟩ :=
    (illuminates_of_mem_interior hn hz).2
  obtain ⟨t, ht, hm⟩ :=
    (illuminates_of_mem_interior (neg_ne_zero.mpr hn) hz).2
  obtain ⟨_, _, hp₂⟩ := interior_subset hp
  obtain ⟨hm₀, hm₁, _⟩ := interior_subset hm
  change s * (z 0 + r * s) + s * (z 1 + r * s) ≤ 1 at hp₂
  change 0 ≤ s * (z 0 + t * (-s)) at hm₀
  change 0 ≤ s * (z 1 + t * (-s)) at hm₁
  have hsr : s * s * r = r := by rw [hs, one_mul]
  have hst : s * s * t = t := by rw [hs, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hm₀, ht, hst]
  · linarith only [hm₁, ht, hst]
  · linarith only [hp₂, hr, hsr]

private lemma signedTriangle_frontier (s x y : ℝ) (hs : s * s = 1)
    (hx : 0 ≤ s * x) (hy : 0 ≤ s * y) (ht : s * x + s * y ≤ 1)
    (he : x = 0 ∨ y = 0) :
    triPoint x y ∈ frontier (signedTriangle s) := by
  rw [(signedTriangle_body hs).frontier_eq_sdiff]
  refine ⟨⟨hx, hy, ht⟩, ?_⟩
  intro hi
  obtain ⟨h₀, h₁, _⟩ := signedTriangle_strict hs hi
  change 0 < s * x at h₀
  change 0 < s * y at h₁
  rcases he with he | he
  · simpa [he] using h₀
  · simpa [he] using h₁

private lemma signedTriangle_ray (s x y : ℝ) (hs : s * s = 1)
    {u : Plane} (h : Illuminates (signedTriangle s) u (triPoint x y)) :
    (x = 0 → 0 < s * u 0) ∧
    (y = 0 → 0 < s * u 1) ∧
    (s * x + s * y = 1 → s * (u 0 + u 1) < 0) := by
  obtain ⟨_, r, hr, hz⟩ := h
  obtain ⟨hx, hy, ht⟩ := signedTriangle_strict hs hz
  change 0 < s * (x + r * u 0) at hx
  change 0 < s * (y + r * u 1) at hy
  change s * (x + r * u 0) + s * (y + r * u 1) < 1 at ht
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [he] at hx
    by_contra! hu
    linarith only [hx, mul_nonpos_of_nonneg_of_nonpos hr.le hu]
  · intro he
    rw [he] at hy
    by_contra! hu
    linarith only [hy, mul_nonpos_of_nonneg_of_nonpos hr.le hu]
  · intro he
    by_contra! hu
    linarith only [ht, he, mul_nonneg hr.le hu]

private def trianglePair : Family 2 :=
  ![signedTriangle 1, signedTriangle (-1)]

private lemma trianglePair_bodies : Bodies trianglePair := by
  intro i
  fin_cases i
  · exact signedTriangle_body (s := 1) (by norm_num)
  · exact signedTriangle_body (s := -1) (by norm_num)

private def triangleSector (u : Plane) : Fin 6 :=
  if 0 < u 0 then
    if 0 < u 1 then 0
    else if u 0 + u 1 < 0 then 2 else 4
  else
    if 0 < u 1 then
      if u 0 + u 1 < 0 then 1 else 5
    else 3

private lemma triangleWitness (i : Fin 6) (j : Fin 2) (s x y : ℝ)
    (hj : trianglePair j = signedTriangle s)
    (hm : s * s = 1 ∧ 0 ≤ s * x ∧ 0 ≤ s * y ∧
      s * x + s * y ≤ 1 ∧ (x = 0 ∨ y = 0))
    (hc : ∀ u : Plane,
      (x = 0 → 0 < s * u 0) →
      (y = 0 → 0 < s * u 1) →
      (s * x + s * y = 1 → s * (u 0 + u 1) < 0) →
      triangleSector u = i) :
    ∃ p : Boundary trianglePair, ∀ q, Lit p q → triangleSector (unitVecDeg q) = i := by
  rcases hm with ⟨hs, hx, hy, ht, he⟩
  have hf : triPoint x y ∈ frontier (trianglePair j) := by
    rw [hj]
    exact signedTriangle_frontier s x y hs hx hy ht he
  refine ⟨⟨(j, triPoint x y), hf⟩, ?_⟩
  intro q hq
  change Illuminates (trianglePair j) (unitVecDeg q) (triPoint x y) at hq
  rw [hj] at hq
  obtain ⟨h₀, h₁, h₂⟩ := signedTriangle_ray s x y hs hq
  exact hc (unitVecDeg q) h₀ h₁ h₂

set_option maxHeartbeats 800000 in
private lemma six_triangle_vertices (i : Fin 6) :
    ∃ p : Boundary trianglePair, ∀ q, Lit p q → triangleSector (unitVecDeg q) = i := by
  fin_cases i <;> first
    | refine triangleWitness 0 0 1 0 0 rfl (by norm_num) ?_
    | refine triangleWitness 1 0 1 1 0 rfl (by norm_num) ?_
    | refine triangleWitness 2 0 1 0 1 rfl (by norm_num) ?_
    | refine triangleWitness 3 1 (-1) 0 0 rfl (by norm_num) ?_
    | refine triangleWitness 4 1 (-1) (-1) 0 rfl (by norm_num) ?_
    | refine triangleWitness 5 1 (-1) 0 (-1) rfl (by norm_num) ?_
  all_goals
    intro u hx hy ht
    norm_num at hx hy ht
    unfold triangleSector
    split_ifs <;> first | rfl | (exfalso; linarith)

theorem opposite_triangles :
    ∃ C : Family 2, Bodies C ∧ 6 ≤ packing C := by
  have hv := six_triangle_vertices
  choose f hf using hv
  refine ⟨trianglePair, trianglePair_bodies,
    packing_tuple trianglePair_bodies 6 f ?_⟩
  intro i j hij
  rintro ⟨q, hi, hj⟩
  exact hij ((hf i q hi).symm.trans (hf j q hj))

end ParallelPlanes
