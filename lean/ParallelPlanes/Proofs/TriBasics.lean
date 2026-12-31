-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Triangles

@[expose] public section
noncomputable section

open Set HadwigerChromatic Filter
open scoped Classical Topology

namespace ParallelPlanes

variable {f g : Plane →ₗ[ℝ] ℝ}

private lemma tri_convex (f g : Plane →ₗ[ℝ] ℝ) :
    Convex ℝ (TriBody f g) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hfx, hgx, hsx⟩
  rcases hy with ⟨hfy, hgy, hsy⟩
  simp only [TriBody, mem_setOf_eq, map_add, map_smul, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hfy),
    add_nonneg (mul_nonneg ha hgx) (mul_nonneg hb hgy), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hsx ha,
    mul_le_mul_of_nonneg_left hsy hb, hab]

private lemma tri_closed (f g : Plane →ₗ[ℝ] ℝ) :
    IsClosed (TriBody f g) := by
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have hg : Continuous g := g.continuous_of_finiteDimensional
  change IsClosed ({x : Plane | 0 ≤ f x} ∩
    ({x : Plane | 0 ≤ g x} ∩ {x : Plane | f x + g x ≤ 1}))
  exact (isClosed_le continuous_const hf).inter
    ((isClosed_le continuous_const hg).inter
      (isClosed_le (hf.add hg) continuous_const))

private lemma tri_compact (h : ∀ s r : ℝ, ∃ x, f x = s ∧ g x = r) :
    IsCompact (TriBody f g) := by
  let L : Plane →ₗ[ℝ] (ℝ × ℝ) := f.prod g
  have hsurj : Function.Surjective L := by
    rintro ⟨s, r⟩
    obtain ⟨x, hfx, hgx⟩ := h s r
    refine ⟨x, ?_⟩
    change (f x, g x) = (s, r)
    rw [hfx, hgx]
  have hdim : Module.finrank ℝ Plane = Module.finrank ℝ (ℝ × ℝ) := by
    simp [Plane, Euc, Module.finrank_prod]
  have hinj : Function.Injective L := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hsurj
    · exact hdim
  let e : Plane ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have he : Continuous (fun y : ℝ × ℝ => e.symm y) :=
    e.symm.toLinearMap.continuous_of_finiteDimensional
  have hsq : IsCompact square := isCompact_Icc.prod isCompact_Icc
  refine (hsq.image he).of_isClosed_subset (tri_closed f g) ?_
  rintro x ⟨hfx, hgx, hsx⟩
  refine ⟨(f x, g x), ?_, ?_⟩
  · change (0 ≤ f x ∧ f x ≤ 1) ∧ (0 ≤ g x ∧ g x ≤ 1)
    exact ⟨⟨hfx, by linarith⟩, ⟨hgx, by linarith⟩⟩
  · change e.symm (e x) = x
    exact e.symm_apply_apply x

private lemma tri_interior (h : ∀ s r : ℝ, ∃ x, f x = s ∧ g x = r) :
    interior (TriBody f g) = {x | 0 < f x ∧ 0 < g x ∧ f x + g x < 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w, hfw, hgw⟩ := h 1 1
    have hw : w ≠ 0 := by
      intro hw
      rw [hw, map_zero] at hfw
      norm_num at hfw
    obtain ⟨_, t, ht, hxt⟩ := illuminates_of_mem_interior hw hx
    obtain ⟨_, s, hs, hxs⟩ :=
      illuminates_of_mem_interior (neg_ne_zero.mpr hw) hx
    have hp : x + t • w ∈ TriBody f g := interior_subset hxt
    have hm : x + s • (-w) ∈ TriBody f g := interior_subset hxs
    simp only [TriBody, mem_setOf_eq, map_add, map_smul, map_neg,
      smul_eq_mul, hfw, hgw] at hp hm
    change 0 < f x ∧ 0 < g x ∧ f x + g x < 1
    exact ⟨by linarith only [hm.1, hs],
      by linarith only [hm.2.1, hs],
      by linarith only [hp.2.2, ht]⟩
  · apply interior_maximal
    · rintro x ⟨hfx, hgx, hsx⟩
      exact ⟨hfx.le, hgx.le, hsx.le⟩
    · have hf : Continuous f := f.continuous_of_finiteDimensional
      have hg : Continuous g := g.continuous_of_finiteDimensional
      change IsOpen ({x : Plane | 0 < f x} ∩
        ({x : Plane | 0 < g x} ∩ {x : Plane | f x + g x < 1}))
      exact (isOpen_lt continuous_const hf).inter
        ((isOpen_lt continuous_const hg).inter
          (isOpen_lt (hf.add hg) continuous_const))

theorem tri_body (h : ∀ s r : ℝ, ∃ x, f x = s ∧ g x = r) :
    IsConvexBody (TriBody f g) ∧
    interior (TriBody f g) = {x | 0 < f x ∧ 0 < g x ∧ f x + g x < 1} := by
  refine ⟨⟨tri_convex f g, tri_compact h, ?_⟩, tri_interior h⟩
  rw [tri_interior h]
  obtain ⟨x, hfx, hgx⟩ := h (1 / 4) (1 / 4)
  refine ⟨x, ?_⟩
  norm_num [hfx, hgx]

private lemma eventually_pos_affine {a b : ℝ} (ha : 0 ≤ a)
    (hb : a = 0 → 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a + t * b := by
  rcases ha.eq_or_lt with he | he
  · have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [hp] with t ht
    rw [← he, zero_add]
    exact mul_pos ht (hb he.symm)
  · have hc : Continuous (fun t : ℝ => a + t * b) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have ho : IsOpen {t : ℝ | 0 < a + t * b} :=
      isOpen_lt continuous_const hc
    have hz : (0 : ℝ) ∈ {t : ℝ | 0 < a + t * b} := by
      simpa using he
    exact mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)

theorem tri_illuminates (h : ∀ s r : ℝ, ∃ x, f x = s ∧ g x = r)
    {x v : Plane} (hx : x ∈ TriBody f g) (hv : v ≠ 0) :
    Illuminates (TriBody f g) v x ↔
      (f x = 0 → 0 < f v) ∧ (g x = 0 → 0 < g v) ∧
        (f x + g x = 1 → f v + g v < 0) := by
  constructor
  · rintro ⟨_, t, ht, hmem⟩
    rw [tri_interior h] at hmem
    simp only [mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hmem
    rcases hmem with ⟨hf, hg, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro he
      by_contra! hfv
      linarith only [hf, he, mul_nonpos_of_nonneg_of_nonpos ht.le hfv]
    · intro he
      by_contra! hgv
      linarith only [hg, he, mul_nonpos_of_nonneg_of_nonpos ht.le hgv]
    · intro he
      by_contra! hsv
      linarith only [hsum, he, mul_nonneg ht.le hsv]
  · rintro ⟨hf, hg, hsum⟩
    rcases hx with ⟨hfx, hgx, hsx⟩
    have h₁ := eventually_pos_affine hfx hf
    have h₂ := eventually_pos_affine hgx hg
    have h₃ := eventually_pos_affine
      (a := 1 - (f x + g x)) (b := -(f v + g v))
      (by linarith only [hsx])
      (by
        intro he
        exact neg_pos.mpr (hsum (by linarith only [he])))
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hft, hgt, hst⟩ :=
      (hp.and (h₁.and (h₂.and h₃))).exists
    refine ⟨hv, t, ht, ?_⟩
    rw [tri_interior h]
    simp only [mem_setOf_eq, map_add, map_smul, smul_eq_mul]
    exact ⟨hft, hgt, by linarith only [hst]⟩

end ParallelPlanes
