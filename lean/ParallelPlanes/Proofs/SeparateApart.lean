-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Facing

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M : Set Plane} {a b c d e : Plane} {g : Plane →ₗ[ℝ] ℝ}

theorem separate_apart (hA : IsConvexBody A) (hM : IsConvexBody M)
    (ha : a ∈ frontier A) (hc : c ∈ frontier M) (hap : Apart A a M c) :
    ∃ g : Plane →ₗ[ℝ] ℝ, g ≠ 0 ∧ (∀ z ∈ A, g z ≤ g a) ∧ ∀ z ∈ M, g c ≤ g z := by
  let S : Set Plane := {w | ∃ x ∈ interior A, ∃ y ∈ interior M, x - y = w}
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨x₂, hx₂, y₂, hy₂, rfl⟩ r s hr hs hrs
    refine ⟨r • x₁ + s • x₂, hA.convex.interior hx₁ hx₂ hr hs hrs,
      r • y₁ + s • y₂, hM.convex.interior hy₁ hy₂ hr hs hrs, ?_⟩
    simp only [smul_sub]
    abel
  have hS_open : IsOpen S := by
    have hEq : S = ⋃ y ∈ interior M, (fun w : Plane => w + y) ⁻¹' interior A := by
      ext w
      simp only [S, mem_setOf_eq, mem_iUnion, mem_preimage, exists_prop]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        have hxy : x - y + y = x := by abel
        rwa [hxy]
      · rintro ⟨y, hy, hwy⟩
        exact ⟨w + y, hwy, y, hy, by abel⟩
    rw [hEq]
    exact isOpen_biUnion fun y _ => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hnotmem : a - c ∉ S := by
    rintro ⟨x, hx, y, hy, hxy⟩
    have hu : x - a ≠ 0 := by
      intro h0
      have hxa : x = a := sub_eq_zero.mp h0
      rw [hxa] at hx
      rw [hA.frontier_eq_sdiff] at ha
      exact ha.2 hx
    refine hap ⟨x - a, ⟨hu, 1, zero_lt_one, ?_⟩, ⟨hu, 1, zero_lt_one, ?_⟩⟩
    · have hax : a + (1 : ℝ) • (x - a) = x := by rw [one_smul]; abel
      rwa [hax]
    · have hcy : c + (1 : ℝ) • (x - a) = y := by
        rw [one_smul]
        apply sub_eq_zero.mp
        calc c + (x - a) - y = (x - y) - (a - c) := by abel
        _ = 0 := sub_eq_zero.mpr hxy
      rwa [hcy]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS_conv hS_open hnotmem
  have hsep : ∀ x ∈ interior A, ∀ y ∈ interior M, f x - f y < f a - f c := by
    intro x hx y hy
    have hlt : f (x - y) < f (a - c) := hf (x - y) ⟨x, hx, y, hy, rfl⟩
    rw [map_sub, map_sub] at hlt
    exact hlt
  have ha_cl : a ∈ closure (interior A) := by
    rw [hA.closure_interior_eq]
    exact hA.frontier_subset ha
  have hc_cl : c ∈ closure (interior M) := by
    rw [hM.closure_interior_eq]
    exact hM.frontier_subset hc
  have hA_int : ∀ x ∈ interior A, f x ≤ f a := by
    intro x hx
    have hsub : interior M ⊆ {y : Plane | f x - f a + f c ≤ f y} := by
      intro y hy
      show f x - f a + f c ≤ f y
      have := hsep x hx y hy
      linarith
    have hcl : IsClosed {y : Plane | f x - f a + f c ≤ f y} :=
      isClosed_le continuous_const f.continuous
    have hc_mem : f x - f a + f c ≤ f c := closure_minimal hsub hcl hc_cl
    linarith
  have hA_le : ∀ z ∈ A, f z ≤ f a := by
    have hcl : IsClosed {z : Plane | f z ≤ f a} :=
      isClosed_le f.continuous continuous_const
    intro z hz
    rw [← hA.closure_interior_eq] at hz
    exact closure_minimal (fun x hx => hA_int x hx) hcl hz
  have hM_int : ∀ y ∈ interior M, f c ≤ f y := by
    intro y hy
    have hsub : interior A ⊆ {x : Plane | f x ≤ f y + f a - f c} := by
      intro x hx
      show f x ≤ f y + f a - f c
      have := hsep x hx y hy
      linarith
    have hcl : IsClosed {x : Plane | f x ≤ f y + f a - f c} :=
      isClosed_le f.continuous continuous_const
    have ha_mem : f a ≤ f y + f a - f c := closure_minimal hsub hcl ha_cl
    linarith
  have hM_ge : ∀ z ∈ M, f c ≤ f z := by
    have hcl : IsClosed {z : Plane | f c ≤ f z} :=
      isClosed_le continuous_const f.continuous
    intro z hz
    rw [← hM.closure_interior_eq] at hz
    exact closure_minimal (fun y hy => hM_int y hy) hcl hz
  refine ⟨f.toLinearMap, ?_, hA_le, hM_ge⟩
  intro h0
  obtain ⟨x₀, hx₀⟩ := hA.interior_nonempty
  obtain ⟨y₀, hy₀⟩ := hM.interior_nonempty
  have hlt : f (x₀ - y₀) < f (a - c) := hf (x₀ - y₀) ⟨x₀, hx₀, y₀, hy₀, rfl⟩
  have h1 : f (x₀ - y₀) = 0 := by
    change f.toLinearMap (x₀ - y₀) = 0
    rw [h0, LinearMap.zero_apply]
  have h2 : f (a - c) = 0 := by
    change f.toLinearMap (a - c) = 0
    rw [h0, LinearMap.zero_apply]
  linarith

end ParallelPlanes
