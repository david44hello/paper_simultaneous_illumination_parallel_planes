-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.FormZ

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem adjacent_ne {F : Set Z} (h : GridFiber F) (hn : North F) (he : East F)
    {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) : Works F (AdjacentRays e) := by
  have z_add_smul : ∀ (a b r dx dy : ℝ),
      ((a, b) : Z) + r • ((dx, dy) : Z) = (a + r * dx, b + r * dy) := fun a b r dx dy => by
    apply Prod.ext <;> simp [smul_eq_mul]
  have z_comb : ∀ (a b x₁ y₁ x₂ y₂ : ℝ),
      a • ((x₁, y₁) : Z) + b • ((x₂, y₂) : Z) = (a * x₁ + b * x₂, a * y₁ + b * y₂) :=
    fun a b x₁ y₁ x₂ y₂ => by
      apply Prod.ext <;> simp [smul_eq_mul]
  have hne_zero : ∀ f : Z →ₗ[ℝ] ℝ, f ≠ 0 → f (1, 0) = 0 → f (0, 1) = 0 → False := by
    intro f hf h1 h2
    apply hf
    apply LinearMap.ext
    intro w
    rw [form_z f w, h1, h2]
    simp
  intro z hz
  rcases z with ⟨x, y⟩
  have hsq : ((x, y) : Z) ∈ square := h.sub hz
  have hx0 : 0 ≤ x := hsq.1.1
  have hx1 : x ≤ 1 := hsq.1.2
  have hy0 : 0 ≤ y := hsq.2.1
  have hy1 : y ≤ 1 := hsq.2.2
  rcases lt_or_eq_of_le hx1 with hxlt | rfl
  · rcases lt_or_eq_of_le hy1 with hylt | rfl
    · refine ⟨(1, 1), by simp [AdjacentRays], ?_, ?_, ?_⟩
      · intro h0
        have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h0
        norm_num at h1
      · rcases le_total x y with hxy | hyx
        · refine ⟨1 - y, by linarith, ?_⟩
          rw [z_add_smul]
          have h1 : x + (1 - y) * 1 = x + 1 - y := by ring
          have h2 : y + (1 - y) * 1 = 1 := by ring
          rw [h1, h2]
          exact hn (x + 1 - y) ⟨by linarith, by linarith⟩
        · refine ⟨1 - x, by linarith, ?_⟩
          rw [z_add_smul]
          have h1 : x + (1 - x) * 1 = 1 := by ring
          have h2 : y + (1 - x) * 1 = y + 1 - x := by ring
          rw [h1, h2]
          exact he (y + 1 - x) ⟨by linarith, by linarith⟩
      · intro f hf hm hd
        have hform : ∀ a b : ℝ, f (a, b) = a * f (1, 0) + b * f (0, 1) := fun a b => form_z f (a, b)
        have hsum : f (1, 0) + f (0, 1) = 0 := by
          have := hform 1 1
          linarith
        have hright : f (1, y) ≤ f (x, y) := hm (1, y) (he y ⟨hy0, hy1⟩)
        have htop : f (x, 1) ≤ f (x, y) := hm (x, 1) (hn x ⟨hx0, hx1⟩)
        rw [hform 1 y, hform x y] at hright
        rw [hform x 1, hform x y] at htop
        have hu : f (1, 0) ≤ 0 := by nlinarith
        have hv : f (0, 1) ≤ 0 := by nlinarith
        exact False.elim (hne_zero f hf (by linarith) (by linarith))
    · refine ⟨(1, -1), by simp [AdjacentRays], ?_, ?_, ?_⟩
      · intro h0
        have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h0
        norm_num at h1
      · refine ⟨1 - x, by linarith, ?_⟩
        rw [z_add_smul]
        have h1 : x + (1 - x) * 1 = 1 := by ring
        have h2 : 1 + (1 - x) * (-1) = x := by ring
        rw [h1, h2]
        exact he x ⟨hx0, hx1⟩
      · intro f hf hm hd
        have hform : ∀ a b : ℝ, f (a, b) = a * f (1, 0) + b * f (0, 1) := fun a b => form_z f (a, b)
        have heq_uv : f (1, 0) = f (0, 1) := by
          have := hform 1 (-1)
          linarith
        rcases lt_or_eq_of_le hx0 with hxpos | hxzero
        · have h11 : f (1, 1) ≤ f (x, 1) := hm (1, 1) (he 1 ⟨by norm_num, le_rfl⟩)
          have h10 : f (1, 0) ≤ f (x, 1) := hm (1, 0) (he 0 ⟨le_rfl, by norm_num⟩)
          rw [hform 1 1, hform x 1] at h11
          rw [hform x 1] at h10
          have hu_le : f (1, 0) ≤ 0 := by nlinarith
          have hu_ge : 0 ≤ f (1, 0) := by nlinarith
          exact False.elim (hne_zero f hf (by linarith) (by linarith))
        · subst hxzero
          exact cut_height (a := 1) (b := 0) hf ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
            one_ne_zero heq_uv rfl
  · rcases lt_or_eq_of_le hy1 with hylt | rfl
    · refine ⟨(-1, 1), by simp [AdjacentRays], ?_, ?_, ?_⟩
      · intro h0
        have h1 : (1 : ℝ) = 0 := congrArg Prod.snd h0
        norm_num at h1
      · refine ⟨1 - y, by linarith, ?_⟩
        rw [z_add_smul]
        have h1 : 1 + (1 - y) * (-1) = y := by ring
        have h2 : y + (1 - y) * 1 = 1 := by ring
        rw [h1, h2]
        exact hn y ⟨hy0, hy1⟩
      · intro f hf hm hd
        have hform : ∀ a b : ℝ, f (a, b) = a * f (1, 0) + b * f (0, 1) := fun a b => form_z f (a, b)
        have heq_uv : f (0, 1) = f (1, 0) := by
          have := hform (-1) 1
          linarith
        rcases lt_or_eq_of_le hy0 with hypos | hyzero
        · have h11 : f (1, 1) ≤ f (1, y) := hm (1, 1) (hn 1 ⟨by norm_num, le_rfl⟩)
          have h01 : f (0, 1) ≤ f (1, y) := hm (0, 1) (hn 0 ⟨le_rfl, by norm_num⟩)
          rw [hform 1 1, hform 1 y] at h11
          rw [hform 1 y] at h01
          have hv_le : f (0, 1) ≤ 0 := by nlinarith
          have hv_ge : 0 ≤ f (0, 1) := by nlinarith
          exact False.elim (hne_zero f hf (by linarith) (by linarith))
        · subst hyzero
          exact cut_height (a := 1) (b := 0) hf ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
            one_ne_zero rfl heq_uv
    · refine ⟨(-e, -1), by simp [AdjacentRays], ?_, ?_, ?_⟩
      · intro h0
        have h1 : (-1 : ℝ) = 0 := congrArg Prod.snd h0
        norm_num at h1
      · refine ⟨1 / 2, by norm_num, ?_⟩
        have hA : ((1 - e, 1) : Z) ∈ F := hn (1 - e) ⟨by linarith, by linarith⟩
        have hB : ((1, 0) : Z) ∈ F := he 0 ⟨le_rfl, by norm_num⟩
        have hmid : (1 / 2 : ℝ) • ((1 - e, 1) : Z) + (1 / 2 : ℝ) • ((1, 0) : Z) ∈ F :=
          h.convex hA hB (by norm_num) (by norm_num) (by norm_num)
        rw [z_add_smul]
        rw [z_comb] at hmid
        have h1 : (1 : ℝ) + (1 / 2 : ℝ) * (-e) = (1 / 2 : ℝ) * (1 - e) + (1 / 2 : ℝ) * 1 := by ring
        have h2 : (1 : ℝ) + (1 / 2 : ℝ) * (-1) = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 0 := by ring
        rw [h1, h2]
        exact hmid
      · intro f hf hm hd
        have hform : ∀ a b : ℝ, f (a, b) = a * f (1, 0) + b * f (0, 1) := fun a b => form_z f (a, b)
        have hrel : -e * f (1, 0) + (-1) * f (0, 1) = 0 := by
          have := hform (-e) (-1)
          linarith
        have h01 : f (0, 1) ≤ f (1, 1) := hm (0, 1) (hn 0 ⟨le_rfl, by norm_num⟩)
        have h10 : f (1, 0) ≤ f (1, 1) := hm (1, 0) (he 0 ⟨le_rfl, by norm_num⟩)
        rw [hform 1 1] at h01 h10
        have hu_ge : 0 ≤ f (1, 0) := by linarith
        have hv_ge : 0 ≤ f (0, 1) := by linarith
        have hu_le : f (1, 0) ≤ 0 := by nlinarith
        have hu0 : f (1, 0) = 0 := by linarith
        have hv0 : f (0, 1) = 0 := by
          rw [hu0] at hrel
          linarith
        exact False.elim (hne_zero f hf hu0 hv0)

end ParallelPlanes
