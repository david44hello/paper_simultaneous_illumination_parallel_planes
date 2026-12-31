-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.SectionChart
public import ParallelPlanes.Proofs.Rigidity

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma linear_sub_eq (e : Plane ≃ᵃ[ℝ] Z) (h : Z →ₗ[ℝ] ℝ) (x y : Plane) :
    (h.comp e.linear.toLinearMap) x - (h.comp e.linear.toLinearMap) y = h (e x) - h (e y) := by
  have h1 : e ((x - y) + y) = e.linear (x - y) + e y := e.map_vadd' y (x - y)
  rw [sub_add_cancel] at h1
  have h2 : h (e x) = h (e.linear (x - y)) + h (e y) := by rw [h1, map_add]
  have h3 : (h.comp e.linear.toLinearMap) x - (h.comp e.linear.toLinearMap) y =
      h (e.linear (x - y)) := by
    rw [← map_sub]
    rfl
  linarith

private lemma areAntipodal_of_affine {A : Set Plane} (e : Plane ≃ᵃ[ℝ] Z)
    (h : Z →ₗ[ℝ] ℝ) {x y : Plane} (hx : x ∈ A) (hy : y ∈ A)
    (hlt : h (e x) < h (e y))
    (hb : ∀ z ∈ A, h (e x) ≤ h (e z) ∧ h (e z) ≤ h (e y)) :
    AreAntipodal A x y := by
  refine ⟨hx, hy, h.comp e.linear.toLinearMap, ?_, ?_⟩
  · have hd := linear_sub_eq e h y x
    linarith
  · intro z hz
    have hzx := linear_sub_eq e h z x
    have hyz := linear_sub_eq e h y z
    have ⟨h1, h2⟩ := hb z hz
    constructor <;> linarith

private lemma areAntipodal_of_affine_ends {A : Set Plane} (e : Plane ≃ᵃ[ℝ] Z)
    (h : Z →ₗ[ℝ] ℝ) {lo hi : ℝ} (hlo : lo < hi)
    (hbound : ∀ z ∈ A, lo ≤ h (e z) ∧ h (e z) ≤ hi)
    {x y : Plane} (hx : x ∈ A) (hy : y ∈ A)
    {u v : Bool} (huv : u ≠ v)
    (hfx : h (e x) = if u then hi else lo)
    (hfy : h (e y) = if v then hi else lo) :
    AreAntipodal A x y := by
  cases u <;> cases v
  · exact (huv rfl).elim
  · simp at hfx hfy
    refine areAntipodal_of_affine e h hx hy (by linarith) ?_
    intro z hz
    have ⟨h1, h2⟩ := hbound z hz
    constructor <;> linarith
  · simp at hfx hfy
    refine areAntipodal_of_affine e (-h) hx hy ?_ ?_
    · simp only [LinearMap.neg_apply]
      linarith
    · intro z hz
      have ⟨h1, h2⟩ := hbound z hz
      simp only [LinearMap.neg_apply]
      constructor <;> linarith
  · exact (huv rfl).elim

theorem rectangle_box {A : Set Plane} (hA : IsConvexBody A) (e : Plane ≃ᵃ[ℝ] Z)
    (hr : RectangleContacts (e '' A)) : IsParallelotope A := by
  rcases hr with ⟨f, g, a, b, c, d, hab, hcd, hbound, hatt⟩
  have hex : ∀ s : Bool × Bool, ∃ x ∈ A,
      f (e x) = (if s.1 then b else a) ∧ g (e x) = (if s.2 then d else c) := by
    intro s
    have hx : (if s.1 then b else a) ∈ ({a, b} : Set ℝ) := by cases s.1 <;> simp
    have hy : (if s.2 then d else c) ∈ ({c, d} : Set ℝ) := by cases s.2 <;> simp
    rcases hatt _ hx _ hy with ⟨z, ⟨x, hxA, rfl⟩, hfz, hgz⟩
    exact ⟨x, hxA, hfz, hgz⟩
  choose p hp using hex
  have hp_inj : Function.Injective p := by
    rintro ⟨s1, s2⟩ ⟨t1, t2⟩ hst
    have hf : (if s1 then b else a) = (if t1 then b else a) :=
      (hp (s1, s2)).2.1.symm.trans ((congrArg (fun x => f (e x)) hst).trans (hp (t1, t2)).2.1)
    have hg : (if s2 then d else c) = (if t2 then d else c) :=
      (hp (s1, s2)).2.2.symm.trans ((congrArg (fun x => g (e x)) hst).trans (hp (t1, t2)).2.2)
    have h1 : s1 = t1 := by
      cases s1 <;> cases t1
      · rfl
      · simp at hf; exfalso; linarith
      · simp at hf; exfalso; linarith
      · rfl
    have h2 : s2 = t2 := by
      cases s2 <;> cases t2
      · rfl
      · simp at hg; exfalso; linarith
      · simp at hg; exfalso; linarith
      · rfl
    exact Prod.ext h1 h2
  have hf_bound : ∀ z ∈ A, a ≤ f (e z) ∧ f (e z) ≤ b := by
    intro z hz
    rcases hbound (e z) ⟨z, hz, rfl⟩ with ⟨h1, h2, -, -⟩
    exact ⟨h1, h2⟩
  have hg_bound : ∀ z ∈ A, c ≤ g (e z) ∧ g (e z) ≤ d := by
    intro z hz
    rcases hbound (e z) ⟨z, hz, rfl⟩ with ⟨-, -, h3, h4⟩
    exact ⟨h3, h4⟩
  let X : Finset Plane := Finset.univ.image p
  have hXsub : (X : Set Plane) ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨s, -, rfl⟩
    exact (hp s).1
  have hXcard : X.card = 2 ^ 2 := by
    calc
      X.card = (Finset.univ : Finset (Bool × Bool)).card :=
        Finset.card_image_of_injective _ hp_inj
      _ = Fintype.card (Bool × Bool) := Finset.card_univ
      _ = Fintype.card Bool * Fintype.card Bool := Fintype.card_prod Bool Bool
      _ = 2 * 2 := by rw [Fintype.card_bool]
      _ = 2 ^ 2 := by norm_num
  have hXantip : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ AreCompatible A x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨s, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t, -, rfl⟩
    have hst : s ≠ t := fun h => hxy (congrArg p h)
    apply not_areCompatible_of_areAntipodal
    by_cases h1 : s.1 = t.1
    · have h2 : s.2 ≠ t.2 := fun h2 => hst (Prod.ext h1 h2)
      exact areAntipodal_of_affine_ends e g hcd hg_bound (hp s).1 (hp t).1 h2
        (hp s).2.2 (hp t).2.2
    · exact areAntipodal_of_affine_ends e f hab hf_bound (hp s).1 (hp t).1 h1
        (hp s).2.1 (hp t).2.1
  exact enough_antipodes (d := 2) (by norm_num) hA X ⟨hXsub, hXantip⟩ hXcard

end ParallelPlanes
