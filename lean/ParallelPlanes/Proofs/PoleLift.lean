-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Pole
public import ParallelPlanes.Proofs.ExtremeProduct

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private theorem strict_max {a b s r : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
    (hs : s ≤ a*s + b*r) (hr : r ≤ a*s + b*r) : s = r := by
  rcases lt_trichotomy s r with h|h|h
  · nlinarith [mul_pos ha (sub_pos.mpr h),congrArg (· * r) he]
  · exact h
  · nlinarith [mul_pos hb (sub_pos.mpr h),congrArg (· * s) he]

private theorem pole_both {B : Set Plane} {x y : Plane} (hx : x ∈ B) (hy : y ∈ B)
    {f : Plane →ₗ[ℝ] ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a+b = 1)
    (h : Pole B f (a • x + b • y)) : Pole B f x ∧ Pole B f y := by
  have eq : f (a • x + b • y) = a*f x+b*f y := by simp
  rcases h with h|h
  · have hxy := strict_max ha hb he ((h x hx).trans_eq eq) ((h y hy).trans_eq eq)
    rw [hxy,← add_mul,he,one_mul] at eq
    exact ⟨.inl (fun q hq => (h q hq).trans_eq (eq.trans hxy.symm)),
      .inl (fun q hq => (h q hq).trans_eq eq)⟩
  · have hxy : f x = f y := neg_injective (strict_max ha hb he
      (by linarith [h x hx]) (by linarith [h y hy]) (s := -f x) (r := -f y))
    rw [hxy,← add_mul,he,one_mul] at eq
    exact ⟨.inr (fun q hq => (hxy.trans eq.symm).trans_le (h q hq)),
      .inr (fun q hq => eq.symm.trans_le (h q hq))⟩

private theorem corner_coord {a b x y c : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hc : c ∈ ({0,1} : Set ℝ))
    (h : a*x+b*y = c) : x = c := by
  rcases hx with ⟨hx,hx'⟩
  rcases hy with ⟨hy,hy'⟩
  rcases hc with rfl|hc
  · nlinarith [mul_nonneg hb.le hy]
  · have h1 : c = 1 := hc
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hy'),mul_nonneg ha.le (sub_nonneg.mpr hx')]

theorem pole_lift {B H : Set Plane} {K : Set (Space 2)}
    (h : Over B K) (hc : Crossed H K)
    (he : Prod.fst '' K.extremePoints ℝ ⊆ H)
    {c d : Z} (hcorner : c ∈ corners) {f : Plane →ₗ[ℝ] ℝ}
    (hp : ∀ p ∈ H, Pole B f p → c ∉ slice K p ∧ d ∈ slice K p) :
    InSquare B K ∧ ∀ p ∈ B, Pole B f p → c ∉ slice K p ∧ d ∈ slice K p := by
  have hb (x : Space 2) (hx : x ∈ K) : x.1 ∈ B := by
    rw [← h.2.2]
    exact ⟨x,hx,rfl⟩
  have hs : InSquare B K := by
    refine ⟨h,subset_of_extremePoints_subset h.2.1.isCompact h.2.1.convex
      (h.1.convex.prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1))) ?_⟩
    intro x hx
    exact ⟨hb x hx.1,(hc x.1 (he ⟨x,hx,rfl⟩)).1 hx.1⟩
  let D := {x : Space 2 | x ∈ K ∧ (Pole B f x.1 → x.2 ≠ c ∧ (x.1,d) ∈ K)}
  have hv : Convex ℝ D := by
    intro x hx y hy a b ha hb' he
    rcases ha.eq_or_lt with ha|ha
    · have hb1 : b = 1 := by linarith
      simpa [← ha,hb1] using hy
    rcases hb'.eq_or_lt with hb'|hb'
    · have ha1 : a = 1 := by linarith
      simpa [← hb',ha1] using hx
    refine ⟨h.2.1.convex hx.1 hy.1 ha.le hb'.le he,?_⟩
    intro pol
    obtain ⟨px,py⟩ := pole_both (hb x hx.1) (hb y hy.1) ha hb' he pol
    constructor
    · intro heq
      apply (hx.2 px).1
      exact Prod.ext
        (corner_coord ha hb' he (hs.2 hx.1).2.1 (hs.2 hy.1).2.1 hcorner.1
          (congrArg Prod.fst heq))
        (corner_coord ha hb' he (hs.2 hx.1).2.2 (hs.2 hy.1).2.2 hcorner.2
          (congrArg Prod.snd heq))
    · have hk := h.2.1.convex (hx.2 px).2 (hy.2 py).2 ha.le hb'.le he
      change (a • x.1 + b • y.1,a • d + b • d) ∈ K at hk
      rw [← add_smul,he,one_smul] at hk
      exact hk
  have hsub : K ⊆ D := by
    apply subset_of_extremePoints_subset h.2.1.isCompact h.2.1.convex hv
    intro x hx
    refine ⟨hx.1,fun pol => ?_⟩
    obtain ⟨hn,hd⟩ := hp x.1 (he ⟨x,hx,rfl⟩) pol
    exact ⟨fun heq => hn (heq ▸ (show x.2 ∈ slice K x.1 from hx.1)),hd⟩
  refine ⟨hs,?_⟩
  intro p hp' pol
  rw [← h.2.2] at hp'
  obtain ⟨x,hx,rfl⟩ := hp'
  exact ⟨fun hc' => ((hsub (show (x.1,c) ∈ K from hc')).2 pol).1 rfl,
    ((hsub hx).2 pol).2⟩

end ParallelPlanes
