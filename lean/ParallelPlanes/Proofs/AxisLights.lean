-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

lemma axis_kernel_generator (g : Plane →ₗ[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : Plane, v ≠ 0 ∧ g v = 0 ∧ ∀ x : Plane, g x = 0 → ∃ t : ℝ, t • v = x := by
  have hsurj : Function.Surjective g := by
    have hex : ∃ x : Plane, g x ≠ 0 := by
      by_contra! h
      apply hg
      apply LinearMap.ext
      intro x
      exact h x
    obtain ⟨x, hx⟩ := hex
    intro t
    refine ⟨(t / g x) • x, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  have hdim : Module.finrank ℝ (LinearMap.ker g) = 1 := by
    have hplane : Module.finrank ℝ Plane = 2 := by
      simp [Plane, Euc]
    have hrange : Module.finrank ℝ (LinearMap.range g) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj]
      simp
    have h := g.finrank_range_add_finrank_ker
    rw [hrange, hplane] at h
    exact Nat.add_left_cancel
      (show 1 + Module.finrank ℝ (LinearMap.ker g) = 1 + 1 from h)
  let e : ℝ ≃ₗ[ℝ] LinearMap.ker g :=
    LinearEquiv.ofFinrankEq ℝ (LinearMap.ker g)
      (show Module.finrank ℝ ℝ = Module.finrank ℝ (LinearMap.ker g) by
        rw [Module.finrank_self, hdim])
  have hv : (e 1 : Plane) ≠ 0 := by
    intro h
    have he : e 1 = e 0 := by
      rw [map_zero]
      exact Subtype.ext h
    exact one_ne_zero (e.injective he)
  refine ⟨(e 1 : Plane), hv, (e 1).property, ?_⟩
  intro x hx
  let w : LinearMap.ker g := ⟨x, hx⟩
  obtain ⟨t, ht⟩ := e.surjective w
  refine ⟨t, ?_⟩
  have he : t • e 1 = w := by
    rw [← map_smul, smul_eq_mul, mul_one, ht]
  exact congrArg (fun k : LinearMap.ker g => (k : Plane)) he

private lemma axis_interior_level (g : Plane →ₗ[ℝ] ℝ)
    {C : Set Plane} (hC : IsConvexBody C)
    {a b z : Plane} (ha : a ∈ C) (hb : b ∈ C)
    (hbz : g b < g z) (hza : g z < g a) :
    ∃ y ∈ interior C, g y = g z := by
  have hc : Continuous g := g.continuous_of_finiteDimensional
  have ha' : a ∈ closure (interior C) := by
    rw [hC.closure_interior_eq]
    exact ha
  have hb' : b ∈ closure (interior C) := by
    rw [hC.closure_interior_eq]
    exact hb
  obtain ⟨p, hp, hpC⟩ :=
    (mem_closure_iff.mp ha') {x | g z < g x}
      (isOpen_lt continuous_const hc) hza
  obtain ⟨q, hq, hqC⟩ :=
    (mem_closure_iff.mp hb') {x | g x < g z}
      (isOpen_lt hc continuous_const) hbz
  change g z < g p at hp
  change g q < g z at hq
  have hmem : g z ∈ g '' interior C :=
    hC.convex.interior.isPreconnected.intermediate_value
      hqC hpC hc.continuousOn ⟨hq.le, hp.le⟩
  exact hmem

theorem axis_lights (g : Plane →ₗ[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : Plane, v ≠ 0 ∧ g v = 0 ∧ ∀ C : Set Plane, IsConvexBody C →
      ∀ a ∈ C, ∀ b ∈ C, ∀ z ∈ frontier C, g b < g z → g z < g a →
      Illuminates C v z ∨ Illuminates C (-v) z := by
  obtain ⟨v, hv, hgv, hspan⟩ := axis_kernel_generator g hg
  refine ⟨v, hv, hgv, ?_⟩
  intro C hC a ha b hb z hz hbz hza
  obtain ⟨y, hy, hgy⟩ := axis_interior_level g hC ha hb hbz hza
  have hker : g (y - z) = 0 := by
    rw [map_sub, hgy, sub_self]
  obtain ⟨t, ht⟩ := hspan (y - z) hker
  have hmem : z + t • v ∈ interior C := by
    rw [ht, add_comm, sub_add_cancel]
    exact hy
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · right
    refine ⟨neg_ne_zero.mpr hv, -t, neg_pos.mpr hneg, ?_⟩
    rw [neg_smul, smul_neg, neg_neg]
    exact hmem
  · left
    apply illuminates_of_mem_interior hv
    simpa [hzero] using hmem
  · exact Or.inl ⟨hv, t, hpos, hmem⟩

end ParallelPlanes
