-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Sliding
public import ParallelPlanes.Proofs.TriBasics

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane}

theorem mix_slides (hW : IsConvexBody W) (hc : TriangleChart M)
    (hs : Straddles A M W) (hn : ¬ Fits W M) : Slides A M 1 := by
  rcases hc with ⟨o, f, g, hfg, hM⟩
  rcases hs with ⟨a, b, ha, hb, hab, hstr⟩
  have hf_sub : Continuous (fun z : Plane => f (z - o)) :=
    (LinearMap.continuous_of_finiteDimensional f).comp (continuous_id.sub continuous_const)
  have hg_sub : Continuous (fun z : Plane => g (z - o)) :=
    (LinearMap.continuous_of_finiteDimensional g).comp (continuous_id.sub continuous_const)
  obtain ⟨x₀, hx₀W, hx₀min⟩ := hW.isCompact.exists_isMinOn hW.nonempty hf_sub.continuousOn
  obtain ⟨y₀, hy₀W, hy₀min⟩ := hW.isCompact.exists_isMinOn hW.nonempty hg_sub.continuousOn
  obtain ⟨z₀, hz₀W, hz₀max⟩ :=
    hW.isCompact.exists_isMaxOn hW.nonempty (hf_sub.add hg_sub).continuousOn
  let l : ℝ := f (x₀ - o)
  let m : ℝ := g (y₀ - o)
  let H : ℝ := f (z₀ - o) + g (z₀ - o)
  have hl : ∀ y ∈ W, l ≤ f (y - o) := fun _ hy => hx₀min hy
  have hm : ∀ y ∈ W, m ≤ g (y - o) := fun _ hy => hy₀min hy
  have hH : ∀ y ∈ W, f (y - o) + g (y - o) ≤ H := fun _ hy => hz₀max hy
  have hgap : 1 < H - l - m := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨u, hfu, hgu⟩ := hfg (-l) (-m)
    apply hn
    refine ⟨u, fun y hy => (hM (y + u)).2 ?_⟩
    have hsub : y + u - o = (y - o) + u := by abel
    have hfy : f (y + u - o) = f (y - o) - l := by
      rw [hsub, map_add, hfu]; ring
    have hgy : g (y + u - o) = g (y - o) - m := by
      rw [hsub, map_add, hgu]; ring
    have hly := hl y hy
    have hmy := hm y hy
    have hHy := hH y hy
    exact ⟨by linarith, by linarith, by linarith⟩
  have hcomb : ∀ x y : Plane, a • x + b • y - o = a • (x - o) + b • (y - o) := by
    intro x y
    have ho : a • o + b • o = o := by rw [← add_smul, hab, one_smul]
    calc a • x + b • y - o
        = a • x + b • y - (a • o + b • o) := by rw [ho]
      _ = (a • x - a • o) + (b • y - b • o) := by abel
      _ = a • (x - o) + b • (y - o) := by rw [smul_sub, smul_sub]
  have hf_comb : ∀ x y : Plane, f (a • x + b • y - o) = a * f (x - o) + b * f (y - o) := by
    intro x y
    rw [hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hg_comb : ∀ x y : Plane, g (a • x + b • y - o) = a * g (x - o) + b * g (y - o) := by
    intro x y
    rw [hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let ε : ℝ := b * (H - l - m - 1) / (3 * a)
  have hε : 0 < ε := div_pos (mul_pos hb (by linarith)) (by linarith)
  obtain ⟨t, hft, hgt⟩ := hfg (b * l / a + ε) (b * m / a + ε)
  have hopen : IsOpen {z : Plane | 0 < f (z - o) ∧ 0 < g (z - o) ∧ f (z - o) + g (z - o) < 1} :=
    (isOpen_lt (continuous_const : Continuous fun _ : Plane => (0 : ℝ)) hf_sub).inter
      ((isOpen_lt (continuous_const : Continuous fun _ : Plane => (0 : ℝ)) hg_sub).inter
        (isOpen_lt (hf_sub.add hg_sub) (continuous_const : Continuous fun _ : Plane => (1 : ℝ))))
  have hsubM : {z : Plane | 0 < f (z - o) ∧ 0 < g (z - o) ∧ f (z - o) + g (z - o) < 1} ⊆ M := by
    intro z hz
    exact (hM z).2 ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hsubInt :
      {z : Plane | 0 < f (z - o) ∧ 0 < g (z - o) ∧ f (z - o) + g (z - o) < 1} ⊆ interior M :=
    interior_maximal hsubM hopen
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have h3a_ne : (3 : ℝ) * a ≠ 0 := ne_of_gt (by linarith)
  have hbl : a * (b * l / a) = b * l := by
    calc a * (b * l / a) = b * l * (a / a) := by ring
      _ = b * l := by rw [div_self ha_ne, mul_one]
  have hbm : a * (b * m / a) = b * m := by
    calc a * (b * m / a) = b * m * (a / a) := by ring
      _ = b * m := by rw [div_self ha_ne, mul_one]
  have h3aε : 3 * (a * ε) = b * H - b * l - b * m - b := by
    dsimp only [ε]
    calc 3 * (a * (b * (H - l - m - 1) / (3 * a)))
        = (b * H - b * l - b * m - b) * ((3 * a) / (3 * a)) := by ring
      _ = b * H - b * l - b * m - b := by rw [div_self h3a_ne, mul_one]
  have haε : 0 < a * ε := mul_pos ha hε
  refine ⟨{t}, by simp, fun x hx => ⟨t, Finset.mem_singleton_self t, hsubInt ?_⟩⟩
  have hx₀M := (hM _).1 (hstr x hx x₀ hx₀W)
  have hy₀M := (hM _).1 (hstr x hx y₀ hy₀W)
  have hz₀M := (hM _).1 (hstr x hx z₀ hz₀W)
  have h1 : 0 ≤ a * f (x - o) + b * l := by
    have := hx₀M.1
    rwa [hf_comb] at this
  have h2 : 0 ≤ a * g (x - o) + b * m := by
    have := hy₀M.2.1
    rwa [hg_comb] at this
  have h3 : a * (f (x - o) + g (x - o)) + b * H ≤ 1 := by
    have := hz₀M.2.2
    rw [hf_comb, hg_comb] at this
    have heq : a * (f (x - o) + g (x - o)) + b * H =
        a * f (x - o) + b * f (z₀ - o) + (a * g (x - o) + b * g (z₀ - o)) := by
      dsimp only [H]; ring
    linarith
  have hsub : x + t - o = (x - o) + t := by abel
  have hfx : f (x + t - o) = f (x - o) + (b * l / a + ε) := by
    rw [hsub, map_add, hft]
  have hgx : g (x + t - o) = g (x - o) + (b * m / a + ε) := by
    rw [hsub, map_add, hgt]
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < a * f (x + t - o) := by
      have heq : a * f (x + t - o) = a * f (x - o) + b * l + a * ε := by
        calc a * f (x + t - o)
            = a * f (x - o) + a * (b * l / a) + a * ε := by rw [hfx]; ring
          _ = a * f (x - o) + b * l + a * ε := by rw [hbl]
      linarith
    nlinarith
  · have hpos : 0 < a * g (x + t - o) := by
      have heq : a * g (x + t - o) = a * g (x - o) + b * m + a * ε := by
        calc a * g (x + t - o)
            = a * g (x - o) + a * (b * m / a) + a * ε := by rw [hgx]; ring
          _ = a * g (x - o) + b * m + a * ε := by rw [hbm]
      linarith
    nlinarith
  · have hlt : a * (f (x + t - o) + g (x + t - o)) < a := by
      have heq : a * (f (x + t - o) + g (x + t - o)) =
          a * (f (x - o) + g (x - o)) + b * l + b * m + 2 * (a * ε) := by
        calc a * (f (x + t - o) + g (x + t - o))
            = a * (f (x - o) + g (x - o)) + a * (b * l / a) + a * (b * m / a) + 2 * (a * ε) := by
              rw [hfx, hgx]; ring
          _ = a * (f (x - o) + g (x - o)) + b * l + b * m + 2 * (a * ε) := by
              rw [hbl, hbm]
      linarith
    nlinarith

end ParallelPlanes
