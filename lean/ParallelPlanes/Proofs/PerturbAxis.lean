-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc
public import ParallelPlanes.Proofs.CommonAxis

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical BigOperators

namespace ParallelPlanes

set_option maxHeartbeats 2000000 in
private lemma max_on_pairs {t : ℕ} {C : Family t} (h : Bodies C)
    (F : Plane → ℝ) (hF : Continuous F) :
    ∃ a b : Fin t → Plane, (∀ i, a i ∈ C i) ∧ (∀ i, b i ∈ C i) ∧
      ∀ a' b' : Fin t → Plane, (∀ i, a' i ∈ C i) → (∀ i, b' i ∈ C i) →
        F ((∑ i, a' i) - (∑ i, b' i)) ≤ F ((∑ i, a i) - (∑ i, b i)) := by
  letI : ∀ i : Fin t, CompactSpace ↥(C i) :=
    fun i => isCompact_iff_compactSpace.mp (h i).isCompact
  let X := (i : Fin t) → ↥(C i)
  let x₀ : X := fun i => ⟨(h i).nonempty.choose, (h i).nonempty.choose_spec⟩
  let S : X → Plane := fun a => ∑ i, (a i).val
  have hS : Continuous S := by
    unfold S
    fun_prop
  have hc : Continuous (fun p : X × X => F (S p.1 - S p.2)) :=
    hF.comp ((hS.comp continuous_fst).sub (hS.comp continuous_snd))
  have hn : (Set.univ : Set (X × X)).Nonempty :=
    ⟨(x₀, x₀), Set.mem_univ _⟩
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn hn hc.continuousOn
  refine ⟨fun i => (p.1 i).val, fun i => (p.2 i).val,
    fun i => (p.1 i).property, fun i => (p.2 i).property, ?_⟩
  intro a' b' ha' hb'
  let q : X × X := (fun i => ⟨a' i, ha' i⟩, fun i => ⟨b' i, hb' i⟩)
  exact hp (Set.mem_univ q)

private lemma strict_of_perturbed_le (f : Plane →ₗ[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) {w x y : Plane} (hxy : x ≠ y)
    (hle : f (w + (x - y)) + ε * ‖w + (x - y)‖ ^ 2 ≤
      f w + ε * ‖w‖ ^ 2) :
    f x + 2 * ε * inner ℝ w x < f y + 2 * ε * inner ℝ w y := by
  have hpos : 0 < ε * ‖x - y‖ ^ 2 :=
    mul_pos hε (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2)
  rw [map_add, map_sub, norm_add_sq_real, inner_sub_right] at hle
  linear_combination hle + hpos

set_option maxHeartbeats 2000000 in
theorem perturb_axis {t : ℕ} {C : Family t} (h : Bodies C) (j : Fin t) (z : Plane) (hz : z ∈ C j)
    (f : Plane →ₗ[ℝ] ℝ) (r : ℝ) (hr : r < f z) :
    ∃ (g : Plane →ₗ[ℝ] ℝ) (a b : Fin t → Plane), r < f (a j) ∧ g ≠ 0 ∧
      ∀ i, a i ∈ C i ∧ b i ∈ C i ∧
        (∀ y ∈ C i, y ≠ a i → g y < g (a i)) ∧
        (∀ y ∈ C i, y ≠ b i → g (b i) < g y) := by
  have hn : Continuous (fun w : Plane => ‖w‖ ^ 2) := by
    fun_prop
  obtain ⟨u, v, _, _, hbound⟩ := max_on_pairs h (fun w => ‖w‖ ^ 2) hn
  let M : ℝ := ‖(∑ i, u i) - (∑ i, v i)‖ ^ 2
  have hM : 0 ≤ M := sq_nonneg _
  have hden : 0 < M + 1 := by linarith
  let ε : ℝ := (f z - r) / (M + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) hden
  have hgap : ε * M < f z - r := by
    calc
      ε * M < ε * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = f z - r := div_mul_cancel₀ _ hden.ne'
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have hc : Continuous (fun w : Plane => f w + ε * ‖w‖ ^ 2) :=
    hf.add (continuous_const.mul hn)
  obtain ⟨a, b, ha, hb, hmax⟩ :=
    max_on_pairs h (fun w => f w + ε * ‖w‖ ^ 2) hc
  let w : Plane := (∑ i, a i) - (∑ i, b i)
  have hw : ‖w‖ ^ 2 ≤ M := hbound a b ha hb
  have hsmall : ε * ‖w‖ ^ 2 < f z - r :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw hε.le) hgap
  have hplus (i : Fin t) (y : Plane) (hy : y ∈ C i) :
      f (w + (y - a i)) + ε * ‖w + (y - a i)‖ ^ 2 ≤
        f w + ε * ‖w‖ ^ 2 := by
    obtain ⟨a', ha', he⟩ := replace_coordinate ha i hy
    have heq : w + (y - a i) = (∑ k, a' k) - (∑ k, b k) := by
      rw [he]
      unfold w
      abel
    rw [heq]
    exact hmax a' b ha' hb
  have hminus (i : Fin t) (y : Plane) (hy : y ∈ C i) :
      f (w + (b i - y)) + ε * ‖w + (b i - y)‖ ^ 2 ≤
        f w + ε * ‖w‖ ^ 2 := by
    obtain ⟨b', hb', he⟩ := replace_coordinate hb i hy
    have heq : w + (b i - y) = (∑ k, a k) - (∑ k, b' k) := by
      rw [he]
      unfold w
      abel
    rw [heq]
    exact hmax a b' ha hb'
  have hlt : r < f (a j) := by
    have hzmax := hplus j z hz
    rw [map_add, map_sub f z (a j)] at hzmax
    have hnonneg : 0 ≤ ε * ‖w + (z - a j)‖ ^ 2 :=
      mul_nonneg hε.le (sq_nonneg _)
    linarith only [hzmax, hsmall, hnonneg]
  let g : Plane →ₗ[ℝ] ℝ := f + (2 * ε) • (innerSL ℝ w).toLinearMap
  have hg (x : Plane) : g x = f x + 2 * ε * inner ℝ w x := by
    rfl
  have htop (i : Fin t) : ∀ y ∈ C i, y ≠ a i → g y < g (a i) := by
    intro y hy hne
    rw [hg, hg]
    exact strict_of_perturbed_le f hε hne (hplus i y hy)
  have hbot (i : Fin t) : ∀ y ∈ C i, y ≠ b i → g (b i) < g y := by
    intro y hy hne
    rw [hg, hg]
    exact strict_of_perturbed_le f hε (Ne.symm hne) (hminus i y hy)
  have hg0 : g ≠ 0 := by
    obtain ⟨y, hy, hne⟩ := exists_other_point (h j) (a j)
    have hstrict := htop j y hy hne
    intro he
    rw [he] at hstrict
    exact (lt_irrefl (0 : ℝ)) hstrict
  exact ⟨g, a, b, hlt, hg0, fun i => ⟨ha i, hb i, htop i, hbot i⟩⟩

end ParallelPlanes
