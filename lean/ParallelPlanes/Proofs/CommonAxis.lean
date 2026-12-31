-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical BigOperators

namespace ParallelPlanes

set_option maxHeartbeats 2000000 in
private lemma compact_max_pair {E : Type} [NormedAddCommGroup E]
    {t : ℕ} {C : Fin t → Set E}
    (hk : ∀ i, IsCompact (C i)) (hn : ∀ i, (C i).Nonempty) :
    ∃ a b : Fin t → E, (∀ i, a i ∈ C i) ∧ (∀ i, b i ∈ C i) ∧
      ∀ a' b' : Fin t → E, (∀ i, a' i ∈ C i) → (∀ i, b' i ∈ C i) →
        ‖(∑ i, a' i) - (∑ i, b' i)‖ ≤ ‖(∑ i, a i) - (∑ i, b i)‖ := by
  let S : Set (Fin t → E) := Set.pi Set.univ C
  have hs : IsCompact S := isCompact_univ_pi hk
  let x : Fin t → E := fun i => Classical.choose (hn i)
  have hx : x ∈ S := fun i _ => Classical.choose_spec (hn i)
  have hne : (S ×ˢ S).Nonempty := ⟨(x, x), hx, hx⟩
  let F : (Fin t → E) × (Fin t → E) → ℝ :=
    fun p => ‖(∑ i, p.1 i) - (∑ i, p.2 i)‖
  have hsum : Continuous (fun y : Fin t → E => ∑ i, y i) := by
    fun_prop
  have h₁ : Continuous (fun p : (Fin t → E) × (Fin t → E) => ∑ i, p.1 i) :=
    hsum.comp continuous_fst
  have h₂ : Continuous (fun p : (Fin t → E) × (Fin t → E) => ∑ i, p.2 i) :=
    hsum.comp continuous_snd
  have hF : Continuous F := (h₁.sub h₂).norm
  obtain ⟨⟨a, b⟩, hab, hm⟩ :=
    (hs.prod hs).exists_isMaxOn hne hF.continuousOn
  refine ⟨a, b, fun i => hab.1 i (mem_univ i),
    fun i => hab.2 i (mem_univ i), ?_⟩
  intro a' b' ha' hb'
  have hab' : (a', b') ∈ S ×ˢ S :=
    ⟨fun i _ => ha' i, fun i _ => hb' i⟩
  change F (a', b') ≤ F (a, b)
  exact hm hab'

private lemma exists_max_pair {t : ℕ} {C : Family t} (hc : Bodies C) :
    ∃ a b : Fin t → Plane, (∀ i, a i ∈ C i) ∧ (∀ i, b i ∈ C i) ∧
      ∀ a' b' : Fin t → Plane, (∀ i, a' i ∈ C i) → (∀ i, b' i ∈ C i) →
        ‖(∑ i, a' i) - (∑ i, b' i)‖ ≤ ‖(∑ i, a i) - (∑ i, b i)‖ := by
  exact compact_max_pair (E := Plane) (C := C)
    (fun i => (hc i).isCompact) (fun i => (hc i).nonempty)

lemma replace_coordinate {t : ℕ} {C : Family t}
    {a : Fin t → Plane} (ha : ∀ i, a i ∈ C i)
    (i : Fin t) {z : Plane} (hz : z ∈ C i) :
    ∃ a' : Fin t → Plane, (∀ j, a' j ∈ C j) ∧
      (∑ j, a' j) = (∑ j, a j) + (z - a i) := by
  let a' : Fin t → Plane :=
    fun j => a j + (if j = i then z - a i else 0)
  refine ⟨a', ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      have hi : a' i = z := by
        change a i + (if i = i then z - a i else 0) = z
        rw [if_pos (Eq.refl i), add_comm, sub_add_cancel]
      rw [hi]
      exact hz
    · simpa [a', hj] using ha j
  · simp [a', Finset.sum_add_distrib]

lemma strict_of_norm_le {w x y : Plane} (hxy : x ≠ y)
    (h : ‖w + (x - y)‖ ≤ ‖w‖) :
    inner ℝ w x < inner ℝ w y := by
  have hs : ‖w + (x - y)‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real, inner_sub_right] at hs
  have hp : 0 < ‖x - y‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2
  linarith only [hs, hp]

lemma exists_other_point {K : Set Plane} (hK : IsConvexBody K)
    (a : Plane) : ∃ z ∈ K, z ≠ a := by
  obtain ⟨x, hx⟩ := hK.interior_nonempty
  by_cases hxa : x = a
  · subst x
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨v, hv⟩ := exists_ne (0 : Plane)
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := div_pos (half_pos hr) hnv
    have hd : dist (c • v + a) a = r / 2 := by
      rw [dist_eq_norm, show c • v + a - a = c • v by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact div_mul_cancel₀ _ hnv.ne'
    refine ⟨c • v + a, hball (Metric.mem_ball.mpr ?_), ?_⟩
    · rw [hd]
      exact half_lt_self hr
    · intro heq
      rw [heq, dist_self] at hd
      exact (half_pos hr).ne hd
  · exact ⟨x, interior_subset hx, hxa⟩

set_option maxHeartbeats 1000000 in
theorem common_axis {t : ℕ} (ht : 1 ≤ t) {C : Family t} (hc : Bodies C) :
    ∃ (g : Plane →ₗ[ℝ] ℝ) (a b : Fin t → Plane), g ≠ 0 ∧
      ∀ i, a i ∈ C i ∧ b i ∈ C i ∧
        (∀ z ∈ C i, z ≠ a i → g z < g (a i)) ∧
        (∀ z ∈ C i, z ≠ b i → g (b i) < g z) := by
  obtain ⟨a, b, ha, hb, hm⟩ := exists_max_pair hc
  let w : Plane := (∑ j, a j) - (∑ j, b j)
  let g : Plane →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap
  have htop : ∀ i, ∀ z ∈ C i, z ≠ a i → g z < g (a i) := by
    intro i z hz hne
    obtain ⟨a', ha', hsum⟩ := replace_coordinate ha i hz
    change inner ℝ w z < inner ℝ w (a i)
    apply strict_of_norm_le hne
    calc
      ‖w + (z - a i)‖ = ‖(∑ j, a' j) - (∑ j, b j)‖ := by
        rw [hsum]
        unfold w
        apply congrArg (fun v : Plane => ‖v‖)
        abel
      _ ≤ ‖w‖ := hm a' b ha' hb
  have hbottom : ∀ i, ∀ z ∈ C i, z ≠ b i → g (b i) < g z := by
    intro i z hz hne
    obtain ⟨b', hb', hsum⟩ := replace_coordinate hb i hz
    change inner ℝ w (b i) < inner ℝ w z
    apply strict_of_norm_le hne.symm
    calc
      ‖w + (b i - z)‖ = ‖(∑ j, a j) - (∑ j, b' j)‖ := by
        rw [hsum]
        unfold w
        apply congrArg (fun v : Plane => ‖v‖)
        abel
      _ ≤ ‖w‖ := hm a b' ha hb'
  have hg : g ≠ 0 := by
    let i : Fin t := ⟨0, ht⟩
    obtain ⟨z, hz, hne⟩ := exists_other_point (hc i) (a i)
    have hlt := htop i z hz hne
    intro heq
    simp [heq] at hlt
  exact ⟨g, a, b, hg, fun i => ⟨ha i, hb i, htop i, hbottom i⟩⟩

end ParallelPlanes
