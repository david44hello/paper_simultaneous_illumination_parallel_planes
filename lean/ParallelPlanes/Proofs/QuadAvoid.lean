-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.BoxRays

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma signVal_mul_self (b : Bool) :
    signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

private lemma eq_of_signVal_mul_neg {b c : Bool} {x : ℝ}
    (hb : signVal b * x < 0) (hc : signVal c * x < 0) : b = c := by
  cases b <;> cases c <;> norm_num [signVal] at hb hc ⊢ <;> linarith

theorem quad_avoided {W : Set Plane} (ho : IsOpen W)
    {L : Plane ≃ₗ[ℝ] Plane} {s : Quadrant} (hd : Disjoint W (quad L s))
    {u : Plane} (hu : u ∈ W) : ∃ j, signVal (s j) * L u j < 0 := by
  by_contra h
  have hn : ∀ j, 0 ≤ signVal (s j) * L u j := by
    intro j
    exact le_of_not_gt (fun hj => h ⟨j, hj⟩)
  let v : Plane := WithLp.toLp 2 (fun j : Fin 2 => signVal (s j))
  obtain ⟨w, hw⟩ := L.surjective v
  have hcont : Continuous (fun a : ℝ => u + a • w) := by
    fun_prop
  have hopen : IsOpen {a : ℝ | u + a • w ∈ W} :=
    ho.preimage hcont
  have hz : (0 : ℝ) ∈ {a : ℝ | u + a • w ∈ W} := by
    change u + (0 : ℝ) • w ∈ W
    simpa using hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hz
  obtain ⟨a, ha, haε⟩ := exists_between hε
  have hab : a ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha] using haε
  have hmem : u + a • w ∈ W := hball hab
  refine Set.disjoint_left.mp hd hmem ?_
  intro j
  rw [map_add, map_smul, hw]
  change 0 < signVal (s j) * (L u j + a * signVal (s j))
  rw [mul_add, mul_left_comm (signVal (s j)) a, signVal_mul_self, mul_one]
  exact add_pos_of_nonneg_of_pos (hn j) ha

theorem quad_avoided_pair {W : Set Plane} (ho : IsOpen W)
    {L : Plane ≃ₗ[ℝ] Plane} {s r : Quadrant} (hs : Disjoint W (quad L s))
    (hr : Disjoint W (quad L r)) (hne : s ≠ r) {j : Fin 2} (hj : s j = r j)
    {u : Plane} (hu : u ∈ W) : signVal (s j) * L u j ≤ 0 := by
  apply le_of_not_gt
  intro hpos
  obtain ⟨k, hk⟩ := quad_avoided ho hs hu
  obtain ⟨l, hl⟩ := quad_avoided ho hr hu
  have hkj : k ≠ j := by
    intro he
    rw [he] at hk
    exact (not_lt_of_ge hpos.le) hk
  have hlj : l ≠ j := by
    intro he
    rw [he, ← hj] at hl
    exact (not_lt_of_ge hpos.le) hl
  have hlk : l = k := by omega
  rw [hlk] at hl
  have heq : s k = r k := eq_of_signVal_mul_neg hk hl
  apply hne
  funext i
  have hi : i = j ∨ i = k := by omega
  rcases hi with hij | hik
  · rw [hij]
    exact hj
  · rw [hik]
    exact heq

theorem quad_avoided_three {W : Set Plane} (ho : IsOpen W)
    {L : Plane ≃ₗ[ℝ] Plane} {s : Quadrant}
    (hd : ∀ r, r ≠ s → Disjoint W (quad L r))
    {u : Plane} (hu : u ∈ W) : ∀ j, 0 ≤ signVal (s j) * L u j := by
  let r : Quadrant := fun j => if L u j < 0 then false else true
  have hn : ∀ j, 0 ≤ signVal (r j) * L u j := by
    intro j
    dsimp only [r]
    split_ifs with hj
    · exact mul_nonneg_of_nonpos_of_nonpos (by norm_num [signVal]) hj.le
    · exact mul_nonneg (by norm_num [signVal]) (le_of_not_gt hj)
  have hrs : r = s := by
    by_contra hne
    obtain ⟨j, hj⟩ := quad_avoided ho (hd r hne) hu
    exact (not_lt_of_ge (hn j)) hj
  rw [← hrs]
  exact hn

end ParallelPlanes
