-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Finite-to-Measure Transfer and Uniform Translate Increment

Proves Section 13 (`Lemma L-pass`) and Section 17.1 (`Lemma N-pass`, `Lemma N-threshold`,
and **Theorem 17.2** `\label{N-inc}`) of version 2 of the paper.
-/

open MeasureTheory Set Finset Filter
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.MeasurePass

section LayerCakeFinite

private theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun u => ∑ i ∈ s, f i u) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ u, (∑ i ∈ s, f i u) ∂μ = ∑ i ∈ s, ∫ u, f i u ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Weighted finite inequality from unweighted finite inequality via finite telescoping over
sorted distinct values of `w` (`L-pass` version). -/
private theorem weighted_L_ineq {E : Type*} [AddCommGroup E] [DecidableEq E]
    {S : Finset E} {C W : Set E} {b c : ℝ}
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ C →
      b * (F.card : ℝ) + c * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
        ((F + S).card : ℝ))
    (A : Finset E) (hAC : (A : Set E) ⊆ C) (w : E → ℝ) (hw : ∀ a ∈ A, 0 ≤ w a) :
    b * (∑ a ∈ A, w a) + c * (∑ a ∈ A.filter (fun t => t ∈ W), w a) ≤
      ∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
        (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w else 0) := by
  -- Use induction on the number of distinct positive values of `w` on `A`!
  suffices h : ∀ (k : ℕ) (w : E → ℝ), (∀ a ∈ A, 0 ≤ w a) →
      ((A.filter (fun a => 0 < w a)).image w).card ≤ k →
      b * (∑ a ∈ A, w a) + c * (∑ a ∈ A.filter (fun t => t ∈ W), w a) ≤
        ∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
          (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w else 0) by
    exact h ((A.filter (fun a => 0 < w a)).image w).card w hw le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw hcard
    have hw0 : ∀ a ∈ A, w a = 0 := by
      intro a ha
      by_contra hne
      have hpos : 0 < w a := lt_of_le_of_ne (hw a ha) (Ne.symm hne)
      have hmem : w a ∈ (A.filter (fun a => 0 < w a)).image w :=
        Finset.mem_image_of_mem w (Finset.mem_filter.mpr ⟨ha, hpos⟩)
      have := Finset.card_pos.mpr ⟨w a, hmem⟩
      omega
    have hS1 : ∑ a ∈ A, w a = 0 := Finset.sum_eq_zero hw0
    have hS2 : ∑ a ∈ A.filter (fun t => t ∈ W), w a = 0 :=
      Finset.sum_eq_zero fun a ha => hw0 a (Finset.mem_filter.mp ha).1
    have hS3 : ∀ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
        (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w else 0) = 0 := by
      intro z hz
      split_ifs with hne
      · apply le_antisymm
        · exact Finset.sup'_le hne w fun a ha => (hw0 a (Finset.mem_filter.mp ha).1).le
        · obtain ⟨a, ha⟩ := hne
          exact (hw0 a (Finset.mem_filter.mp ha).1).symm.le.trans (Finset.le_sup' w ha)
      · rfl
    rw [hS1, hS2, Finset.sum_eq_zero hS3]; ring_nf; exact le_rfl
  | succ k ih =>
    intro w hw hcard
    let posA := A.filter (fun a => 0 < w a)
    by_cases hpos_ne : posA.Nonempty
    · let vals := posA.image w
      have hvals_ne : vals.Nonempty := hpos_ne.image w
      let m := vals.min' hvals_ne
      have hm_mem : m ∈ vals := Finset.min'_mem vals hvals_ne
      obtain ⟨a₀, ha₀, hwa₀⟩ := Finset.mem_image.mp hm_mem
      have hm_pos : 0 < m := hwa₀ ▸ (Finset.mem_filter.mp ha₀).2
      have hm_le : ∀ a ∈ posA, m ≤ w a := fun a ha =>
        Finset.min'_le vals (w a) (Finset.mem_image_of_mem w ha)
      let w' : E → ℝ := fun a => if a ∈ posA then w a - m else 0
      have hw'_nn : ∀ a ∈ A, 0 ≤ w' a := by
        intro a ha; dsimp [w']; split_ifs with h
        · linarith [hm_le a h]
        · exact le_rfl
      have hw_split : ∀ a ∈ A, w a = w' a + if a ∈ posA then m else 0 := by
        intro a ha; dsimp [w']; split_ifs with h
        · ring
        · have hnot : ¬ (0 < w a) := fun hp => h (Finset.mem_filter.mpr ⟨ha, hp⟩)
          linarith [hw a ha]
      have hcard' : ((A.filter (fun a => 0 < w' a)).image w').card ≤ k := by
        have hinj : (A.filter (fun a => 0 < w' a)).image w' ⊆ (vals.erase m).image (fun v => v - m) := by
          intro y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨haA, hw'pos⟩ := Finset.mem_filter.mp ha
          have hap : a ∈ posA := by
            by_contra hnot; simp [w', hnot] at hw'pos
          have hw'eq : w' a = w a - m := by simp [w', hap]
          rw [hw'eq] at hw'pos ⊢
          refine Finset.mem_image.mpr ⟨w a, Finset.mem_erase.mpr ⟨by linarith, Finset.mem_image_of_mem w hap⟩, rfl⟩
        have h1 := (Finset.card_le_card hinj).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem hm_mem] at h1
        have hvals_le : vals.card ≤ k + 1 := hcard
        omega
      have hIH := ih w' hw'_nn hcard'
      have hF := hfin posA ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hAC)
      have hFm := mul_le_mul_of_nonneg_left hF hm_pos.le
      -- Combine `hIH` and `hFm`
      have hsum1 : ∑ a ∈ A, w a = (∑ a ∈ A, w' a) + m * (posA.card : ℝ) := by
        calc ∑ a ∈ A, w a = ∑ a ∈ A, (w' a + if a ∈ posA then m else 0) :=
              Finset.sum_congr rfl hw_split
          _ = (∑ a ∈ A, w' a) + ∑ a ∈ A, (if a ∈ posA then m else 0) := Finset.sum_add_distrib
          _ = (∑ a ∈ A, w' a) + m * (posA.card : ℝ) := by
              congr 1
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsum2 : ∑ a ∈ A.filter (fun t => t ∈ W), w a =
          (∑ a ∈ A.filter (fun t => t ∈ W), w' a) + m * ((posA.filter (fun t => t ∈ W)).card : ℝ) := by
        calc ∑ a ∈ A.filter (fun t => t ∈ W), w a
            = ∑ a ∈ A.filter (fun t => t ∈ W), (w' a + if a ∈ posA then m else 0) :=
              Finset.sum_congr rfl fun a ha => hw_split a (Finset.mem_filter.mp ha).1
          _ = (∑ a ∈ A.filter (fun t => t ∈ W), w' a) +
              ∑ a ∈ A.filter (fun t => t ∈ W), (if a ∈ posA then m else 0) := Finset.sum_add_distrib
          _ = (∑ a ∈ A.filter (fun t => t ∈ W), w' a) + m * ((posA.filter (fun t => t ∈ W)).card : ℝ) := by
              congr 1
              rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 1
              exact congrArg (fun (s : Finset E) => (s.card : ℝ)) (by
                ext a; simp [posA, and_assoc, and_left_comm, and_comm])
      have hsum3 : (∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
            (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w' else 0)) +
            m * ((posA + S).card : ℝ) =
          ∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
            (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w else 0) := by
        have hsub : posA + S ⊆ A + S := Finset.add_subset_add (Finset.filter_subset _ _) Finset.Subset.rfl
        have hm_sum : m * ((posA + S).card : ℝ) = ∑ z ∈ A + S, (if z ∈ posA + S then m else 0) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hm_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty := by
          obtain ⟨a, ha, x, hx, hax⟩ := Finset.mem_add.mp hz
          exact ⟨a, Finset.mem_filter.mpr ⟨ha, x, hx, hax⟩⟩
        simp only [hne, ↓reduceDIte]
        let Fz := A.filter (fun a => ∃ x ∈ S, a + x = z)
        by_cases hzpos : z ∈ posA + S
        · simp only [hzpos, ↓reduceIte]
          apply le_antisymm
          · have h1 : Fz.sup' hne w' + m ≤ Fz.sup' hne w := by
              obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' hne w'
              rw [hsup]
              by_cases hap : a ∈ posA
              · have : w' a + m = w a := by simp [w', hap]
                rw [this]; exact Finset.le_sup' w ha
              · have hw'0 : w' a = 0 := by simp [w', hap]
                rw [hw'0, zero_add]
                obtain ⟨a₁, ha₁, x₁, hx₁, hax₁⟩ := Finset.mem_add.mp hzpos
                have ha₁_Fz : a₁ ∈ Fz := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₁).1, x₁, hx₁, hax₁⟩
                exact (hm_le a₁ ha₁).trans (Finset.le_sup' w ha₁_Fz)
            exact h1
          · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' hne w
            rw [hsup]
            have haA := (Finset.mem_filter.mp ha).1
            by_cases hap : a ∈ posA
            · have : w a = w' a + m := by simp [w', hap]
              rw [this]; linarith [Finset.le_sup' w' ha]
            · have hw0 : w a = 0 := by
                have hnot : ¬ (0 < w a) := fun hp => hap (Finset.mem_filter.mpr ⟨haA, hp⟩)
                linarith [hw a haA]
              have hnn : 0 ≤ Fz.sup' hne w' := (hw'_nn a haA).trans (Finset.le_sup' w' ha)
              linarith
        · simp only [hzpos, ↓reduceIte, add_zero]
          have hno : ∀ a ∈ Fz, a ∉ posA := by
            intro a ha hap
            obtain ⟨_, x, hx, hax⟩ := Finset.mem_filter.mp ha
            exact hzpos (Finset.mem_add.mpr ⟨a, hap, x, hx, hax⟩)
          have heq : ∀ a ∈ Fz, w' a = w a := by
            intro a ha
            have hna := hno a ha
            have haA := (Finset.mem_filter.mp ha).1
            have hnot : ¬ (0 < w a) := fun hp => hna (Finset.mem_filter.mpr ⟨haA, hp⟩)
            have hw0 : w a = 0 := le_antisymm (not_lt.mp hnot) (hw a haA)
            simp [w', hna, hw0]
          exact Finset.sup'_congr hne rfl heq
      rw [hsum1, hsum2, ← hsum3]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hpos_ne
      have hcard0 : ((A.filter (fun a => 0 < w a)).image w).card ≤ k := by
        change (posA.image w).card ≤ k; simp [hpos_ne]
      exact ih w hw hcard0

/-- Weighted finite difference inequality (`N-pass` version) by the exact same induction on
distinct positive values of `w`. -/
private theorem weighted_N_ineq {E : Type*} [AddCommGroup E] [DecidableEq E]
    {Y Q : Finset E} (_hQY : Q ⊆ Y) {U : Set E} {b : ℝ}
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ U →
      b * (F.card : ℝ) ≤ ((F + Y).card : ℝ) - ((F + Q).card : ℝ))
    (A : Finset E) (hAU : (A : Set E) ⊆ U) (w : E → ℝ) (hw : ∀ a ∈ A, 0 ≤ w a) :
    b * (∑ a ∈ A, w a) ≤
      (∑ z ∈ A + Y, (if hz : (A.filter (fun a => ∃ y ∈ Y, a + y = z)).Nonempty then
          (A.filter (fun a => ∃ y ∈ Y, a + y = z)).sup' hz w else 0)) -
      (∑ z ∈ A + Q, (if hz : (A.filter (fun a => ∃ q ∈ Q, a + q = z)).Nonempty then
          (A.filter (fun a => ∃ q ∈ Q, a + q = z)).sup' hz w else 0)) := by
  suffices h : ∀ (k : ℕ) (w : E → ℝ), (∀ a ∈ A, 0 ≤ w a) →
      ((A.filter (fun a => 0 < w a)).image w).card ≤ k →
      b * (∑ a ∈ A, w a) ≤
        (∑ z ∈ A + Y, (if hz : (A.filter (fun a => ∃ y ∈ Y, a + y = z)).Nonempty then
            (A.filter (fun a => ∃ y ∈ Y, a + y = z)).sup' hz w else 0)) -
        (∑ z ∈ A + Q, (if hz : (A.filter (fun a => ∃ q ∈ Q, a + q = z)).Nonempty then
            (A.filter (fun a => ∃ q ∈ Q, a + q = z)).sup' hz w else 0)) by
    exact h ((A.filter (fun a => 0 < w a)).image w).card w hw le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw hcard
    have hw0 : ∀ a ∈ A, w a = 0 := by
      intro a ha; by_contra hne
      have hpos : 0 < w a := lt_of_le_of_ne (hw a ha) (Ne.symm hne)
      have hmem : w a ∈ (A.filter (fun a => 0 < w a)).image w :=
        Finset.mem_image_of_mem w (Finset.mem_filter.mpr ⟨ha, hpos⟩)
      have := Finset.card_pos.mpr ⟨w a, hmem⟩
      omega
    have hS0 : ∀ (S : Finset E), ∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
        (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w else 0) = 0 := fun S =>
      Finset.sum_eq_zero fun z _ => by
        split_ifs with hne
        · apply le_antisymm
          · exact Finset.sup'_le hne w fun a ha => (hw0 a (Finset.mem_filter.mp ha).1).le
          · obtain ⟨a, ha⟩ := hne
            exact (hw0 a (Finset.mem_filter.mp ha).1).symm.le.trans (Finset.le_sup' w ha)
        · rfl
    rw [Finset.sum_eq_zero hw0, hS0 Y, hS0 Q]; ring_nf; exact le_rfl
  | succ k ih =>
    intro w hw hcard
    let posA := A.filter (fun a => 0 < w a)
    by_cases hpos_ne : posA.Nonempty
    · let vals := posA.image w
      have hvals_ne : vals.Nonempty := hpos_ne.image w
      let m := vals.min' hvals_ne
      have hm_mem : m ∈ vals := Finset.min'_mem vals hvals_ne
      obtain ⟨a₀, ha₀, hwa₀⟩ := Finset.mem_image.mp hm_mem
      have hm_pos : 0 < m := hwa₀ ▸ (Finset.mem_filter.mp ha₀).2
      have hm_le : ∀ a ∈ posA, m ≤ w a := fun a ha =>
        Finset.min'_le vals (w a) (Finset.mem_image_of_mem w ha)
      let w' : E → ℝ := fun a => if a ∈ posA then w a - m else 0
      have hw'_nn : ∀ a ∈ A, 0 ≤ w' a := fun a ha => by
        dsimp [w']; split_ifs with h; linarith [hm_le a h]; exact le_rfl
      have hw_split : ∀ a ∈ A, w a = w' a + if a ∈ posA then m else 0 := fun a ha => by
        dsimp [w']; split_ifs with h
        · ring
        · have hnot : ¬ (0 < w a) := fun hp => h (Finset.mem_filter.mpr ⟨ha, hp⟩)
          linarith [hw a ha]
      have hcard' : ((A.filter (fun a => 0 < w' a)).image w').card ≤ k := by
        have hinj : (A.filter (fun a => 0 < w' a)).image w' ⊆ (vals.erase m).image (fun v => v - m) := by
          intro y hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨haA, hw'pos⟩ := Finset.mem_filter.mp ha
          have hap : a ∈ posA := by by_contra hnot; simp [w', hnot] at hw'pos
          have hw'eq : w' a = w a - m := by simp [w', hap]
          rw [hw'eq] at hw'pos ⊢
          exact Finset.mem_image.mpr ⟨w a, Finset.mem_erase.mpr ⟨by linarith, Finset.mem_image_of_mem w hap⟩, rfl⟩
        have h1 := (Finset.card_le_card hinj).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem hm_mem] at h1
        have hvals_le : vals.card ≤ k + 1 := hcard
        omega
      have hIH := ih w' hw'_nn hcard'
      have hF := hfin posA ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hAU)
      have hFm := mul_le_mul_of_nonneg_left hF hm_pos.le
      have hsum1 : ∑ a ∈ A, w a = (∑ a ∈ A, w' a) + m * (posA.card : ℝ) := by
        calc ∑ a ∈ A, w a = ∑ a ∈ A, (w' a + if a ∈ posA then m else 0) := Finset.sum_congr rfl hw_split
          _ = (∑ a ∈ A, w' a) + ∑ a ∈ A, (if a ∈ posA then m else 0) := Finset.sum_add_distrib
          _ = (∑ a ∈ A, w' a) + m * (posA.card : ℝ) := by
              congr 1
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hstep : ∀ (S : Finset E),
          (∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
              (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w' else 0)) +
              m * ((posA + S).card : ℝ) =
          ∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
              (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w else 0) := by
        intro S
        have hsub : posA + S ⊆ A + S := Finset.add_subset_add (Finset.filter_subset _ _) Finset.Subset.rfl
        have hm_sum : m * ((posA + S).card : ℝ) = ∑ z ∈ A + S, (if z ∈ posA + S then m else 0) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hm_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty := by
          obtain ⟨a, ha, x, hx, hax⟩ := Finset.mem_add.mp hz
          exact ⟨a, Finset.mem_filter.mpr ⟨ha, x, hx, hax⟩⟩
        simp only [hne, ↓reduceDIte]
        let Fz := A.filter (fun a => ∃ x ∈ S, a + x = z)
        by_cases hzpos : z ∈ posA + S
        · simp only [hzpos, ↓reduceIte]
          apply le_antisymm
          · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' hne w'
            rw [hsup]
            by_cases hap : a ∈ posA
            · have : w' a + m = w a := by simp [w', hap]
              rw [this]; exact Finset.le_sup' w ha
            · have hw'0 : w' a = 0 := by simp [w', hap]
              rw [hw'0, zero_add]
              obtain ⟨a₁, ha₁, x₁, hx₁, hax₁⟩ := Finset.mem_add.mp hzpos
              have ha₁_Fz : a₁ ∈ Fz := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha₁).1, x₁, hx₁, hax₁⟩
              exact (hm_le a₁ ha₁).trans (Finset.le_sup' w ha₁_Fz)
          · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' hne w
            rw [hsup]
            have haA := (Finset.mem_filter.mp ha).1
            by_cases hap : a ∈ posA
            · have : w a = w' a + m := by simp [w', hap]
              rw [this]; linarith [Finset.le_sup' w' ha]
            · have hw0 : w a = 0 := by
                have hnot : ¬ (0 < w a) := fun hp => hap (Finset.mem_filter.mpr ⟨haA, hp⟩)
                linarith [hw a haA]
              have hnn : 0 ≤ Fz.sup' hne w' := (hw'_nn a haA).trans (Finset.le_sup' w' ha)
              linarith
        · simp only [hzpos, ↓reduceIte, add_zero]
          have hno : ∀ a ∈ Fz, a ∉ posA := fun a ha hap =>
            let ⟨_, x, hx, hax⟩ := Finset.mem_filter.mp ha
            hzpos (Finset.mem_add.mpr ⟨a, hap, x, hx, hax⟩)
          exact Finset.sup'_congr hne rfl fun a ha => by
            have hna := hno a ha
            have haA := (Finset.mem_filter.mp ha).1
            have hnot : ¬ (0 < w a) := fun hp => hna (Finset.mem_filter.mpr ⟨haA, hp⟩)
            have hw0 : w a = 0 := le_antisymm (not_lt.mp hnot) (hw a haA)
            simp [w', hna, hw0]
      rw [hsum1, ← hstep Y, ← hstep Q]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hpos_ne
      exact ih w hw (by change (posA.image w).card ≤ k; rw [hpos_ne]; simp)

end LayerCakeFinite

section FolnerBox

/-- Polynomial-growth Følner box lemma: for any finite nonempty `S ⊆ E` and any `ε > 0`,
there exists a finite nonempty `G ⊆ E` such that:
1. `#(G + S) ≤ (1 + ε) * #G`, and
2. for every nonempty `Q ⊆ S`, `∃ G' ⊆ G`, `(1 + ε)⁻¹ * #G ≤ #G'` and `∀ q ∈ Q, G' + {q} ⊆ G + {q}`...
actually even stronger: `∃ I ⊆ G + Q`, `(1 + ε)⁻¹ * #G ≤ #I` and `∀ p ∈ I, ∀ q ∈ Q, p - q ∈ G`! -/
private theorem exists_folner_box {E : Type*} [AddCommGroup E] [DecidableEq E]
    {S : Finset E} (hSne : S.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset E), G.Nonempty ∧
      ((G + S).card : ℝ) ≤ (1 + ε) * (G.card : ℝ) ∧
      ∀ Q : Finset E, Q ⊆ S → Q.Nonempty →
        ∃ (I : Finset E), (∀ p ∈ I, ∀ q ∈ Q, p - q ∈ G) ∧
          (G.card : ℝ) ≤ (1 + ε) * (I.card : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := hSne
  let m := S.card
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v : Fin m → E := fun i => (e i).1 - s₀
  let box (N : ℕ) : Finset E :=
    (Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(N : ℤ)) (N : ℤ))).image
      (fun c => ∑ i : Fin m, c i • v i)
  have h0_mem : ∀ N, (0 : E) ∈ box N := fun N => by
    refine Finset.mem_image.mpr ⟨fun _ => 0, ?_, by simp⟩
    simp [Fintype.mem_piFinset]
  have hbox_ne : ∀ N, (box N).Nonempty := fun N => ⟨0, h0_mem N⟩
  have hbox_mono : ∀ {N₁ N₂}, N₁ ≤ N₂ → box N₁ ⊆ box N₂ := by
    intro N₁ N₂ hle x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
    rw [Fintype.mem_piFinset] at hc ⊢
    intro i; have := Finset.mem_Icc.mp (hc i)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hbox_card_le : ∀ N : ℕ, (box N).card ≤ (2 * N + 1) ^ m := by
    intro N
    calc (box N).card ≤ (Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(N : ℤ)) (N : ℤ))).card :=
          Finset.card_image_le
      _ = ∏ _i : Fin m, (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := Fintype.card_piFinset _
      _ = (2 * N + 1) ^ m := by
          simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; omega
  -- By polynomial growth, there exists `N ≥ 1` with `#(box (N + 1)) ≤ (1 + ε) * #(box (N - 1))`
  have hexN : ∃ N : ℕ, 1 ≤ N ∧ ((box (N + 1)).card : ℝ) ≤ (1 + ε) * ((box (N - 1)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ k : ℕ, (1 + ε) ^ k ≤ ((box (2 * k)).card : ℝ) := by
      intro k
      induction k with
      | zero =>
        have h1 : 1 ≤ (box 0).card := Finset.card_pos.mpr (hbox_ne 0)
        simpa using (Nat.one_le_cast (α := ℝ)).mpr h1
      | succ k ih =>
        have hstep := hall (2 * k + 1) (by omega)
        have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        have h2 : 2 * k + 1 - 1 = 2 * k := by omega
        rw [h1, h2] at hstep
        rw [pow_succ']
        have hpos : 0 < 1 + ε := by linarith
        linarith [mul_le_mul_of_nonneg_left ih hpos.le]
    -- Exponential `(1 + ε)^k` exceeds `(4k + 1)^m` for large `k`
    have htend : Tendsto (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ m / (1 + ε) ^ k) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) ^ m) / (1 + ε) ^ k) atTop (nhds 0) :=
        tendsto_pow_const_div_const_pow_of_one_lt m (by linarith : (1 : ℝ) < 1 + ε)
      have hbound : ∀ k : ℕ, 1 ≤ k →
          ((4 * k + 1 : ℕ) : ℝ) ^ m / (1 + ε) ^ k ≤ (5 : ℝ) ^ m * ((k : ℝ) ^ m / (1 + ε) ^ k) := by
        intro k hk
        have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        have hle : ((4 * k + 1 : ℕ) : ℝ) ≤ 5 * (k : ℝ) := by push_cast; linarith
        have hpow : ((4 * k + 1 : ℕ) : ℝ) ^ m ≤ (5 * (k : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) hle m
        rw [mul_pow] at hpow
        have hpos : 0 < (1 + ε) ^ k := pow_pos (by linarith) k
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hpow hpos.le
      refine squeeze_zero_norm' ?_ (by simpa using h1.const_mul ((5 : ℝ) ^ m))
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbound k hk
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
    have h1 := hgrow k
    have h2 : ((box (2 * k)).card : ℝ) ≤ ((4 * k + 1 : ℕ) : ℝ) ^ m := by
      have := hbox_card_le (2 * k)
      have hcast : ((box (2 * k)).card : ℝ) ≤ (((2 * (2 * k) + 1) ^ m : ℕ) : ℝ) :=
        Nat.cast_le.mpr this
      simpa [show 2 * (2 * k) + 1 = 4 * k + 1 by omega] using hcast
    have hpos : 0 < (1 + ε) ^ k := pow_pos (by linarith) k
    have hlt : ((4 * k + 1 : ℕ) : ℝ) ^ m < (1 + ε) ^ k := (div_lt_one hpos).mp hk
    linarith
  obtain ⟨N, hN1, hNbound⟩ := hexN
  refine ⟨box N, hbox_ne N, ?_, ?_⟩
  · -- `#(box N + S) ≤ #(box (N + 1)) ≤ (1 + ε) * #(box (N - 1)) ≤ (1 + ε) * #(box N)`
    have hsub : box N + S ⊆ (box (N + 1)).image (· + s₀) := by
      intro z hz
      obtain ⟨g, hg, x, hx, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hg
      let i := e.symm ⟨x, hx⟩
      have hxi : x = v i + s₀ := by
        dsimp [v, i]; simp
      refine Finset.mem_image.mpr ⟨(∑ j : Fin m, c j • v j) + v i, ?_, by rw [hxi]; abel⟩
      refine Finset.mem_image.mpr ⟨Function.update c i (c i + 1), ?_, ?_⟩
      · rw [Fintype.mem_piFinset] at hc ⊢
        intro j; by_cases hj : j = i
        · subst hj; simp only [Function.update_self]
          have := Finset.mem_Icc.mp (hc i)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · simp only [Function.update_of_ne hj]
          have := Finset.mem_Icc.mp (hc j)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hsum := Finset.add_sum_erase Finset.univ (fun j => Function.update c i (c i + 1) j • v j)
          (Finset.mem_univ i)
        have hsum' := Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ i)
        have hrest : ∑ j ∈ Finset.univ.erase i, Function.update c i (c i + 1) j • v j =
            ∑ j ∈ Finset.univ.erase i, c j • v j :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [← hsum, ← hsum', hrest, Function.update_self, add_zsmul, one_zsmul]
        abel
    have hc1 : ((box N + S).card : ℝ) ≤ ((box (N + 1)).card : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
    have hc2 : ((box (N - 1)).card : ℝ) ≤ ((box N).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hbox_mono (by omega)))
    linarith [mul_le_mul_of_nonneg_left hc2 (by linarith : (0 : ℝ) ≤ 1 + ε)]
  · intro Q hQS _hQne
    refine ⟨(box (N - 1)).image (· + s₀), ?_, ?_⟩
    · intro p hp q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
      let i := e.symm ⟨q, hQS hq⟩
      have hqi : q = v i + s₀ := by dsimp [v, i]; simp
      have heq : (∑ j : Fin m, c j • v j) + s₀ - q = (∑ j : Fin m, c j • v j) - v i := by
        rw [hqi]; abel
      rw [heq]
      refine Finset.mem_image.mpr ⟨Function.update c i (c i - 1), ?_, ?_⟩
      · rw [Fintype.mem_piFinset] at hc ⊢
        intro j; by_cases hj : j = i
        · subst hj; simp only [Function.update_self]
          have := Finset.mem_Icc.mp (hc i)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · simp only [Function.update_of_ne hj]
          have := Finset.mem_Icc.mp (hc j)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hsum := Finset.add_sum_erase Finset.univ (fun j => Function.update c i (c i - 1) j • v j)
          (Finset.mem_univ i)
        have hsum' := Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ i)
        have hrest : ∑ j ∈ Finset.univ.erase i, Function.update c i (c i - 1) j • v j =
            ∑ j ∈ Finset.univ.erase i, c j • v j :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [← hsum, ← hsum', hrest, Function.update_self, sub_zsmul, one_zsmul]
        abel
    · have hc_img : ((box (N - 1)).image (· + s₀)).card = (box (N - 1)).card :=
        Finset.card_image_of_injective _ (add_left_injective s₀)
      have hc1 : ((box N).card : ℝ) ≤ ((box (N + 1)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (hbox_mono (by omega)))
      rw [hc_img]
      exact hc1.trans hNbound

end FolnerBox

section MeasureTransfer

/-- Translation invariance of `translateEnvelope`: shifting every element of `Y` by `-q`
leaves `translateEnvelope μ Y` unchanged. -/
private theorem translateEnvelope_image_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Y : Finset E) (q : E) :
    translateEnvelope μ ((Y.image (fun x => x - q) : Finset E) : Set E) =
      translateEnvelope μ (Y : Set E) := by
  unfold translateEnvelope
  congr 1; congr 1; ext r; constructor
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν.map (fun t => t + q), fun x hx => ?_, ?_⟩
    · have hx' : x - q ∈ (Y.image (fun y => y - q) : Set E) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
      have h1 := hν (x - q) hx'
      have hmap : translateMeasure μ x = (translateMeasure μ (x - q)).map (fun t => t + q) := by
        unfold translateMeasure
        rw [Measure.map_map (measurable_add_const q) (measurable_add_const (x - q))]
        congr 1; ext t; dsimp only [Function.comp]; abel
      rw [hmap]
      exact Measure.map_mono h1 (measurable_add_const q)
    · rw [Measure.map_apply (measurable_add_const q) MeasurableSet.univ]; simp
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν.map (fun t => t - q), fun y hy => ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h1 := hν x hx
      have hmap : translateMeasure μ (x - q) = (translateMeasure μ x).map (fun t => t - q) := by
        unfold translateMeasure
        rw [Measure.map_map (measurable_sub_const q) (measurable_add_const x)]
        congr 1; ext t; dsimp only [Function.comp]; abel
      rw [hmap]
      exact Measure.map_mono h1 (measurable_sub_const q)
    · rw [Measure.map_apply (measurable_sub_const q) MeasurableSet.univ]; simp

/-- Key Radon–Nikodym integral identity for any `q ∈ G + S`:
integrating `max_{g ∈ G, x ∈ S, g + x = q} (dλ_g / dλ)` against `λ = ∑_{g ∈ G} λ_g`
(where `λ_g = μ_{-g}`) equals `V_μ({x ∈ S | q - x ∈ G})`, hence `≤ V_μ(S)` (and `= V_μ(Q)` when
`∀ x ∈ Q, q - x ∈ G`). -/
private theorem integral_sup_shifted_rnDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (G : Finset E) (T : Finset E) (q : E) :
    let lam : Measure E := ∑ g ∈ G, translateMeasure μ (-g)
    let Tq : Finset E := T.filter (fun x => q - x ∈ G)
    (∫⁻ u, (G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
        (fun g => (translateMeasure μ (-g)).rnDeriv lam u) ∂lam).toReal =
      translateEnvelope μ (Tq : Set E) := by
  intro lam Tq
  have hlam_fin : IsFiniteMeasure lam := ⟨by
    have happ : lam Set.univ = ∑ g ∈ G, translateMeasure μ (-g) Set.univ := by
      induction G using Finset.induction_on with
      | empty => simp [lam]
      | @insert a G' ha ih =>
        simp [lam, Finset.sum_insert ha, ih]
    rw [happ]
    refine ENNReal.sum_lt_top.mpr fun g _ => ?_
    exact (Measure.isFiniteMeasure_map μ (fun t => t + -g)).measure_univ_lt_top⟩
  let Gq := G.filter (fun g => ∃ x ∈ T, g + x = q)
  -- Notice `Gq` is in bijection with `Tq` via `x ↦ q - x`, and `translateMeasure μ (- (q - x)) = translateMeasure μ (x - q)`!
  have hbij : Gq = Tq.image (fun x => q - x) := by
    ext g; simp only [Gq, Tq, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hg, x, hx, hgx⟩
      refine ⟨x, ⟨hx, ?_⟩, ?_⟩
      · have : q - x = g := by rw [← hgx]; abel
        rwa [this]
      · rw [← hgx]; abel
    · rintro ⟨x, ⟨hx, hqx⟩, rfl⟩
      exact ⟨hqx, x, hx, by abel⟩
  -- For any `ν` majorizing all `translateMeasure μ (-g)` (`g ∈ Gq`), `∫⁻ sup_{g ∈ Gq} rnDeriv ≤ ν univ`,
  -- and conversely `lam.withDensity (sup_{g ∈ Gq} rnDeriv)` majorizes all `translateMeasure μ (-g)` (`g ∈ Gq`)!
  have h_ac : ∀ g ∈ Gq, translateMeasure μ (-g) ≪ lam := fun g hg => by
    refine Measure.absolutelyContinuous_of_le (Measure.le_iff'.mpr fun s => ?_)
    have hgG : g ∈ G := (Finset.mem_filter.mp hg).1
    have happ : lam s = ∑ g' ∈ G, translateMeasure μ (-g') s := by
      induction G using Finset.induction_on with
      | empty => simp [lam]
      | @insert a G' ha ih => simp [lam, Finset.sum_insert ha]
    rw [happ]
    exact Finset.single_le_sum (f := fun g' => translateMeasure μ (-g') s) (fun _ _ => bot_le) hgG
  have h_enn : sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ g ∈ (Gq : Set E), translateMeasure μ (-g) ≤ ν) ∧ ν Set.univ = r} =
      ∫⁻ u, Gq.sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u) ∂lam := by
    apply le_antisymm
    · refine sInf_le ⟨lam.withDensity (fun u => Gq.sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u)),
        fun g hg => ?_, ?_⟩
      · have hfm : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
        calc translateMeasure μ (-g) = lam.withDensity ((translateMeasure μ (-g)).rnDeriv lam) :=
              (Measure.withDensity_rnDeriv_eq _ lam (h_ac g hg)).symm
          _ ≤ lam.withDensity (fun u => Gq.sup (fun g' => (translateMeasure μ (-g')).rnDeriv lam u)) :=
              withDensity_mono (Filter.Eventually.of_forall fun u =>
                Finset.le_sup (f := fun g' => (translateMeasure μ (-g')).rnDeriv lam u) hg)
      · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    · refine le_sInf ?_
      rintro r ⟨ν, hν, rfl⟩
      by_cases hνtop : ν Set.univ = ⊤
      · rw [hνtop]; exact le_top
      have hν_fin : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hνtop⟩
      have hle_ae : ∀ g ∈ Gq, (translateMeasure μ (-g)).rnDeriv lam ≤ᵐ[lam] ν.rnDeriv lam := by
        intro g hg
        have hfm : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
        obtain ⟨A, hAm, hAsing, hAlam⟩ := ν.mutuallySingular_singularPart lam
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
          fun s hs _ => ?_
        have h1 : ∫⁻ u in s, (translateMeasure μ (-g)).rnDeriv lam u ∂lam = translateMeasure μ (-g) s :=
          Measure.setLIntegral_rnDeriv (h_ac g hg) s
        have h2 : translateMeasure μ (-g) s = translateMeasure μ (-g) (s ∩ A) := by
          have hdiff : translateMeasure μ (-g) (s \ A) = 0 :=
            measure_mono_null (Set.sdiff_subset_compl s A) (h_ac g hg hAlam)
          conv_lhs => rw [(Set.inter_union_sdiff s A).symm]
          rw [measure_union (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right) (hs.diff hAm),
            hdiff, add_zero]
        have h3 : translateMeasure μ (-g) (s ∩ A) ≤ ν (s ∩ A) := hν g hg (s ∩ A)
        have h4 : ν (s ∩ A) = ∫⁻ u in s ∩ A, ν.rnDeriv lam u ∂lam := by
          have hdec := ν.haveLebesgueDecomposition_add lam
          conv_lhs => rw [hdec]
          simp only [add_apply]
          have h0 : ν.singularPart lam (s ∩ A) = 0 := measure_mono_null Set.inter_subset_right hAsing
          rw [h0, zero_add, withDensity_apply _ (hs.inter hAm)]
        rw [h1, h2]
        exact h3.trans (h4.le.trans (lintegral_mono_set Set.inter_subset_left))
      have hg_ae : (fun u => Gq.sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u)) ≤ᵐ[lam] ν.rnDeriv lam := by
        filter_upwards [(ae_ball_iff Gq.countable_toSet).mpr hle_ae] with u hu
        exact Finset.sup_le hu
      exact (lintegral_mono_ae hg_ae).trans Measure.lintegral_rnDeriv_le
  -- Now identify `{translateMeasure μ (-g) | g ∈ Gq}` with `{translateMeasure μ (x - q) | x ∈ Tq}`!
  have hset_eq : {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ g ∈ (Gq : Set E), translateMeasure μ (-g) ≤ ν) ∧ ν Set.univ = r} =
      {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ y ∈ ((Tq.image (fun x => x - q) : Finset E) : Set E), translateMeasure μ y ≤ ν) ∧ ν Set.univ = r} := by
    ext r; constructor <;> rintro ⟨ν, hν, rfl⟩ <;> refine ⟨ν, ?_, rfl⟩
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hmem : q - x ∈ (Gq : Set E) := by
        rw [hbij]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
      have heq : -(q - x) = x - q := by abel
      exact heq ▸ hν (q - x) hmem
    · intro g hg
      rw [hbij, Finset.mem_coe, Finset.mem_image] at hg
      obtain ⟨x, hx, rfl⟩ := hg
      have heq : -(q - x) = x - q := by abel
      rw [heq]
      exact hν (x - q) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  rw [← h_enn, hset_eq]
  exact translateEnvelope_image_sub μ Tq q

/-- **Lemma 13.1 (`\label{L-pass}`):** If every finite `F ⊆ C` satisfies
`#(F + S) ≥ b · #F + c · #(F ∩ W)` for Borel `W ⊆ C`, then every Borel probability measure `μ`
with `μ(C) = 1` satisfies `V_μ(S) ≥ b + c · μ(W)`. -/
theorem lemma_L_pass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Finset E} (hSne : S.Nonempty) {C W : Set E}
    (hC : MeasurableSet C) (hW : MeasurableSet W) (hWC : W ⊆ C) (b c : ℝ)
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ C →
      b * (F.card : ℝ) + c * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
        ((F + S).card : ℝ)) :
    ∀ μ : Measure E, IsProbabilityMeasure μ → μ C = 1 →
      b + c * (μ W).toReal ≤ translateEnvelope μ (S : Set E) := by
  intro μ hprob hμC
  -- Prove `b + c * (μ W).toReal ≤ (1 + ε) * translateEnvelope μ S` for every `ε > 0`, then let `ε → 0`
  suffices hε : ∀ ε : ℝ, 0 < ε → b + c * (μ W).toReal ≤ (1 + ε) * translateEnvelope μ (S : Set E) by
    by_contra hlt
    push Not at hlt
    have hVnn : 0 ≤ translateEnvelope μ (S : Set E) := ENNReal.toReal_nonneg
    by_cases hV0 : translateEnvelope μ (S : Set E) = 0
    · have := hε 1 one_pos; linarith
    · have hVpos : 0 < translateEnvelope μ (S : Set E) := lt_of_le_of_ne hVnn (Ne.symm hV0)
      let ε := (b + c * (μ W).toReal - translateEnvelope μ (S : Set E)) / (2 * translateEnvelope μ (S : Set E))
      have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
      have h1 := hε ε hεpos
      have : (1 + ε) * translateEnvelope μ (S : Set E) =
          translateEnvelope μ (S : Set E) + (b + c * (μ W).toReal - translateEnvelope μ (S : Set E)) / 2 := by
        dsimp [ε]; field_simp [hVpos.ne']
      linarith
  intro ε hεpos
  obtain ⟨G, hGne, hGS, _⟩ := exists_folner_box hSne hεpos
  have : ∀ g : E, IsFiniteMeasure (translateMeasure μ g) := fun g => Measure.isFiniteMeasure_map μ _
  let lam : Measure E := ∑ g ∈ G, translateMeasure μ (-g)
  have hlam_apply : ∀ s : Set E, lam s = ∑ g ∈ G, translateMeasure μ (-g) s := fun s => by
    induction G using Finset.induction_on with
    | empty => simp [lam]
    | @insert a G' ha ih => simp [lam, Finset.sum_insert ha]
  have hlam_fin : IsFiniteMeasure lam := ⟨by
    rw [hlam_apply]
    exact ENNReal.sum_lt_top.mpr fun g _ => (Measure.isFiniteMeasure_map μ _).measure_univ_lt_top⟩
  have h_ac : ∀ g ∈ G, translateMeasure μ (-g) ≪ lam := fun g hg =>
    Measure.absolutelyContinuous_of_le (Measure.le_iff'.mpr fun s => by
      rw [hlam_apply]; exact Finset.single_le_sum (f := fun g' => translateMeasure μ (-g') s) (fun _ _ => bot_le) hg)
  let p (g : E) (u : E) : ℝ := ((translateMeasure μ (-g)).rnDeriv lam u).toReal
  have hp_meas : ∀ g, Measurable (p g) := fun g => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp_int : ∀ g ∈ G, Integrable (p g) lam := by
    intro g hg
    have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
    have hle1 : ∀ᵐ u ∂lam, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
      (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
    have hlint : ∫⁻ u, ENNReal.ofReal (p g u) ∂lam < ⊤ := by
      have heq : ∀ᵐ u ∂lam, ENNReal.ofReal (p g u) = (translateMeasure μ (-g)).rnDeriv lam u :=
        hle1.mono fun u hu => ENNReal.ofReal_toReal hu
      rw [lintegral_congr_ae heq]
      have := Measure.setLIntegral_rnDeriv (h_ac g hg) Set.univ
      simp only [Measure.restrict_univ] at this
      rw [this]; exact measure_lt_top _ _
    exact ⟨(hp_meas g).aestronglyMeasurable, by
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hlint
      exact (Real.eNorm_eq_ofReal ENNReal.toReal_nonneg).le⟩
  have hp_integral_eq : ∀ g ∈ G, ∫ u, p g u ∂lam = 1 := by
    intro g hg
    have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
    have h1 := integral_toReal (Measure.measurable_rnDeriv (translateMeasure μ (-g)) lam).aemeasurable
      (Measure.rnDeriv_lt_top (translateMeasure μ (-g)) lam)
    have h2 : ∫⁻ u, (translateMeasure μ (-g)).rnDeriv lam u ∂lam = translateMeasure μ (-g) Set.univ := by
      simpa using Measure.setLIntegral_rnDeriv (h_ac g hg) Set.univ
    have h3 : translateMeasure μ (-g) Set.univ = 1 := by
      rw [translateMeasure, Measure.map_apply (measurable_add_const (-g)) MeasurableSet.univ]
      simp
    rw [show (∫ u, p g u ∂lam) = (∫⁻ u, (translateMeasure μ (-g)).rnDeriv lam u ∂lam).toReal from h1,
      h2, h3, ENNReal.toReal_one]
  have hp_W_eq : ∀ g ∈ G, ∫ u, (if u + g ∈ W then p g u else 0) ∂lam = (μ W).toReal := by
    intro g hg
    have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
    let Sw : Set E := (fun u => u + g) ⁻¹' W
    have hSw : MeasurableSet Sw := hW.preimage (measurable_add_const g)
    have hind : (fun u => if u + g ∈ W then p g u else 0) = Sw.indicator (p g) := by
      ext u; simp [Set.indicator, Sw]
    rw [hind, integral_indicator hSw]
    have h1 := integral_toReal (μ := lam.restrict Sw)
      (Measure.measurable_rnDeriv (translateMeasure μ (-g)) lam).aemeasurable
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top (translateMeasure μ (-g)) lam))
    have h2 : ∫⁻ u in Sw, (translateMeasure μ (-g)).rnDeriv lam u ∂lam = translateMeasure μ (-g) Sw :=
      Measure.setLIntegral_rnDeriv (h_ac g hg) Sw
    have h3 : translateMeasure μ (-g) Sw = μ W := by
      rw [translateMeasure, Measure.map_apply (measurable_add_const (-g)) hSw]
      congr 1; ext t; simp [Sw]
    rw [h1, h2, h3]
  -- Almost everywhere `u`, for all `g ∈ G`, `p g u > 0 → u + g ∈ C` (so `p g u = 0` when `u + g ∉ C`)
  have hp_supp : ∀ᵐ u ∂lam, ∀ g ∈ G, u + g ∉ C → p g u = 0 := by
    refine (ae_ball_iff G.countable_toSet).mpr fun g hg => ?_
    let Sc : Set E := (fun u => u + g) ⁻¹' Cᶜ
    have hSc : MeasurableSet Sc := hC.compl.preimage (measurable_add_const g)
    have h0 : translateMeasure μ (-g) Sc = 0 := by
      rw [translateMeasure, Measure.map_apply (measurable_add_const (-g)) hSc]
      have hpre : (fun t => t + -g) ⁻¹' Sc = Cᶜ := by ext t; simp [Sc]
      rw [hpre, prob_compl_eq_zero_iff hC]
      exact hμC
    have hlint0 : ∫⁻ u in Sc, (translateMeasure μ (-g)).rnDeriv lam u ∂lam = 0 := by
      rw [Measure.setLIntegral_rnDeriv (h_ac g hg) Sc, h0]
    have hae0 : ∀ᵐ u ∂lam.restrict Sc, (translateMeasure μ (-g)).rnDeriv lam u = 0 :=
      (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hlint0
    rw [ae_restrict_iff' hSc] at hae0
    filter_upwards [hae0] with u hu hnotC
    have := hu hnotC
    simp [p, this]
  -- Pointwise a.e. weighted inequality at `u`!
  have hpt_ae : ∀ᵐ u ∂lam,
      b * (∑ g ∈ G, p g u) + c * (∑ g ∈ G, if u + g ∈ W then p g u else 0) ≤
        ∑ q ∈ G + S, ((G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
          (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal := by
    have hfin_ae : ∀ᵐ u ∂lam, ∀ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
      (ae_ball_iff G.countable_toSet).mpr fun g _ => (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
    filter_upwards [hp_supp, hfin_ae] with u hsupp hfinu
    let A : Finset E := (G.filter (fun g => u + g ∈ C)).image (fun g => u + g)
    have hAC : (A : Set E) ⊆ C := by
      intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨g, hg, rfl⟩ := hz; exact (Finset.mem_filter.mp hg).2
    let w : E → ℝ := fun z => p (z - u) u
    have hw_nn : ∀ a ∈ A, 0 ≤ w a := fun _ _ => ENNReal.toReal_nonneg
    have hW_ineq := weighted_L_ineq hfin A hAC w hw_nn
    have hsumG : ∑ a ∈ A, w a = ∑ g ∈ G, p g u := by
      rw [Finset.sum_image (fun g₁ _ g₂ _ h => add_left_cancel h)]
      calc ∑ g ∈ G.filter (fun g => u + g ∈ C), p (u + g - u) u
          = ∑ g ∈ G.filter (fun g => u + g ∈ C), p g u :=
            Finset.sum_congr rfl fun g _ => by rw [add_sub_cancel_left]
        _ = ∑ g ∈ G, p g u := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot => ?_
            have : u + g ∉ C := fun hc => hnot (Finset.mem_filter.mpr ⟨hg, hc⟩)
            exact hsupp g hg this
    have hsumW : ∑ a ∈ A.filter (fun t => t ∈ W), w a = ∑ g ∈ G, if u + g ∈ W then p g u else 0 := by
      have hfilt : A.filter (fun t => t ∈ W) = (G.filter (fun g => u + g ∈ W)).image (fun g => u + g) := by
        ext z; simp only [A, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨g, ⟨hg, _⟩, rfl⟩, hW'⟩; exact ⟨g, ⟨hg, hW'⟩, rfl⟩
        · rintro ⟨g, ⟨hg, hW'⟩, rfl⟩; exact ⟨⟨g, ⟨hg, hWC hW'⟩, rfl⟩, hW'⟩
      rw [hfilt, Finset.sum_image (fun g₁ _ g₂ _ h => add_left_cancel h)]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun g _ => by dsimp only [w]; rw [add_sub_cancel_left]
    rw [hsumG, hsumW] at hW_ineq
    refine hW_ineq.trans ?_
    -- Bound RHS `∑ z ∈ A + S, sup w ≤ ∑ q ∈ G + S, (sup rnDeriv).toReal`
    have hsub_AS : A + S ⊆ (G + S).image (fun q => u + q) := by
      intro z hz
      obtain ⟨a, ha, x, hx, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨g + x, Finset.mem_add.mpr ⟨g, (Finset.mem_filter.mp hg).1, x, hx, rfl⟩, by abel⟩
    have hnn_rhs : ∀ z ∈ (G + S).image (fun q => u + q),
        0 ≤ ((G.filter (fun g => ∃ x ∈ S, g + x = z - u)).sup
          (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal := fun _ _ => ENNReal.toReal_nonneg
    calc ∑ z ∈ A + S, (if hz : (A.filter (fun a => ∃ x ∈ S, a + x = z)).Nonempty then
            (A.filter (fun a => ∃ x ∈ S, a + x = z)).sup' hz w else 0)
        ≤ ∑ z ∈ A + S, ((G.filter (fun g => ∃ x ∈ S, g + x = z - u)).sup
            (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal := by
          refine Finset.sum_le_sum fun z hz => ?_
          split_ifs with hne
          · refine Finset.sup'_le hne _ fun a ha => ?_
            obtain ⟨haA, x, hx, hax⟩ := Finset.mem_filter.mp ha
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp haA
            have hgG : g ∈ G := (Finset.mem_filter.mp hg).1
            have hg_mem : g ∈ G.filter (fun g' => ∃ x' ∈ S, g' + x' = u + g + x - u) :=
              Finset.mem_filter.mpr ⟨hgG, x, hx, by abel⟩
            have hsup_lt : (G.filter (fun g' => ∃ x' ∈ S, g' + x' = z - u)).sup
                (fun g' => (translateMeasure μ (-g')).rnDeriv lam u) ≠ ⊤ := by
              rw [← lt_top_iff_ne_top, Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)]
              intro g' hg'; exact lt_top_iff_ne_top.mpr (hfinu g' (Finset.mem_filter.mp hg').1)
            have hle_enn : (translateMeasure μ (-g)).rnDeriv lam u ≤
                (G.filter (fun g' => ∃ x' ∈ S, g' + x' = z - u)).sup
                  (fun g' => (translateMeasure μ (-g')).rnDeriv lam u) :=
              Finset.le_sup (f := fun g' => (translateMeasure μ (-g')).rnDeriv lam u) (hax ▸ hg_mem)
            have : w (u + g) = ((translateMeasure μ (-g)).rnDeriv lam u).toReal := by
              simp [w, p]
            rw [this]
            exact ENNReal.toReal_mono hsup_lt hle_enn
          · exact ENNReal.toReal_nonneg
      _ ≤ ∑ z ∈ (G + S).image (fun q => u + q), ((G.filter (fun g => ∃ x ∈ S, g + x = z - u)).sup
            (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_AS fun z hz _ => hnn_rhs z hz
      _ = ∑ q ∈ G + S, ((G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
            (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal := by
          rw [Finset.sum_image (fun q₁ _ q₂ _ h => add_left_cancel h)]
          exact Finset.sum_congr rfl fun q _ => by rw [add_sub_cancel_left]
  -- Helper for measurability of finite sup of `rnDeriv`
  have hsup_meas_any : ∀ Fq : Finset E, Measurable (fun u =>
      Fq.sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u)) := by
    intro Fq
    induction Fq using Finset.induction_on with
    | empty => simp [Finset.sup_empty]
    | @insert a F' ha ih =>
      have : (fun u => (insert a F').sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u)) =
          fun u => (translateMeasure μ (-a)).rnDeriv lam u ⊔
            F'.sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u) := by
        ext u; simp [Finset.sup_insert]
      rw [this]; exact (Measure.measurable_rnDeriv _ _).sup ih
  -- Integrate `hpt_ae` with respect to `lam`!
  have hRHS_int : ∀ q ∈ G + S, Integrable (fun u => ((G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
      (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal) lam := by
    intro q _
    have hmeas := hsup_meas_any (G.filter (fun g => ∃ x ∈ S, g + x = q))
    have hbound : ∀ᵐ u ∂lam, ‖((G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
        (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal‖ ≤ ∑ g ∈ G, p g u := by
      have hfin_ae : ∀ᵐ u ∂lam, ∀ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
        (ae_ball_iff G.countable_toSet).mpr fun g _ => (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
      filter_upwards [hfin_ae] with u hu
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hsumtop : ∑ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
        ne_of_lt (ENNReal.sum_lt_top.mpr fun g hg => lt_top_iff_ne_top.mpr (hu g hg))
      have hle : (G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
          (fun g => (translateMeasure μ (-g)).rnDeriv lam u) ≤
          ∑ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u :=
        Finset.sup_le fun g hg =>
          Finset.single_le_sum (f := fun g' => (translateMeasure μ (-g')).rnDeriv lam u)
            (fun _ _ => bot_le) (Finset.mem_filter.mp hg).1
      calc _ ≤ (∑ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u).toReal :=
            ENNReal.toReal_mono hsumtop hle
        _ = ∑ g ∈ G, p g u := ENNReal.toReal_sum fun g hg => hu g hg
    exact (integrable_finset_sum' G hp_int).mono' hmeas.ennreal_toReal.aestronglyMeasurable hbound
  have hLHS_int1 : Integrable (fun u => ∑ g ∈ G, p g u) lam := integrable_finset_sum' G hp_int
  have hLHS_int2_term : ∀ g ∈ G, Integrable (fun u => if u + g ∈ W then p g u else 0) lam := by
    intro g hg
    let Sw : Set E := (fun u => u + g) ⁻¹' W
    have hSw : MeasurableSet Sw := hW.preimage (continuous_id.add continuous_const).measurable
    have : (fun u => if u + g ∈ W then p g u else 0) = Sw.indicator (p g) := by
      ext u; simp [Set.indicator, Sw]
    rw [this]; exact (hp_int g hg).indicator hSw
  have hLHS_int2 : Integrable (fun u => ∑ g ∈ G, if u + g ∈ W then p g u else 0) lam :=
    integrable_finset_sum' G hLHS_int2_term
  have hint_le := integral_mono_ae ((hLHS_int1.const_mul b).add (hLHS_int2.const_mul c))
    (integrable_finset_sum' (G + S) hRHS_int) hpt_ae
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add (hLHS_int1.const_mul b) (hLHS_int2.const_mul c),
    integral_const_mul, integral_const_mul,
    integral_finset_sum' G hp_int,
    integral_finset_sum' G hLHS_int2_term,
    integral_finset_sum' (G + S) hRHS_int] at hint_le
  rw [Finset.sum_congr rfl hp_integral_eq, Finset.sum_congr rfl hp_W_eq] at hint_le
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hint_le
  have hRHS_bound : ∑ q ∈ G + S, ∫ u, ((G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
      (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal ∂lam ≤
      ((G + S).card : ℝ) * translateEnvelope μ (S : Set E) := by
    calc ∑ q ∈ G + S, ∫ u, ((G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
          (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal ∂lam
        ≤ ∑ _q ∈ G + S, translateEnvelope μ (S : Set E) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hfin_q : ∀ᵐ u ∂lam, (G.filter (fun g => ∃ x ∈ S, g + x = q)).sup
              (fun g => (translateMeasure μ (-g)).rnDeriv lam u) ≠ ⊤ := by
            have hfin_all : ∀ᵐ u ∂lam, ∀ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
              (ae_ball_iff G.countable_toSet).mpr fun g _ => by
                have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
                exact (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
            filter_upwards [hfin_all] with u hu
            rw [← lt_top_iff_ne_top, Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)]
            intro g hg; exact lt_top_iff_ne_top.mpr (hu g (Finset.mem_filter.mp hg).1)
          have hmeas_q := hsup_meas_any (G.filter (fun g => ∃ x ∈ S, g + x = q))
          rw [integral_toReal hmeas_q.aemeasurable (hfin_q.mono fun _ h => lt_top_iff_ne_top.mpr h)]
          rw [integral_sup_shifted_rnDeriv μ G S q]
          exact translateEnvelope_mono μ (Finset.coe_subset.mpr (Finset.filter_subset _ _)) S.finite_toSet
      _ = ((G + S).card : ℝ) * translateEnvelope μ (S : Set E) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hGne)
  have hcomb : (G.card : ℝ) * (b + c * (μ W).toReal) ≤
      ((G + S).card : ℝ) * translateEnvelope μ (S : Set E) := by
    have := hint_le.trans hRHS_bound; linarith
  have hcomb2 : (G.card : ℝ) * (b + c * (μ W).toReal) ≤
      ((1 + ε) * (G.card : ℝ)) * translateEnvelope μ (S : Set E) :=
    hcomb.trans (mul_le_mul_of_nonneg_right hGS ENNReal.toReal_nonneg)
  nlinarith

/-- **Lemma 17.3 (`\label{N-pass}`):** Difference transfer from finite sets to interior
Borel probability measures: if `#(F + Y) - #(F + Q) ≥ b · #F` for all finite `F ⊆ U`
(with `Q ⊆ Y`, `Y` nonempty, `U` Borel), then `V_μ(Y) - V_μ(Q) ≥ b` for all `μ(U) = 1`. -/
theorem lemma_N_pass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Y Q : Finset E} (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    {U : Set E} (hU : MeasurableSet U) (b : ℝ)
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ U →
      b * (F.card : ℝ) ≤ ((F + Y).card : ℝ) - ((F + Q).card : ℝ)) :
    ∀ μ : Measure E, IsProbabilityMeasure μ → μ U = 1 →
      translateEnvelope μ (Q : Set E) + b ≤ translateEnvelope μ (Y : Set E) := by
  intro μ hprob hμU
  by_cases hQemp : Q = ∅
  · subst hQemp
    simp only [Finset.coe_empty, translateEnvelope_empty, zero_add]
    have hL := lemma_L_pass hYne hU MeasurableSet.empty (Set.empty_subset U) b 0 (fun F hF => by
      have h1 := hfin F hF
      have hFQ0 : (F + (∅ : Finset E)).card = 0 := by simp
      rw [hFQ0, Nat.cast_zero, sub_zero] at h1
      linarith) μ hprob hμU
    simpa using hL
  have hQne : Q.Nonempty := Finset.ne_empty_iff_nonempty.mp hQemp
  suffices hε : ∀ ε : ℝ, 0 < ε →
      (1 + ε)⁻¹ * translateEnvelope μ (Q : Set E) + b ≤ (1 + ε) * translateEnvelope μ (Y : Set E) by
    by_contra hlt
    push Not at hlt
    have hVQ_nn : 0 ≤ translateEnvelope μ (Q : Set E) := ENNReal.toReal_nonneg
    have hVY_nn : 0 ≤ translateEnvelope μ (Y : Set E) := ENNReal.toReal_nonneg
    have htend : Tendsto (fun n : ℕ =>
        (1 + (1 / ((n : ℝ) + 1)))⁻¹ * translateEnvelope μ (Q : Set E) + b) atTop
        (nhds (translateEnvelope μ (Q : Set E) + b)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => (1 + (1 : ℝ) / ((n : ℝ) + 1))⁻¹) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).add h0).inv₀ (by norm_num)
      simpa using (h1.mul_const (translateEnvelope μ (Q : Set E))).add tendsto_const_nhds
    have htendR : Tendsto (fun n : ℕ =>
        (1 + (1 / ((n : ℝ) + 1))) * translateEnvelope μ (Y : Set E)) atTop
        (nhds (translateEnvelope μ (Y : Set E))) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).add h0).mul_const (translateEnvelope μ (Y : Set E))
    have hle := le_of_tendsto_of_tendsto htend htendR (Filter.Eventually.of_forall fun n =>
      hε (1 / ((n : ℝ) + 1)) (by positivity))
    linarith
  intro ε hεpos
  obtain ⟨G, hGne, hGY, hQbox⟩ := exists_folner_box hYne hεpos
  obtain ⟨I, hI_mem, hI_card⟩ := hQbox Q hQY hQne
  have : ∀ g : E, IsFiniteMeasure (translateMeasure μ g) := fun g => Measure.isFiniteMeasure_map μ _
  let lam : Measure E := ∑ g ∈ G, translateMeasure μ (-g)
  have hlam_apply : ∀ s : Set E, lam s = ∑ g ∈ G, translateMeasure μ (-g) s := fun s => by
    induction G using Finset.induction_on with
    | empty => simp [lam]
    | @insert a G' ha ih => simp [lam, Finset.sum_insert ha]
  have hlam_fin : IsFiniteMeasure lam := ⟨by
    rw [hlam_apply]
    exact ENNReal.sum_lt_top.mpr fun g _ => (Measure.isFiniteMeasure_map μ _).measure_univ_lt_top⟩
  have h_ac : ∀ g ∈ G, translateMeasure μ (-g) ≪ lam := fun g hg =>
    Measure.absolutelyContinuous_of_le (Measure.le_iff'.mpr fun s => by
      rw [hlam_apply]; exact Finset.single_le_sum (f := fun g' => translateMeasure μ (-g') s) (fun _ _ => bot_le) hg)
  let p (g : E) (u : E) : ℝ := ((translateMeasure μ (-g)).rnDeriv lam u).toReal
  have hp_meas : ∀ g, Measurable (p g) := fun g => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp_int : ∀ g ∈ G, Integrable (p g) lam := by
    intro g hg
    have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
    have hle1 : ∀ᵐ u ∂lam, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
      (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
    have hlint : ∫⁻ u, ENNReal.ofReal (p g u) ∂lam < ⊤ := by
      rw [lintegral_congr_ae (hle1.mono fun u hu => ENNReal.ofReal_toReal hu)]
      have := Measure.setLIntegral_rnDeriv (h_ac g hg) Set.univ
      simp only [Measure.restrict_univ] at this
      rw [this]; exact measure_lt_top _ _
    exact ⟨(hp_meas g).aestronglyMeasurable, by
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hlint
      exact (Real.eNorm_eq_ofReal ENNReal.toReal_nonneg).le⟩
  have hp_integral_eq : ∀ g ∈ G, ∫ u, p g u ∂lam = 1 := by
    intro g hg
    have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
    have h1 := integral_toReal (Measure.measurable_rnDeriv (translateMeasure μ (-g)) lam).aemeasurable
      (Measure.rnDeriv_lt_top (translateMeasure μ (-g)) lam)
    have h2 : ∫⁻ u, (translateMeasure μ (-g)).rnDeriv lam u ∂lam = translateMeasure μ (-g) Set.univ := by
      simpa using Measure.setLIntegral_rnDeriv (h_ac g hg) Set.univ
    have h3 : translateMeasure μ (-g) Set.univ = 1 := by
      rw [translateMeasure, Measure.map_apply (measurable_add_const (-g)) MeasurableSet.univ]
      simp
    rw [show (∫ u, p g u ∂lam) = (∫⁻ u, (translateMeasure μ (-g)).rnDeriv lam u ∂lam).toReal from h1,
      h2, h3, ENNReal.toReal_one]
  have hp_supp : ∀ᵐ u ∂lam, ∀ g ∈ G, u + g ∉ U → p g u = 0 := by
    refine (ae_ball_iff G.countable_toSet).mpr fun g hg => ?_
    let Sc : Set E := (fun u => u + g) ⁻¹' Uᶜ
    have hSc : MeasurableSet Sc := hU.compl.preimage (measurable_add_const g)
    have h0 : translateMeasure μ (-g) Sc = 0 := by
      rw [translateMeasure, Measure.map_apply (measurable_add_const (-g)) hSc]
      have hpre : (fun t => t + -g) ⁻¹' Sc = Uᶜ := by ext t; simp [Sc]
      rw [hpre, prob_compl_eq_zero_iff hU]
      exact hμU
    have hlint0 : ∫⁻ u in Sc, (translateMeasure μ (-g)).rnDeriv lam u ∂lam = 0 := by
      rw [Measure.setLIntegral_rnDeriv (h_ac g hg) Sc, h0]
    have hae0 : ∀ᵐ u ∂lam.restrict Sc, (translateMeasure μ (-g)).rnDeriv lam u = 0 :=
      (lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).mp hlint0
    rw [ae_restrict_iff' hSc] at hae0
    filter_upwards [hae0] with u hu hnotU
    simp [p, hu hnotU]
  have hsup_meas_any : ∀ Fq : Finset E, Measurable (fun u =>
      Fq.sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u)) := by
    intro Fq
    induction Fq using Finset.induction_on with
    | empty => simp [Finset.sup_empty]
    | @insert a F' ha ih =>
      have : (fun u => (insert a F').sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u)) =
          fun u => (translateMeasure μ (-a)).rnDeriv lam u ⊔
            F'.sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u) := by
        ext u; simp [Finset.sup_insert]
      rw [this]; exact (Measure.measurable_rnDeriv _ _).sup ih
  have hsup_meas : ∀ (T : Finset E) (q : E), Measurable (fun u =>
      (G.filter (fun g => ∃ x ∈ T, g + x = q)).sup (fun g => (translateMeasure μ (-g)).rnDeriv lam u)) :=
    fun T q => hsup_meas_any (G.filter (fun g => ∃ x ∈ T, g + x = q))
  have hsup_int : ∀ (T : Finset E) (q : E), Integrable (fun u =>
      ((G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
        (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal) lam := by
    intro T q
    have hfin_ae : ∀ᵐ u ∂lam, ∀ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
      (ae_ball_iff G.countable_toSet).mpr fun g _ => (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
    refine (integrable_finset_sum' G hp_int).mono' (hsup_meas T q).ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hfin_ae] with u hu
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hsumtop : ∑ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
      ne_of_lt (ENNReal.sum_lt_top.mpr fun g hg => lt_top_iff_ne_top.mpr (hu g hg))
    have hle : (G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
        (fun g => (translateMeasure μ (-g)).rnDeriv lam u) ≤
        ∑ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u :=
      Finset.sup_le fun g hg =>
        Finset.single_le_sum (f := fun g' => (translateMeasure μ (-g')).rnDeriv lam u)
          (fun _ _ => bot_le) (Finset.mem_filter.mp hg).1
    exact (ENNReal.toReal_mono hsumtop hle).trans_eq (ENNReal.toReal_sum fun g hg => hu g hg)
  have hI_sub_GQ : I ⊆ G + Q := by
    intro q hqI
    obtain ⟨x₀, hx₀⟩ := hQne
    exact Finset.mem_add.mpr ⟨q - x₀, hI_mem q hqI x₀ hx₀, x₀, hx₀, by abel⟩
  -- Pointwise a.e. weighted difference inequality!
  have hpt_ae : ∀ᵐ u ∂lam,
      b * (∑ g ∈ G, p g u) ≤
        (∑ q ∈ G + Y, ((G.filter (fun g => ∃ x ∈ Y, g + x = q)).sup
          (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal) -
        (∑ q ∈ I, ((G.filter (fun g => ∃ x ∈ Q, g + x = q)).sup
          (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal) := by
    have hfin_ae : ∀ᵐ u ∂lam, ∀ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u ≠ ⊤ :=
      (ae_ball_iff G.countable_toSet).mpr fun g _ => (Measure.rnDeriv_lt_top _ _).mono fun _ h => h.ne
    filter_upwards [hp_supp, hfin_ae] with u hsupp hfinu
    let A : Finset E := (G.filter (fun g => u + g ∈ U)).image (fun g => u + g)
    have hAU : (A : Set E) ⊆ U := by
      intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨g, hg, rfl⟩ := hz; exact (Finset.mem_filter.mp hg).2
    let w : E → ℝ := fun z => p (z - u) u
    have hw_nn : ∀ a ∈ A, 0 ≤ w a := fun _ _ => ENNReal.toReal_nonneg
    have hW_ineq := weighted_N_ineq hQY hfin A hAU w hw_nn
    have hsumG : ∑ a ∈ A, w a = ∑ g ∈ G, p g u := by
      rw [Finset.sum_image (fun g₁ _ g₂ _ h => add_left_cancel h)]
      calc ∑ g ∈ G.filter (fun g => u + g ∈ U), p (u + g - u) u
          = ∑ g ∈ G.filter (fun g => u + g ∈ U), p g u :=
            Finset.sum_congr rfl fun g _ => by rw [add_sub_cancel_left]
        _ = ∑ g ∈ G, p g u := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hnot => ?_
            exact hsupp g hg (fun hc => hnot (Finset.mem_filter.mpr ⟨hg, hc⟩))
    -- Exact equality for BOTH `T = Y` and `T = Q`:
    -- `∑ z ∈ A + T, sup_{a ∈ A, a + x = z} w a = ∑ q ∈ G + T, (sup_{g ∈ G, g + x = q} rnDeriv).toReal`!
    have hsum_eq : ∀ T : Finset E,
        (∑ z ∈ A + T, (if hz : (A.filter (fun a => ∃ x ∈ T, a + x = z)).Nonempty then
            (A.filter (fun a => ∃ x ∈ T, a + x = z)).sup' hz w else 0)) =
        ∑ q ∈ G + T, ((G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
            (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal := by
      intro T
      have hsub_AT : A + T ⊆ (G + T).image (fun q => u + q) := by
        intro z hz
        obtain ⟨a, ha, x, hx, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_image.mpr ⟨g + x, Finset.mem_add.mpr ⟨g, (Finset.mem_filter.mp hg).1, x, hx, rfl⟩, by abel⟩
      have hterm : ∀ q ∈ G + T,
          (if u + q ∈ A + T then
            (if hz : (A.filter (fun a => ∃ x ∈ T, a + x = u + q)).Nonempty then
              (A.filter (fun a => ∃ x ∈ T, a + x = u + q)).sup' hz w else 0)
           else 0) =
          ((G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
            (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal := by
        intro q hq
        have hsup_lt : (G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
            (fun g => (translateMeasure μ (-g)).rnDeriv lam u) ≠ ⊤ := by
          rw [← lt_top_iff_ne_top, Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)]
          intro g hg; exact lt_top_iff_ne_top.mpr (hfinu g (Finset.mem_filter.mp hg).1)
        by_cases hmem : u + q ∈ A + T
        · have hne : (A.filter (fun a => ∃ x ∈ T, a + x = u + q)).Nonempty := by
            obtain ⟨a, ha, x, hx, hax⟩ := Finset.mem_add.mp hmem
            exact ⟨a, Finset.mem_filter.mpr ⟨ha, x, hx, hax⟩⟩
          simp only [hmem, ↓reduceIte, hne, ↓reduceDIte]
          apply le_antisymm
          · refine Finset.sup'_le hne w fun a ha => ?_
            obtain ⟨haA, x, hx, hax⟩ := Finset.mem_filter.mp ha
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp haA
            have hgq : g ∈ G.filter (fun g' => ∃ x' ∈ T, g' + x' = q) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, x, hx, add_left_cancel (by rw [← add_assoc]; exact hax)⟩
            have : w (u + g) = ((translateMeasure μ (-g)).rnDeriv lam u).toReal := by simp [w, p]
            rw [this]
            exact ENNReal.toReal_mono hsup_lt (Finset.le_sup (f := fun g' => (translateMeasure μ (-g')).rnDeriv lam u) hgq)
          · have hGq_ne : (G.filter (fun g => ∃ x ∈ T, g + x = q)).Nonempty := by
              obtain ⟨g, hg, x, hx, hgx⟩ := Finset.mem_add.mp hq
              exact ⟨g, Finset.mem_filter.mpr ⟨hg, x, hx, hgx⟩⟩
            have hle_enn : (G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
                (fun g => (translateMeasure μ (-g)).rnDeriv lam u) ≤
                ENNReal.ofReal ((A.filter (fun a => ∃ x ∈ T, a + x = u + q)).sup' hne w) := by
              refine Finset.sup_le fun g hg => ?_
              obtain ⟨hgG, x, hx, hgx⟩ := Finset.mem_filter.mp hg
              by_cases hgU : u + g ∈ U
              · have ha_mem : u + g ∈ A.filter (fun a => ∃ x' ∈ T, a + x' = u + q) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgG, hgU⟩, rfl⟩,
                    x, hx, by rw [add_assoc, hgx]⟩
                have hle_w : p g u ≤ (A.filter (fun a => ∃ x' ∈ T, a + x' = u + q)).sup' hne w := by
                  have : p g u = w (u + g) := by simp [w]
                  rw [this]; exact Finset.le_sup' w ha_mem
                rw [← ENNReal.ofReal_toReal (hfinu g hgG)]
                exact ENNReal.ofReal_le_ofReal hle_w
              · have hp0 : p g u = 0 := hsupp g hgG hgU
                have hr0 : (translateMeasure μ (-g)).rnDeriv lam u = 0 := by
                  have := (ENNReal.toReal_eq_zero_iff _).mp hp0
                  exact this.resolve_right (hfinu g hgG)
                rw [hr0]; exact bot_le
            have hnn_sup : 0 ≤ (A.filter (fun a => ∃ x ∈ T, a + x = u + q)).sup' hne w := by
              obtain ⟨a, ha⟩ := hne
              exact (hw_nn a (Finset.mem_filter.mp ha).1).trans (Finset.le_sup' w ha)
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
            rwa [ENNReal.toReal_ofReal hnn_sup] at this
        · simp only [hmem, ↓reduceIte]
          symm
          have h0 : (G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
              (fun g => (translateMeasure μ (-g)).rnDeriv lam u) = 0 := by
            rw [← nonpos_iff_eq_zero]
            refine Finset.sup_le fun g hg => ?_
            obtain ⟨hgG, x, hx, hgx⟩ := Finset.mem_filter.mp hg
            have hnotU : u + g ∉ U := fun hgU => hmem (Finset.mem_add.mpr
              ⟨u + g, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgG, hgU⟩, rfl⟩,
               x, hx, by rw [add_assoc, hgx]⟩)
            have hp0 : p g u = 0 := hsupp g hgG hnotU
            have hr0 : (translateMeasure μ (-g)).rnDeriv lam u = 0 :=
              ((ENNReal.toReal_eq_zero_iff _).mp hp0).resolve_right (hfinu g hgG)
            rw [hr0]
          rw [h0, ENNReal.toReal_zero]
      calc ∑ z ∈ A + T, (if hz : (A.filter (fun a => ∃ x ∈ T, a + x = z)).Nonempty then
              (A.filter (fun a => ∃ x ∈ T, a + x = z)).sup' hz w else 0)
          = ∑ z ∈ (G + T).image (fun q => u + q), (if z ∈ A + T then
              (if hz : (A.filter (fun a => ∃ x ∈ T, a + x = z)).Nonempty then
                (A.filter (fun a => ∃ x ∈ T, a + x = z)).sup' hz w else 0) else 0) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_AT]
        _ = ∑ q ∈ G + T, (if u + q ∈ A + T then
              (if hz : (A.filter (fun a => ∃ x ∈ T, a + x = u + q)).Nonempty then
                (A.filter (fun a => ∃ x ∈ T, a + x = u + q)).sup' hz w else 0) else 0) :=
            Finset.sum_image (fun q₁ _ q₂ _ h => add_left_cancel h)
        _ = ∑ q ∈ G + T, ((G.filter (fun g => ∃ x ∈ T, g + x = q)).sup
              (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal :=
            Finset.sum_congr rfl hterm
    rw [hsumG, hsum_eq Y, hsum_eq Q] at hW_ineq
    have hI_le : ∑ q ∈ I, ((G.filter (fun g => ∃ x ∈ Q, g + x = q)).sup
        (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal ≤
        ∑ q ∈ G + Q, ((G.filter (fun g => ∃ x ∈ Q, g + x = q)).sup
          (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub_GQ fun _ _ _ => ENNReal.toReal_nonneg
    linarith
  have hint_le := integral_mono_ae ((integrable_finset_sum' G hp_int).const_mul b)
    ((integrable_finset_sum' (G + Y) (fun q _ => hsup_int Y q)).sub
      (integrable_finset_sum' I (fun q _ => hsup_int Q q))) hpt_ae
  dsimp only [Pi.sub_apply] at hint_le
  rw [integral_const_mul, integral_finset_sum' G hp_int, Finset.sum_congr rfl hp_integral_eq,
    Finset.sum_const, nsmul_eq_mul, mul_one,
    integral_sub (integrable_finset_sum' (G + Y) (fun q _ => hsup_int Y q))
      (integrable_finset_sum' I (fun q _ => hsup_int Q q)),
    integral_finset_sum' (G + Y) (fun q _ => hsup_int Y q),
    integral_finset_sum' I (fun q _ => hsup_int Q q)] at hint_le
  have hY_bound : ∑ q ∈ G + Y, ∫ u, ((G.filter (fun g => ∃ x ∈ Y, g + x = q)).sup
      (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal ∂lam ≤
      ((G + Y).card : ℝ) * translateEnvelope μ (Y : Set E) := by
    calc _ ≤ ∑ _q ∈ G + Y, translateEnvelope μ (Y : Set E) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hfin_q : ∀ᵐ u ∂lam, (G.filter (fun g => ∃ x ∈ Y, g + x = q)).sup
              (fun g => (translateMeasure μ (-g)).rnDeriv lam u) < ⊤ := by
            have hfin_all : ∀ᵐ u ∂lam, ∀ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u < ⊤ :=
              (ae_ball_iff G.countable_toSet).mpr fun g _ => by
                have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
                exact Measure.rnDeriv_lt_top _ _
            filter_upwards [hfin_all] with u hu
            exact (Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).mpr fun g hg => hu g (Finset.mem_filter.mp hg).1
          rw [integral_toReal (hsup_meas Y q).aemeasurable hfin_q, integral_sup_shifted_rnDeriv μ G Y q]
          exact translateEnvelope_mono μ (Finset.coe_subset.mpr (Finset.filter_subset _ _)) Y.finite_toSet
      _ = ((G + Y).card : ℝ) * translateEnvelope μ (Y : Set E) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQ_eq : ∑ q ∈ I, ∫ u, ((G.filter (fun g => ∃ x ∈ Q, g + x = q)).sup
      (fun g => (translateMeasure μ (-g)).rnDeriv lam u)).toReal ∂lam =
      (I.card : ℝ) * translateEnvelope μ (Q : Set E) := by
    calc _ = ∑ _q ∈ I, translateEnvelope μ (Q : Set E) := by
          refine Finset.sum_congr rfl fun q hqI => ?_
          have hfin_q : ∀ᵐ u ∂lam, (G.filter (fun g => ∃ x ∈ Q, g + x = q)).sup
              (fun g => (translateMeasure μ (-g)).rnDeriv lam u) < ⊤ := by
            have hfin_all : ∀ᵐ u ∂lam, ∀ g ∈ G, (translateMeasure μ (-g)).rnDeriv lam u < ⊤ :=
              (ae_ball_iff G.countable_toSet).mpr fun g _ => by
                have : IsFiniteMeasure (translateMeasure μ (-g)) := Measure.isFiniteMeasure_map μ _
                exact Measure.rnDeriv_lt_top _ _
            filter_upwards [hfin_all] with u hu
            exact (Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).mpr fun g hg => hu g (Finset.mem_filter.mp hg).1
          rw [integral_toReal (hsup_meas Q q).aemeasurable hfin_q, integral_sup_shifted_rnDeriv μ G Q q]
          have hfilt : Q.filter (fun x => q - x ∈ G) = Q :=
            Finset.filter_eq_self.mpr fun x hx => hI_mem q hqI x hx
          rw [hfilt]
      _ = (I.card : ℝ) * translateEnvelope μ (Q : Set E) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hQ_eq] at hint_le
  have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hGne)
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have hI_ge : (1 + ε)⁻¹ * (G.card : ℝ) ≤ (I.card : ℝ) := by
    rw [inv_mul_le_iff₀ h1e_pos]; exact hI_card
  have h1 : (I.card : ℝ) * translateEnvelope μ (Q : Set E) + b * (G.card : ℝ) ≤
      ((G + Y).card : ℝ) * translateEnvelope μ (Y : Set E) := by linarith
  have h2 : ((1 + ε)⁻¹ * (G.card : ℝ)) * translateEnvelope μ (Q : Set E) ≤
      (I.card : ℝ) * translateEnvelope μ (Q : Set E) :=
    mul_le_mul_of_nonneg_right hI_ge ENNReal.toReal_nonneg
  have h3 : ((G + Y).card : ℝ) * translateEnvelope μ (Y : Set E) ≤
      ((1 + ε) * (G.card : ℝ)) * translateEnvelope μ (Y : Set E) :=
    mul_le_mul_of_nonneg_right hGY ENNReal.toReal_nonneg
  nlinarith

/-- **Lemma 17.4 (`\label{N-threshold}`):** Passing a face gain on the maximizers `T` of a
linear functional `ℓ` on `Y` to a uniform improvement `V_μ(Y) - V_μ(Q) ≥ k + γ`. -/
theorem lemma_N_threshold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K)
    {Y Q : Finset E} (hQY : Q ⊆ Y) (hYne : Y.Nonempty)
    (k : ℝ) (_hk : 0 ≤ k)
    (hbase : ∀ G : Finset E, (G : Set E) ⊆ interior K →
      k * (G.card : ℝ) ≤ (((G + Y).filter (fun z => z ∉ interior K + (Q : Set E))).card : ℝ))
    (ℓ : E →ₗ[ℝ] ℝ) (T : Finset E) (hTne : T.Nonempty)
    (hT : ∀ y ∈ Y, y ∈ T ↔ ∀ z ∈ Y, ℓ z ≤ ℓ y) (hTY : T ⊆ Y)
    (δ : ℝ) (hδ : 0 < δ)
    (hface : ∀ G : Finset E, (G : Set E) ⊆ interior K →
      (k + δ) * (G.card : ℝ) ≤ ((G + T).card : ℝ) - ((G + (T ∩ Q)).card : ℝ)) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior K) = 1 →
        translateEnvelope μ (Q : Set E) + (k + γ) ≤ translateEnvelope μ (Y : Set E) := by
  by_cases hQT : Q ⊆ T
  · refine ⟨δ, hδ, ?_⟩
    have hTQ : T ∩ Q = Q := Finset.inter_eq_right.mpr hQT
    refine lemma_N_pass hQY hYne isOpen_interior.measurableSet (k + δ) fun G hG => ?_
    have h1 := hface G hG
    rw [hTQ] at h1
    have hsub : G + T ⊆ G + Y := Finset.add_subset_add Finset.Subset.rfl hTY
    have hle : ((G + T).card : ℝ) ≤ ((G + Y).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  · -- `Q \ T` is nonempty
    have hQdiff_ne : (Q \ T).Nonempty := Finset.sdiff_nonempty.mpr hQT
    let q : ℝ := ((Q \ T).card : ℝ)
    have hq_pos : 0 < q := Nat.cast_pos.mpr (Finset.card_pos.mpr hQdiff_ne)
    obtain ⟨t₀, ht₀⟩ := hTne
    let bval : ℝ := ℓ t₀
    have hb_eq : ∀ t ∈ T, ℓ t = bval := fun t ht =>
      le_antisymm ((hT t₀ (hTY ht₀)).mp ht₀ t (hTY ht)) ((hT t (hTY ht)).mp ht t₀ (hTY ht₀))
    have hb_ge : ∀ y ∈ Y, ℓ y ≤ bval := fun y hy => (hT t₀ (hTY ht₀)).mp ht₀ y hy
    let maxQT : ℝ := (Q \ T).sup' hQdiff_ne ℓ
    have hη_pos : 0 < bval - maxQT := by
      obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup' hQdiff_ne ℓ
      dsimp only [maxQT]
      rw [hreq]
      obtain ⟨hrQ, hrnT⟩ := Finset.mem_sdiff.mp hr
      have hrY : r ∈ Y := hQY hrQ
      have hle := hb_ge r hrY
      have hne : ℓ r ≠ bval := by
        intro heq
        apply hrnT
        exact (hT r hrY).mpr fun z hz => heq.symm ▸ hb_ge z hz
      linarith [lt_of_le_of_ne hle hne]
    let η : ℝ := bval - maxQT
    have hℓ_cont : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    obtain ⟨x_min, _, hmin⟩ := hK.2.1.exists_isMinOn hK.nonempty hℓ_cont.continuousOn
    obtain ⟨x_max, _, hmax⟩ := hK.2.1.exists_isMaxOn hK.nonempty hℓ_cont.continuousOn
    let mK : ℝ := ℓ x_min
    let MK : ℝ := ℓ x_max
    let D : ℕ := 1 + Nat.floor ((MK - mK) / η)
    have hD_pos : 1 ≤ D := by omega
    have hD_gt : MK < mK + (D : ℝ) * η := by
      have h1 : (MK - mK) / η < (D : ℝ) := by
        dsimp [D]; push_cast
        have := Nat.lt_floor_add_one ((MK - mK) / η)
        linarith
      have := (div_lt_iff₀ hη_pos).mp h1
      linarith
    let denom : ℝ := ∑ j ∈ Finset.range D, (q / δ) ^ j
    have hdenom_pos : 0 < denom := by
      have h0 : (0 : ℕ) ∈ Finset.range D := Finset.mem_range.mpr (by omega)
      calc (0 : ℝ) < (1 : ℝ) := one_pos
        _ = (q / δ) ^ 0 := (pow_zero _).symm
        _ ≤ denom := Finset.single_le_sum (fun j _ => by positivity) h0
    let γ : ℝ := δ / denom
    have hγ_pos : 0 < γ := div_pos hδ hdenom_pos
    refine ⟨γ, hγ_pos, lemma_N_pass hQY hYne isOpen_interior.measurableSet (k + γ) fun F hF => ?_⟩
    -- Prove `#(F + Y) - #(F + Q) ≥ (k + γ) * #F` via the `D`-step recurrence!
    let Cset : Finset E := (F + Y) \ (F + Q)
    have hFQ_sub : F + Q ⊆ F + Y := Finset.add_subset_add Finset.Subset.rfl hQY
    have hCcard : (Cset.card : ℝ) = ((F + Y).card : ℝ) - ((F + Q).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hFQ_sub, Nat.cast_sub (Finset.card_le_card hFQ_sub)]
    let E_surp : ℝ := (Cset.card : ℝ) - k * (F.card : ℝ)
    let N (h : ℝ) : ℝ := ((F.filter (fun t => h ≤ ℓ t)).card : ℝ)
    have hrec : ∀ h : ℝ, δ * N h ≤ E_surp + q * N (h + η) := by
      intro h
      let G := F.filter (fun t => h ≤ ℓ t)
      let G_low := F.filter (fun t => ¬ (h ≤ ℓ t))
      have hF_split : (F.card : ℝ) = (G_low.card : ℝ) + N h := by
        have h1 : G_low.card + G.card = F.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
          congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        dsimp only [N]
        exact_mod_cast h1.symm
      -- Part 1: points of `Cset` with `ℓ z < h + bval`
      let C_low := Cset.filter (fun z => ℓ z < h + bval)
      let C_hi := Cset.filter (fun z => h + bval ≤ ℓ z)
      have hC_split : (Cset.card : ℝ) = (C_low.card : ℝ) + (C_hi.card : ℝ) := by
        have h1 : C_low.card + C_hi.card = Cset.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith)]
          congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro h1; rcases lt_or_ge (ℓ z) (h + bval) with hl | hg
            · exact Or.inl ⟨h1, hl⟩
            · exact Or.inr ⟨h1, hg⟩
        exact_mod_cast h1.symm
      have hbase_low : k * (G_low.card : ℝ) ≤ (C_low.card : ℝ) := by
        have h1 := hbase G_low ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hF)
        refine h1.trans (Nat.cast_le.mpr (Finset.card_le_card fun z hz => ?_))
        obtain ⟨hzGY, hznot⟩ := Finset.mem_filter.mp hz
        obtain ⟨t, ht, y, hy, rfl⟩ := Finset.mem_add.mp hzGY
        obtain ⟨htF, htlt⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨t, htF, y, hy, rfl⟩, ?_⟩, ?_⟩
        · intro hmem
          apply hznot
          obtain ⟨s, hs, q', hq', hsq⟩ := Finset.mem_add.mp hmem
          exact Set.mem_add.mpr ⟨s, hF hs, q', hq', hsq⟩
        · rw [map_add]; linarith [not_le.mp htlt, hb_ge y hy]
      -- Part 2: points of `Cset` with `h + bval ≤ ℓ z`
      have hhi_sub : (G + T) \ ((G + (T ∩ Q)) ∪ (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T))) ⊆ C_hi := by
        intro z hz
        obtain ⟨hzGT, hznot⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨t, htG, y, hyT, rfl⟩ := Finset.mem_add.mp hzGT
        obtain ⟨htF, hth⟩ := Finset.mem_filter.mp htG
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨t, htF, y, hTY hyT, rfl⟩, ?_⟩, ?_⟩
        · intro hzFQ
          obtain ⟨s, hsF, q', hq'Q, hsq⟩ := Finset.mem_add.mp hzFQ
          apply hznot
          by_cases hq'T : q' ∈ T
          · refine Finset.mem_union_left _ (Finset.mem_add.mpr ⟨s, ?_, q', Finset.mem_inter.mpr ⟨hq'T, hq'Q⟩, hsq⟩)
            have hℓeq : ℓ s + ℓ q' = ℓ t + ℓ y := by rw [← map_add, ← map_add, hsq]
            rw [hb_eq q' hq'T, hb_eq y hyT] at hℓeq
            exact Finset.mem_filter.mpr ⟨hsF, by linarith⟩
          · refine Finset.mem_union_right _ (Finset.mem_add.mpr ⟨s, ?_, q', Finset.mem_sdiff.mpr ⟨hq'Q, hq'T⟩, hsq⟩)
            have hℓeq : ℓ s + ℓ q' = ℓ t + ℓ y := by rw [← map_add, ← map_add, hsq]
            rw [hb_eq y hyT] at hℓeq
            have hq'le : ℓ q' ≤ maxQT := Finset.le_sup' ℓ (Finset.mem_sdiff.mpr ⟨hq'Q, hq'T⟩)
            exact Finset.mem_filter.mpr ⟨hsF, by dsimp [η]; linarith⟩
        · rw [map_add, hb_eq y hyT]; linarith
      have hhi_bound : (k + δ) * N h - q * N (h + η) ≤ (C_hi.card : ℝ) := by
        have hfaceG := hface G ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hF)
        have hsub_TQ : G + (T ∩ Q) ⊆ G + T := Finset.add_subset_add Finset.Subset.rfl Finset.inter_subset_left
        have hc1 : ((G + T) \ (G + (T ∩ Q))).card ≤
            ((G + T) \ ((G + (T ∩ Q)) ∪ (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)))).card +
            (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)).card := by
          have hsub2 : (G + T) \ (G + (T ∩ Q)) ⊆
              ((G + T) \ ((G + (T ∩ Q)) ∪ (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)))) ∪
              (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)) := by
            intro z hz
            by_cases hm : z ∈ F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)
            · exact Finset.mem_union_right _ hm
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, ?_⟩)
              rw [Finset.mem_union]; push Not; exact ⟨(Finset.mem_sdiff.mp hz).2, hm⟩
          exact (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
        have hc2 : (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)).card ≤
            (F.filter (fun t => h + η ≤ ℓ t)).card * (Q \ T).card := by
          have : F.filter (fun t => h + η ≤ ℓ t) + (Q \ T) =
              (F.filter (fun t => h + η ≤ ℓ t) ×ˢ (Q \ T)).image (fun p => p.1 + p.2) := by
            ext z; simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
            constructor
            · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
            · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
          rw [this]
          exact Finset.card_image_le.trans (by rw [Finset.card_product])
        have hc3 : (((G + T) \ (G + (T ∩ Q))).card : ℝ) = ((G + T).card : ℝ) - ((G + (T ∩ Q)).card : ℝ) := by
          rw [Finset.card_sdiff_of_subset hsub_TQ, Nat.cast_sub (Finset.card_le_card hsub_TQ)]
        have hc4 : (((G + T) \ ((G + (T ∩ Q)) ∪ (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)))).card : ℝ) ≤
            (C_hi.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hhi_sub)
        have hc1R : (((G + T) \ (G + (T ∩ Q))).card : ℝ) ≤
            (((G + T) \ ((G + (T ∩ Q)) ∪ (F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)))).card : ℝ) +
            ((F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)).card : ℝ) := by exact_mod_cast hc1
        have hc2R : ((F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)).card : ℝ) ≤ q * N (h + η) := by
          have : ((F.filter (fun t => h + η ≤ ℓ t) + (Q \ T)).card : ℝ) ≤
              ((F.filter (fun t => h + η ≤ ℓ t)).card : ℝ) * ((Q \ T).card : ℝ) := by exact_mod_cast hc2
          dsimp [q, N]; linarith
        linarith
      dsimp only [E_surp]
      rw [hF_split, hC_split]
      linarith
    -- Iterate `hrec` `D` times from `mK`!
    have htele : ∀ n : ℕ, N mK ≤ (E_surp / δ) * (∑ j ∈ Finset.range n, (q / δ) ^ j) +
        (q / δ) ^ n * N (mK + (n : ℝ) * η) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hrec (mK + (n : ℝ) * η)
        have hstep' : N (mK + (n : ℝ) * η) ≤ E_surp / δ + (q / δ) * N (mK + ((n + 1 : ℕ) : ℝ) * η) := by
          have heq : mK + (n : ℝ) * η + η = mK + ((n + 1 : ℕ) : ℝ) * η := by push_cast; ring
          rw [heq] at hstep
          have h1 : N (mK + (n : ℝ) * η) ≤ (E_surp + q * N (mK + ((n + 1 : ℕ) : ℝ) * η)) / δ :=
            (le_div_iff₀' hδ).mpr hstep
          rw [add_div, mul_div_right_comm] at h1
          exact h1
        have hmul := mul_le_mul_of_nonneg_left hstep' (pow_nonneg (div_nonneg hq_pos.le hδ.le) n)
        rw [Finset.sum_range_succ, mul_add, pow_succ']
        have hmul' : (q / δ) ^ n * (E_surp / δ + (q / δ) * N (mK + ((n + 1 : ℕ) : ℝ) * η)) =
            (E_surp / δ) * (q / δ) ^ n + (q / δ) * (q / δ) ^ n * N (mK + ((n + 1 : ℕ) : ℝ) * η) := by ring
        linarith
    have hN0 : N mK = (F.card : ℝ) := by
      dsimp [N]; congr 2
      rw [Finset.filter_eq_self]
      intro t ht; exact hmin (interior_subset (hF ht))
    have hND : N (mK + (D : ℝ) * η) = 0 := by
      dsimp [N]
      have hemp : F.filter (fun t => mK + (D : ℝ) * η ≤ ℓ t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht
        have hle : ℓ t ≤ MK := hmax (interior_subset (hF ht))
        linarith
      simp [hemp]
    have hfinal := htele D
    rw [hN0, hND, mul_zero, add_zero] at hfinal
    have hEge : γ * (F.card : ℝ) ≤ E_surp := by
      dsimp [γ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
      have : (F.card : ℝ) * δ ≤ E_surp * denom := by
        have := mul_le_mul_of_nonneg_right hfinal hδ.le
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hδ.ne'] at this
        have hcomm : E_surp * denom = E_surp * ∑ j ∈ Finset.range D, (q / δ) ^ j := rfl
        linarith
      linarith
    rw [← hCcard]
    dsimp [E_surp] at hEge
    linarith

/-- **Theorem 17.2 (`\label{N-inc}`):** Polymorphic finite-dimensional version (applies both
to `Fin d → ℝ` and to products `(Fin d₁ → ℝ) × (Fin d₂ → ℝ)`). -/
theorem theorem_16_2_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (_hdim : 1 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K)
    {Y Q : Finset E} (hY : (Y : Set E) ⊆ frontier K) (hQ : Q ⊆ Y)
    (hQlt : Q.card < minLights K (Y : Set E)) :
    (∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior K) = 1 →
      translateEnvelope μ (Q : Set E) + 1 ≤ translateEnvelope μ (Y : Set E)) ∧
    ((∃ ℓ : E →ₗ[ℝ] ℝ,
        (∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧
          (∀ y ∈ Y, ℓ y ≤ ℓ a) ∧ ℓ b = ℓ a ∧
          ∀ q ∈ Q, ℓ q < ℓ a)) →
      ∃ γ : ℝ, 0 < γ ∧
        ∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior K) = 1 →
          translateEnvelope μ (Q : Set E) + 1 + γ ≤ translateEnvelope μ (Y : Set E)) := by
  have hYne : Y.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp [minLights_empty] at hQlt
  -- Core priority injection: for every finite `G ⊆ int K`, `#((G + Y) \ (int K + Q)) ≥ #G`!
  have hbase : ∀ G : Finset E, (G : Set E) ⊆ interior K →
      (1 : ℝ) * (G.card : ℝ) ≤ (((G + Y).filter (fun z => z ∉ interior K + (Q : Set E))).card : ℝ) := by
    intro G hG
    -- Enumerate `Y` via `e : Fin Y.card ≃ Y`
    let e : Fin Y.card ≃ Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
    -- At each `t ∈ G`, some `y ∈ Y` is unlit by `{t - q | q ∈ Q}`
    have hunlit : ∀ t ∈ G, ∃ i : Fin Y.card, ∀ q ∈ Q, ¬ Illuminates K (t - q) (e i).1 := by
      intro t ht
      by_contra hall
      push Not at hall
      have hill : IlluminatesSet K (Q.image (fun q => t - q)) (Y : Set E) := by
        intro y hy
        obtain ⟨q, hq, hqy⟩ := hall (e.symm ⟨y, hy⟩)
        exact ⟨t - q, Finset.mem_image_of_mem _ hq, by simpa using hqy⟩
      have hle := (minLights_le_of_illuminatesSet hill).trans Finset.card_image_le
      omega
    -- Supporting normal characterization: if `¬ Illuminates K v x` for `x ∈ frontier K`,
    -- then there is `a : E →L[ℝ] ℝ` with `∀ z ∈ K, a z ≤ a x` and `0 ≤ a v`.
    have hnorm : ∀ {x v : E}, x ∈ frontier K → ¬ Illuminates K v x →
        ∃ a : E →L[ℝ] ℝ, (∀ z ∈ K, a z ≤ a x) ∧ (∀ p ∈ interior K, a p < a x) ∧ 0 ≤ a v := by
      intro x v hxF hnot
      let ray : Set E := {z | ∃ s : ℝ, 0 ≤ s ∧ z = x + s • v}
      have hray_conv : Convex ℝ ray := by
        rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ α β hα hβ hαβ
        refine ⟨α * s₁ + β * s₂, by positivity, ?_⟩
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
        calc α • x + (α * s₁) • v + (β • x + (β * s₂) • v)
            = (α + β) • x + ((α * s₁) • v + (β * s₂) • v) := by rw [add_smul]; abel
          _ = x + ((α * s₁) • v + (β * s₂) • v) := by rw [hαβ, one_smul]
      have hdisj : Disjoint (interior K) ray := by
        rw [Set.disjoint_left]
        rintro z hz ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs with rfl | hspos
        · simp only [zero_smul, add_zero] at hz; exact hxF.2 hz
        · by_cases hv0 : v = 0
          · subst hv0; simp only [smul_zero, add_zero] at hz; exact hxF.2 hz
          · exact hnot ⟨hv0, s, hspos, hz⟩
      obtain ⟨a, c, hlt, hge⟩ := geometric_hahn_banach_open hK.1.interior isOpen_interior hray_conv hdisj
      have hcl : closure (interior K) = K := by
        apply Set.Subset.antisymm (hK.isClosed.closure_subset_iff.mpr interior_subset)
        intro z hz
        obtain ⟨p₀, hp₀⟩ := hK.2.2
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min (1 / 2 : ℝ) (ε / (2 * (‖p₀ - z‖ + 1)))
        have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨(1 - δ) • z + δ • p₀, ?_, ?_⟩
        · exact hK.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure hz)
            ⟨δ, 1 - δ, hδpos, sub_pos.mpr hδlt1, by ring, by abel⟩
        · rw [dist_eq_norm]
          have hsub : z - ((1 - δ) • z + δ • p₀) = (-δ) • (p₀ - z) := by
            rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
          rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hδpos.le]
          calc δ * ‖p₀ - z‖ ≤ (ε / (2 * (‖p₀ - z‖ + 1))) * ‖p₀ - z‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
            _ < (ε / (2 * (‖p₀ - z‖ + 1))) * (‖p₀ - z‖ + 1) := by gcongr; linarith
            _ = ε / 2 := by field_simp [show ‖p₀ - z‖ + 1 ≠ 0 by positivity]
            _ < ε := half_lt_self hε
      have hle_c : ∀ z ∈ K, a z ≤ c := fun z hz =>
        (isClosed_le a.continuous continuous_const).closure_subset_iff.mpr
          (fun w hw => (hlt w hw).le) (hcl.symm ▸ hz)
      have hax : a x = c := le_antisymm (hle_c x (hK.frontier_subset hxF))
        (hge x ⟨0, le_rfl, by simp⟩)
      refine ⟨a, fun z hz => hax ▸ hle_c z hz, fun p hp => hax ▸ hlt p hp, ?_⟩
      have h1 := hge (x + (1 : ℝ) • v) ⟨1, zero_le_one, rfl⟩
      rw [map_add, one_smul, hax] at h1
      linarith
    -- Select the MINIMUM index `sel(t) : Fin Y.card` unlit at `t`
    let sel (t : E) : Fin Y.card :=
      if ht : t ∈ G then
        (Finset.univ.filter (fun i : Fin Y.card => ∀ q ∈ Q, ¬ Illuminates K (t - q) (e i).1)).min'
          (let ⟨i, hi⟩ := hunlit t ht; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      else ⟨0, Finset.card_pos.mpr hYne⟩
    have hsel_unlit : ∀ t ∈ G, ∀ q ∈ Q, ¬ Illuminates K (t - q) (e (sel t)).1 := by
      intro t ht
      dsimp only [sel]; simp only [ht, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem
        (Finset.univ.filter (fun i : Fin Y.card => ∀ q ∈ Q, ¬ Illuminates K (t - q) (e i).1)) _)).2
    have hsel_min : ∀ t ∈ G, ∀ i : Fin Y.card, (∀ q ∈ Q, ¬ Illuminates K (t - q) (e i).1) → sel t ≤ i := by
      intro t ht i hi
      dsimp only [sel]; simp only [ht, ↓reduceDIte]
      exact Finset.min'_le
        (Finset.univ.filter (fun i : Fin Y.card => ∀ q ∈ Q, ¬ Illuminates K (t - q) (e i).1))
        i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    let φ : E → E := fun t => t + (e (sel t)).1
    have hφ_mem : ∀ t ∈ G, φ t ∈ (G + Y).filter (fun z => z ∉ interior K + (Q : Set E)) := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨t, ht, (e (sel t)).1, (e (sel t)).2, rfl⟩, ?_⟩
      intro hmem
      obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp hmem
      have hne : t - q ≠ 0 := by
        intro h0
        have htq : t = q := sub_eq_zero.mp h0
        exact (hY (hQ hq)).2 (htq ▸ hG ht)
      apply hsel_unlit t ht q hq
      refine ⟨hne, 1, one_pos, ?_⟩
      have : (e (sel t)).1 + (1 : ℝ) • (t - q) = p := by
        rw [one_smul]; dsimp [φ] at hpq
        calc (e (sel t)).1 + (t - q) = (t + (e (sel t)).1) - q := by abel
          _ = (p + q) - q := by rw [hpq]
          _ = p := by abel
      rwa [this]
    have hφ_inj : Set.InjOn φ (G : Set E) := by
      intro t ht s hs hts
      have ht' : t ∈ G := ht
      have hs' : s ∈ G := hs
      have h1 : ∀ q ∈ Q, ¬ Illuminates K (s - q) (e (sel t)).1 := by
        intro q hq
        obtain ⟨a, hax, haint, hav⟩ := hnorm (hY (e (sel t)).2) (hsel_unlit t ht' q hq)
        have has : 0 ≤ a (s - q) := by
          have heq : s - q = (t - q) + ((e (sel t)).1 - (e (sel s)).1) := by
            dsimp [φ] at hts
            rw [sub_eq_iff_eq_add]
            calc s = (s + (e (sel s)).1) - (e (sel s)).1 := by abel
              _ = (t + (e (sel t)).1) - (e (sel s)).1 := by rw [← hts]
              _ = t - q + ((e (sel t)).1 - (e (sel s)).1) + q := by abel
          rw [heq, map_add, map_sub a (e (sel t)).1 (e (sel s)).1]
          linarith [hax (e (sel s)).1 (hK.frontier_subset (hY (e (sel s)).2))]
        rintro ⟨_, r, hr, hmem⟩
        have hgt := haint _ hmem
        rw [map_add, map_smul, smul_eq_mul] at hgt
        nlinarith
      have h2 : ∀ q ∈ Q, ¬ Illuminates K (t - q) (e (sel s)).1 := by
        intro q hq
        obtain ⟨a, hax, haint, hav⟩ := hnorm (hY (e (sel s)).2) (hsel_unlit s hs' q hq)
        have hat : 0 ≤ a (t - q) := by
          have heq : t - q = (s - q) + ((e (sel s)).1 - (e (sel t)).1) := by
            dsimp [φ] at hts
            rw [sub_eq_iff_eq_add]
            calc t = (t + (e (sel t)).1) - (e (sel t)).1 := by abel
              _ = (s + (e (sel s)).1) - (e (sel t)).1 := by rw [hts]
              _ = s - q + ((e (sel s)).1 - (e (sel t)).1) + q := by abel
          rw [heq, map_add, map_sub a (e (sel s)).1 (e (sel t)).1]
          linarith [hax (e (sel t)).1 (hK.frontier_subset (hY (e (sel t)).2))]
        rintro ⟨_, r, hr, hmem⟩
        have hgt := haint _ hmem
        rw [map_add, map_smul, smul_eq_mul] at hgt
        nlinarith
      have hle1 := hsel_min s hs' (sel t) h1
      have hle2 := hsel_min t ht' (sel s) h2
      have hsel_eq : sel t = sel s := le_antisymm hle2 hle1
      dsimp [φ] at hts
      rw [hsel_eq] at hts
      exact add_right_cancel hts
    have hcard_le : G.card ≤ ((G + Y).filter (fun z => z ∉ interior K + (Q : Set E))).card := by
      calc G.card = (G.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ _ := Finset.card_le_card fun z hz => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz; exact hφ_mem t ht
    rw [one_mul]; exact_mod_cast hcard_le
  constructor
  · -- Part 1: immediate from `hbase` + `lemma_N_pass`!
    refine lemma_N_pass hQ hYne isOpen_interior.measurableSet 1 fun F hF => ?_
    have h1 := hbase F hF
    have hsub : (F + Y).filter (fun z => z ∉ interior K + (Q : Set E)) ⊆ (F + Y) \ (F + Q) := by
      intro z hz
      obtain ⟨hzFY, hznot⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_sdiff.mpr ⟨hzFY, fun hzFQ => hznot ?_⟩
      obtain ⟨t, htF, q, hqQ, rfl⟩ := Finset.mem_add.mp hzFQ
      exact Set.mem_add.mpr ⟨t, hF htF, q, hqQ, rfl⟩
    have hFQ_sub : F + Q ⊆ F + Y := Finset.add_subset_add Finset.Subset.rfl hQ
    have h2 : (((F + Y).filter (fun z => z ∉ interior K + (Q : Set E))).card : ℝ) ≤
        ((F + Y).card : ℝ) - ((F + Q).card : ℝ) := by
      rw [← Nat.cast_sub (Finset.card_le_card hFQ_sub), ← Finset.card_sdiff_of_subset hFQ_sub]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact h1.trans h2
  · -- Part 2: exposed-face gain via `lemma_N_threshold`!
    rintro ⟨ℓ, a, haY, b, hbY, hab, hmaxa, hℓb, hQlt_ℓ⟩
    let T := Y.filter (fun y => ℓ y = ℓ a)
    have hTne : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haY, rfl⟩⟩
    have hTY : T ⊆ Y := Finset.filter_subset _ _
    have hT_iff : ∀ y ∈ Y, y ∈ T ↔ ∀ z ∈ Y, ℓ z ≤ ℓ y := fun y hy => by
      simp only [T, Finset.mem_filter, hy, true_and]
      exact ⟨fun h z hz => h ▸ hmaxa z hz, fun h => le_antisymm (hmaxa y hy) (h a haY)⟩
    have hTQ_empty : T ∩ Q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hqT, hqQ⟩ := Finset.mem_inter.mp hq
      linarith [(Finset.mem_filter.mp hqT).2, hQlt_ℓ q hqQ]
    -- Find linear functional `f` with `f (a - b) > 0` to bound string length in `interior K`
    have hdiff_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    obtain ⟨f, hfpos⟩ : ∃ f : E →L[ℝ] ℝ, 0 < f (a - b) := by
      obtain ⟨f, hlt⟩ := geometric_hahn_banach_point_point (show (0 : E) ≠ a - b from hdiff_ne.symm)
      exact ⟨f, by simpa [map_zero] using hlt⟩
    obtain ⟨x_min, _, hmin⟩ := hK.2.1.exists_isMinOn hK.nonempty f.continuous.continuousOn
    obtain ⟨x_max, _, hmax⟩ := hK.2.1.exists_isMaxOn hK.nonempty f.continuous.continuousOn
    let L : ℕ := 1 + Nat.floor ((f x_max - f x_min) / f (a - b))
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_gt : f x_max - f x_min < (L : ℝ) * f (a - b) := by
      have h1 : (f x_max - f x_min) / f (a - b) < (L : ℝ) := by
        dsimp [L]; push_cast; linarith [Nat.lt_floor_add_one ((f x_max - f x_min) / f (a - b))]
      exact (div_lt_iff₀ hfpos).mp h1
    have hface : ∀ G : Finset E, (G : Set E) ⊆ interior K →
        (1 + (1 : ℝ) / (L : ℝ)) * (G.card : ℝ) ≤ ((G + T).card : ℝ) - ((G + (T ∩ Q)).card : ℝ) := by
      intro G hG
      rw [hTQ_empty]
      have hGQ0 : (G + (∅ : Finset E)).card = 0 := by simp
      rw [hGQ0, Nat.cast_zero, sub_zero]
      let v := a - b
      let Gtop := G.filter (fun t => t + v ∉ G)
      -- Every `t ∈ G` reaches some `t' ∈ Gtop` in `< L` steps of `+ v`
      have hreach : ∀ t ∈ G, ∃ m < L, t + (m : ℝ) • v ∈ Gtop := by
        intro t ht
        have hex : ∃ m : ℕ, t + (m : ℝ) • v ∉ G := by
          refine ⟨L, fun hmem => ?_⟩
          have h1 : f (t + (L : ℝ) • v) ≤ f x_max := hmax (interior_subset (hG hmem))
          have h2 : f x_min ≤ f t := hmin (interior_subset (hG ht))
          rw [map_add, map_smul, smul_eq_mul] at h1
          linarith
        let m₀ := Nat.find hex
        have hm₀_pos : 0 < m₀ := by
          by_contra h0; push Not at h0
          have hm0 : m₀ = 0 := by omega
          have hspec := Nat.find_spec hex
          change t + (m₀ : ℝ) • v ∉ G at hspec
          rw [hm0] at hspec; simp at hspec; exact hspec ht
        have hm₀_le : m₀ ≤ L := Nat.find_min' hex (by
          intro hmem
          have h1 : f (t + (L : ℝ) • v) ≤ f x_max := hmax (interior_subset (hG hmem))
          have h2 : f x_min ≤ f t := hmin (interior_subset (hG ht))
          rw [map_add, map_smul, smul_eq_mul] at h1
          linarith)
        refine ⟨m₀ - 1, by omega, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · have := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
          push Not at this; exact this
        · have heq : t + ((m₀ - 1 : ℕ) : ℝ) • v + v = t + (m₀ : ℝ) • v := by
            have h1 : ((m₀ - 1 : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by
              have : m₀ - 1 + 1 = m₀ := by omega
              exact_mod_cast this
            rw [add_assoc]
            congr 1
            nth_rw 2 [← one_smul ℝ v]
            rw [← add_smul, h1]
          rw [heq]; exact Nat.find_spec hex
      have hG_le : G.card ≤ L * Gtop.card := by
        have hsub : G ⊆ (Finset.range L ×ˢ Gtop).image (fun p => p.2 - (p.1 : ℝ) • v) := by
          intro t ht
          obtain ⟨m, hmL, hmt⟩ := hreach t ht
          refine Finset.mem_image.mpr ⟨(m, t + (m : ℝ) • v),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hmL, hmt⟩, by simp only [add_sub_cancel_right]⟩
        calc G.card ≤ ((Finset.range L ×ˢ Gtop).image (fun p => p.2 - (p.1 : ℝ) • v)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range L ×ˢ Gtop).card := Finset.card_image_le
          _ = L * Gtop.card := by rw [Finset.card_product, Finset.card_range]
      -- `(G.image (· + b))` and `(Gtop.image (· + a))` are DISJOINT subsets of `G + T`!
      have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hbY, hℓb⟩
      have haT : a ∈ T := Finset.mem_filter.mpr ⟨haY, rfl⟩
      have hdisj : Disjoint (G.image (· + b)) (Gtop.image (· + a)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨s, hsTop, hs_eq⟩ := Finset.mem_image.mp hz2
        have hsv : s + v = t := by
          dsimp [v]
          calc s + (a - b) = (s + a) - b := by abel
            _ = (t + b) - b := by rw [hs_eq]
            _ = t := by abel
        exact (Finset.mem_filter.mp hsTop).2 (hsv.symm ▸ htG)
      have hunion_sub : G.image (· + b) ∪ Gtop.image (· + a) ⊆ G + T := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_add.mpr ⟨t, htG, b, hbT, rfl⟩
        · obtain ⟨s, hsTop, rfl⟩ := Finset.mem_image.mp h2
          exact Finset.mem_add.mpr ⟨s, (Finset.mem_filter.mp hsTop).1, a, haT, rfl⟩
      have hGT_card : G.card + Gtop.card ≤ (G + T).card := by
        calc G.card + Gtop.card = (G.image (· + b)).card + (Gtop.image (· + a)).card := by
              rw [Finset.card_image_of_injective _ (add_left_injective b),
                Finset.card_image_of_injective _ (add_left_injective a)]
          _ = (G.image (· + b) ∪ Gtop.image (· + a)).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (G + T).card := Finset.card_le_card hunion_sub
      have hG_leR : (G.card : ℝ) ≤ (L : ℝ) * (Gtop.card : ℝ) := by exact_mod_cast hG_le
      have hGT_cardR : (G.card : ℝ) + (Gtop.card : ℝ) ≤ ((G + T).card : ℝ) := by exact_mod_cast hGT_card
      have htop_ge : (G.card : ℝ) / (L : ℝ) ≤ (Gtop.card : ℝ) := (div_le_iff₀' hL_pos).mpr hG_leR
      have : (1 + 1 / (L : ℝ)) * (G.card : ℝ) = (G.card : ℝ) + (G.card : ℝ) / (L : ℝ) := by ring
      linarith
    obtain ⟨γ, hγ, hbound⟩ := lemma_N_threshold hK hQ hYne 1 zero_le_one hbase ℓ T hTne hT_iff hTY
      (1 / (L : ℝ)) (div_pos one_pos hL_pos) hface
    refine ⟨γ, hγ, fun μ hprob hμ => ?_⟩
    have := hbound μ hprob hμ
    linarith

end MeasureTransfer

end HadwigerNoTriple.MeasurePass
