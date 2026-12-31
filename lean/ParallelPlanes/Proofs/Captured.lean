-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem capture_misses {t : ℕ} {C : Family t} (D : Finset ℝ) (S : Finset (Boundary C))
    (hs : S.card = 2*t+2)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬∃ q ∈ D, Lit x q ∧ Lit y q) :
    ∀ u ∈ D, ∀ v ∈ D, (AxisMiss C u v).Finite → (AxisMiss C u v).ncard ≤ 2*t →
      AxisMiss C u v ⊆ (S : Set (Boundary C)) := by
  intro u hu v hv hfin hcard
  let L : ℝ → Finset (Boundary C) := fun q => S.filter (fun x => Lit x q)
  have hL : ∀ q ∈ D, (L q).card ≤ 1 := by
    intro q hq
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxS, hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyq⟩ := Finset.mem_filter.mp hy
    by_contra hne
    exact hd x hxS y hyS hne ⟨q, hq, hxq, hyq⟩
  have hM : hfin.toFinset.card ≤ 2*t := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    exact hcard
  have hcover : S ⊆ (hfin.toFinset ∪ L u) ∪ L v := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hxu : Lit x u
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx, hxu⟩))
    by_cases hxv : Lit x v
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx, hxv⟩)
    exact Or.inl (Or.inl (hfin.mem_toFinset.mpr ⟨hxu, hxv⟩))
  have hbound : ((hfin.toFinset ∪ L u) ∪ L v).card ≤ S.card := by
    have hu' := hL u hu
    have hv' := hL v hv
    have h₁ := Finset.card_union_le hfin.toFinset (L u)
    have h₂ := Finset.card_union_le (hfin.toFinset ∪ L u) (L v)
    omega
  have heq := Finset.eq_of_subset_of_card_le hcover hbound
  intro x hx
  change x ∈ S
  rw [heq]
  exact Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl (hfin.mem_toFinset.mpr hx))))

end ParallelPlanes
