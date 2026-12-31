-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem centered_arcs {α : Type} (L : α → ℝ → Prop)
    (period : ∀ x q (m : ℤ), L x (q + m * 360) ↔ L x q)
    (between : ∀ x a b, L x a → L x b → b-a ≤ 180 → ∀ q ∈ Icc a b, L x q)
    (D : Finset ℝ) (hc : ∀ x, ∃ q ∈ D, L x q) :
    ∃ A B : α → ℝ, (Set.range A).Finite ∧ (Set.range B).Finite ∧ (∀ x, A x ≤ B x) ∧
      (∀ x q, Inside (A x) (B x) q → L x q) ∧
      (∀ x, ∀ q ∈ D, L x q → Inside (A x) (B x) q) := by
  let a (x : α) : ℝ := Classical.choose (hc x)
  have ha (x : α) : a x ∈ D ∧ L x (a x) :=
    Classical.choose_spec (hc x)
  let shift (c q : ℝ) : ℤ := ⌊(c + 180 - q) / 360⌋
  let lifted (c q : ℝ) := q + shift c q * 360
  have bounds (c q : ℝ) :
      c - 180 < lifted c q ∧ lifted c q ≤ c + 180 := by
    dsimp only [lifted, shift]
    try push_cast
    constructor
    · linarith only [Int.lt_floor_add_one ((c + 180 - q) / 360)]
    · linarith only [Int.floor_le ((c + 180 - q) / 360)]
  let T : Finset ℝ :=
    D ∪ (D.product D).image (fun p => lifted p.1 p.2)
  let S (x : α) : Finset ℝ :=
    T.filter (fun r => L x r ∧ a x - 180 < r ∧ r ≤ a x + 180)
  have hmem (x : α) (r : ℝ) :
      r ∈ S x ↔ r ∈ T ∧ L x r ∧ a x - 180 < r ∧ r ≤ a x + 180 := by
    simp only [S, Finset.mem_filter]
  have hcenter (x : α) : a x ∈ S x := by
    apply (hmem x (a x)).mpr
    refine ⟨Finset.mem_union.mpr (Or.inl (ha x).1), (ha x).2, ?_, ?_⟩
    · linarith
    · linarith
  have hne (x : α) : (S x).Nonempty := ⟨a x, hcenter x⟩
  let A (x : α) := (S x).min' (hne x)
  let B (x : α) := (S x).max' (hne x)
  have hA (x : α) :
      A x ∈ T ∧ L x (A x) ∧ a x - 180 < A x ∧ A x ≤ a x + 180 :=
    (hmem x (A x)).mp (Finset.min'_mem (S x) (hne x))
  have hB (x : α) :
      B x ∈ T ∧ L x (B x) ∧ a x - 180 < B x ∧ B x ≤ a x + 180 :=
    (hmem x (B x)).mp (Finset.max'_mem (S x) (hne x))
  have hleft (x : α) : A x ≤ a x :=
    Finset.min'_le (S x) (a x) (hcenter x)
  have hright (x : α) : a x ≤ B x :=
    Finset.le_max' (S x) (a x) (hcenter x)
  have hfill (x : α) (r : ℝ) (hl : A x ≤ r) (hr : r ≤ B x) : L x r := by
    rcases le_total r (a x) with h | h
    · exact between x (A x) (a x) (hA x).2.1 (ha x).2
        (by linarith only [(hA x).2.2.1]) r ⟨hl, h⟩
    · exact between x (a x) (B x) (ha x).2 (hB x).2.1
        (by linarith only [(hB x).2.2.2]) r ⟨h, hr⟩
  refine ⟨A, B, ?_, ?_, fun x => (hleft x).trans (hright x), ?_, ?_⟩
  · apply T.finite_toSet.subset
    rintro _ ⟨x, rfl⟩
    exact (hA x).1
  · apply T.finite_toSet.subset
    rintro _ ⟨x, rfl⟩
    exact (hB x).1
  · rintro x q ⟨m, hl, hr⟩
    exact (period x q m).mp (hfill x _ hl hr)
  · intro x q hq hL
    have hT : lifted (a x) q ∈ T := by
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr
        ⟨(a x, q), Finset.mem_product.mpr ⟨(ha x).1, hq⟩, rfl⟩
    have hs : lifted (a x) q ∈ S x := by
      apply (hmem x (lifted (a x) q)).mpr
      exact ⟨hT, (period x q (shift (a x) q)).mpr hL, bounds (a x) q⟩
    exact ⟨shift (a x) q, Finset.min'_le (S x) _ hs, Finset.le_max' (S x) _ hs⟩

end ParallelPlanes
