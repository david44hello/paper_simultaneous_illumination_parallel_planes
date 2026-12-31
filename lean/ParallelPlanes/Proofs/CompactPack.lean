-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private theorem compact_boundary {t : ℕ} {C : Family t} (hc : Bodies C) :
    CompactSpace (Boundary C) := by
  let K : Set (Fin t × Plane) := {x | x.2 ∈ frontier (C x.1)}
  have hK : K = ⋃ i : Fin t, ({i} : Set (Fin t)) ×ˢ frontier (C i) := by
    ext x
    simp [K]
  have hcompact : IsCompact K := by
    rw [hK]
    apply isCompact_iUnion
    intro i
    exact isCompact_singleton.prod
      ((hc i).isCompact.of_isClosed_subset isClosed_frontier (hc i).frontier_subset)
  exact isCompact_iff_compactSpace.mp hcompact

private theorem isOpen_lit {t : ℕ} (C : Family t) (q : ℝ) :
    IsOpen {x : Boundary C | Lit x q} := by
  let V : Set (Fin t × Plane) :=
    ⋃ i : Fin t, ({i} : Set (Fin t)) ×ˢ
      {y : Plane | Illuminates (C i) (unitVecDeg q) y}
  have hV : IsOpen V := by
    apply isOpen_iUnion
    intro i
    exact (isOpen_discrete _).prod
      (isOpen_illuminated_points (C i) (unitVecDeg q))
  have heq : {x : Boundary C | Lit x q} =
      (Subtype.val : Boundary C → Fin t × Plane) ⁻¹' V := by
    ext x
    simp [V, Lit]
  rw [heq]
  exact hV.preimage continuous_subtype_val

theorem compact_pack {t : ℕ} {C : Family t} (hc : Bodies C) (m : ℕ)
    (h : ∀ D : Finset ℝ, ∃ S : Finset (Boundary C), S.card = m ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬∃ q ∈ D, Lit x q ∧ Lit y q) :
    ∃ f : Fin m → Boundary C, ∀ i j, i ≠ j → ¬∃ q, Lit (f i) q ∧ Lit (f j) q := by
  letI : CompactSpace (Boundary C) := compact_boundary hc
  let U : ℝ → Set (Fin m → Boundary C) :=
    fun q => {f | ∃ i j : Fin m, i ≠ j ∧ Lit (f i) q ∧ Lit (f j) q}
  have hopen : ∀ q, IsOpen (U q) := by
    intro q
    rw [isOpen_iff_mem_nhds]
    rintro f ⟨i, j, hij, hi, hj⟩
    have hcoord (k : Fin m) :
        IsOpen {g : Fin m → Boundary C | Lit (g k) q} := by
      have hk : Continuous (fun g : Fin m → Boundary C => g k) :=
        continuous_apply k
      have hpre := (isOpen_lit C q).preimage hk
      exact hpre
    refine Filter.mem_of_superset
      (((hcoord i).inter (hcoord j)).mem_nhds ⟨hi, hj⟩) ?_
    intro g hg
    exact ⟨i, j, hij, hg.1, hg.2⟩
  by_contra hn
  have hcover : (Set.univ : Set (Fin m → Boundary C)) ⊆ ⋃ q, U q := by
    intro f _
    by_contra hf
    apply hn
    refine ⟨f, ?_⟩
    rintro i j hij ⟨q, hi, hj⟩
    exact hf (Set.mem_iUnion.mpr ⟨q, i, j, hij, hi, hj⟩)
  obtain ⟨D, hD⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  obtain ⟨S, hS, hsep⟩ := h D
  let e : Fin m ≃ ↥S := Fintype.equivOfCardEq (by simp [hS])
  let f : Fin m → Boundary C := fun i => (e i).val
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hD (Set.mem_univ f))
  obtain ⟨hqD, hf⟩ := Set.mem_iUnion.mp hq
  change ∃ i j : Fin m, i ≠ j ∧ Lit (f i) q ∧ Lit (f j) q at hf
  obtain ⟨i, j, hij, hi, hj⟩ := hf
  have hne : f i ≠ f j := by
    intro he
    apply hij
    apply e.injective
    exact Subtype.ext he
  exact hsep (f i) (e i).property (f j) (e j).property hne ⟨q, hqD, hi, hj⟩

end ParallelPlanes
