-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ExtraColumn
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n d : ℕ}

private theorem column_basis (v : Fin d → Euc n)
    (hs : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (b : Module.Basis (Fin n) ℝ (Euc n)) (i : Fin n → Fin d),
      Function.Injective i ∧ ∀ j, v (i j) = b j := by
  obtain ⟨T,hT,hsp,hi⟩ := exists_linearIndependent ℝ (Set.range v)
  rw [hs] at hsp
  letI : Fintype T := ((Set.finite_range v).subset hT).fintype
  let a : Module.Basis T ℝ (Euc n) := Module.Basis.mk hi (by rw [Subtype.range_coe,hsp])
  have hcard : Fintype.card T = n := by simpa [Euc] using (Module.finrank_eq_card_basis a).symm
  let b := a.reindex (Fintype.equivFinOfCardEq hcard)
  have hb (j : Fin n) : b j ∈ Set.range v := by
    unfold b a
    rw [Module.Basis.reindex_apply,Module.Basis.mk_apply]
    exact hT (Subtype.property _)
  choose i hi using hb
  exact ⟨b,i,fun j k he => b.injective (by rw [← hi,← hi,he]),hi⟩

theorem column_gap (v : Fin d → Euc n) (hs : Submodule.span ℝ (Set.range v) = ⊤) :
    (subsetSums v).card ≤ 2^n ∨ 3*2^n ≤ 2*(subsetSums v).card := by
  obtain ⟨b,i,hi,hb⟩ := column_basis v hs
  let W := Finset.univ.image i
  have hcard : W.card = n := (Finset.card_image_of_injective _ hi).trans (by simp)
  by_cases hz : ∀ j ∉ W, v j = 0
  · left
    let f (S : Finset (Fin d)) := ∑ j ∈ S, v j
    have hsub : subsetSums v ⊆ W.powerset.image f := by
      intro x hx
      obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨S ∩ W,Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
      exact Finset.sum_subset Finset.inter_subset_left (fun j hj hne =>
        hz j (fun hw => hne (Finset.mem_inter.mpr ⟨hj,hw⟩)))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      rw [Finset.card_powerset,hcard]))
  push Not at hz
  obtain ⟨k,hk,hk'⟩ := hz
  have he (S : Finset (Fin n)) : ∑ j ∈ S.image i, v j = ∑ j ∈ S, b j := by
    rw [Finset.sum_image hi.injOn]
    simp_rw [hb]
  right
  apply basis_shift_bound b _ hk'
  · intro x hx
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨S.image i,Finset.mem_univ _,he S⟩
  · intro x hx
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
    have hkS : k ∉ S.image i := fun h => hk (Finset.image_mono i (Finset.subset_univ S) h)
    refine Finset.mem_image.mpr ⟨insert k (S.image i),Finset.mem_univ _,?_⟩
    rw [Finset.sum_insert hkS,he,add_comm]

def standardColumn (i : Fin d) : Euc d := EuclideanSpace.single i 1

private theorem sum_columns (S : Finset (Fin d)) (c : Fin d → ℝ) (j : Fin d) :
    (∑ i ∈ S, c i • standardColumn i) j = if j ∈ S then c j else 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  change e (∑ i ∈ S, c i • standardColumn i) j = _
  rw [map_sum,Finset.sum_apply]
  simp [e,standardColumn,Pi.single_apply,mul_ite]

theorem span_columns (L : Euc d →ₗ[ℝ] Euc n) (hl : Function.Surjective L) :
    Submodule.span ℝ (Set.range (fun i => L (standardColumn i))) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := hl y
  have he : ∑ i, x i • standardColumn i = x := by
    ext j
    rw [sum_columns]
    simp
  rw [← he,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem corner_sums (L : Euc d →ₗ[ℝ] Euc n) :
    L '' (unitCube d).extremePoints ℝ =
      (subsetSums (fun i => L (standardColumn i)) : Set (Euc n)) := by
  have he (S : Finset (Fin d)) :
      ∑ i ∈ S, L (standardColumn i) = L (cubeCorner (fun i => decide (i ∈ S))) := by
    rw [← map_sum]
    congr 1
    ext j
    simpa [cubeCorner] using sum_columns S (fun _ => 1) j
  rw [unitCube_extremePoints_eq]
  ext x
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun i => b i),Finset.mem_univ _,?_⟩
    rw [he]
    simp
  · intro hx
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_,⟨_,rfl⟩,(he S).symm⟩

end ParallelPlanes
