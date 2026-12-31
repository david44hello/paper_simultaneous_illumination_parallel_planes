-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n d : ℕ}

def subsetSums (v : Fin d → Euc n) : Finset (Euc n) :=
  Finset.univ.image (fun S : Finset (Fin d) => ∑ i ∈ S, v i)

private theorem subset_coord (b : Module.Basis (Fin n) ℝ (Euc n))
    (i : Fin n) (S : Finset (Fin n)) :
    b.coord i (∑ j ∈ S, b j) = if i ∈ S then 1 else 0 := by
  rw [map_sum]
  simp [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]

theorem basis_sum_card (b : Module.Basis (Fin n) ℝ (Euc n)) :
    (subsetSums b).card = 2^n := by
  have hinj : Function.Injective (fun S : Finset (Fin n) => ∑ i ∈ S, b i) := by
    intro S T he
    ext i
    have h := congrArg (b.coord i) he
    dsimp only at h
    rw [subset_coord,subset_coord] at h
    split_ifs at h <;> simp_all
  rw [subsetSums,Finset.card_image_of_injective _ hinj,Finset.card_univ]
  simp

private theorem basis_no_middle (b : Module.Basis (Fin n) ℝ (Euc n))
    {x w : Euc n} (hx : x ∈ subsetSums b) (hp : x + w ∈ subsetSums b)
    (hm : x - w ∈ subsetSums b) : w = 0 := by
  apply b.repr.injective
  ext i
  rw [map_zero,zero_apply]
  change b.coord i w = 0
  obtain ⟨S,_,hs⟩ := Finset.mem_image.mp hx
  obtain ⟨P,_,hp'⟩ := Finset.mem_image.mp hp
  obtain ⟨M,_,hm'⟩ := Finset.mem_image.mp hm
  have a := subset_coord b i S
  have c := subset_coord b i P
  have e := subset_coord b i M
  rw [hs] at a
  rw [hp',map_add] at c
  rw [hm',map_sub] at e
  split_ifs at a c e <;> linarith

/-- Translated edges of a cube in a fixed nonzero direction form a matching. -/
theorem basis_shift_bound (b : Module.Basis (Fin n) ℝ (Euc n))
    (X : Finset (Euc n)) {w : Euc n} (hw : w ≠ 0)
    (hs : subsetSums b ⊆ X) (ht : ∀ x ∈ subsetSums b, x + w ∈ X) :
    3 * 2^n ≤ 2 * X.card := by
  let Q := subsetSums b
  let T := Q.image (fun x => x + w)
  let Y := Q ∩ T
  let Z' := Y.image (fun x => x - w)
  have hZ : Z' ⊆ Q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    simpa using ha
  have hd : Disjoint Y Z' := by
    rw [Finset.disjoint_left]
    intro x hx hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hz
    obtain ⟨z,hz,he'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    apply hw
    apply basis_no_middle b (Finset.mem_inter.mp hx).1
    · rw [← sub_eq_iff_eq_add.mp he]; exact (Finset.mem_inter.mp hy).1
    · rw [← he',add_sub_cancel_right]
      exact hz
  have h1 : Y.card + Z'.card ≤ Q.card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hZ)
  have h2 : (Q ∪ T).card ≤ X.card := by
    apply Finset.card_le_card (Finset.union_subset hs ?_)
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact ht z hz
  have h3 : (Q ∪ T).card + Y.card = Q.card + T.card :=
    Finset.card_union_add_card_inter Q T
  have he1 : Q.card = 2^n := basis_sum_card b
  have he2 : T.card = Q.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have he3 : Z'.card = Y.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  omega

end ParallelPlanes
