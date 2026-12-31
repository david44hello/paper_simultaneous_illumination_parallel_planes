-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Nonisolated

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

theorem chord_incident (h : InSquare B K) (hm : Mixed B K) : AllIncident B K := by
  intro p hp z hz hmem
  obtain ⟨hx,hy⟩ := slice_square h p hmem
  rcases hm p hp with ⟨a,_,ha⟩|⟨a,_,ha⟩
  · by_cases he : a = z.2
    · subst a
      by_cases h0 : z.1 = 0
      · exact ⟨_,ha 1 (by simp),fun h' => one_ne_zero ((congrArg Prod.fst h').trans h0),.inr rfl⟩
      exact ⟨_,ha 0 (by simp),fun h' => h0 (congrArg Prod.fst h').symm,.inr rfl⟩
    exact ⟨_,ha _ hx,fun h' => he (congrArg Prod.snd h'),.inl rfl⟩
  by_cases he : a = z.1
  · subst a
    by_cases h0 : z.2 = 0
    · exact ⟨_,ha 1 (by simp),fun h' => one_ne_zero ((congrArg Prod.snd h').trans h0),.inl rfl⟩
    exact ⟨_,ha 0 (by simp),fun h' => h0 (congrArg Prod.snd h').symm,.inl rfl⟩
  exact ⟨_,ha _ hy,fun h' => he (congrArg Prod.fst h'),.inr rfl⟩

/-- The upper bound in Theorem 1.5, without its equality classification. -/
theorem mixed_bound (h : InSquare B K) (hs : HitsSides B K) (hm : Mixed B K) :
    illuminationNumber K ≤ 16 := nonisolated h hs (chord_incident h hm)

theorem box_image_number (h : BoxImage K) : illuminationNumber K = 16 := by
  obtain ⟨e,rfl⟩ := h
  rw [illuminationNumber_affine_image,unitCube_illuminationNumber (by decide)]
  norm_num

theorem base_three (h : InSquare B K) (hn : ¬ IsParallelotope B) : illuminationNumber B ≤ 3 := by
  obtain ⟨h4,hiff,_⟩ := levi_planar_illumination h.1.1
  have := hiff.not.mpr hn
  omega

def TightDiagonal (B : Set Plane) (K : Set (Space 2)) (c d : Z) : Prop :=
  (locus K c).Nonempty ∧ (locus K d).Nonempty ∧
    (LargeMark B K c ∧ LargeMark B K d ∨ HardOutside B K c ∧ HardOutside B K d) ∧
    4 ≤ minLights B (locus K c) + minLights B (locus K d)

theorem tight_diagonal (h : InSquare B K) (hb : illuminationNumber B ≤ 3)
    (hg : 16 ≤ diagonalBudget B K c d) : TightDiagonal B K c d := by
  have bound (z : Z) : minLights B (locus K z) ≤ 3 :=
    (minLights_mono h.1.1 Set.Subset.rfl (locus_subset h z)).trans
      (by rw [minLights_body h.1.1]; exact hb)
  have out (z : Z) : outsideCost B (locus K z) ≤ 3 :=
    (outside_le h.1.1 isCompact_empty (empty_subset _)).2.trans hb
  have nonempty (z : Z) (hz : 0 < minLights B (locus K z)) : (locus K z).Nonempty := by
    by_contra hf
    exact hz.not_ge ((minLights_le_of_illuminatesSet (U := ∅)
      (fun x hx => (hf ⟨x,hx⟩).elim)).trans le_rfl)
  have h1 := bound c
  have h2 := bound d
  have h3 := out c
  have h4 := out d
  unfold diagonalBudget at hg
  refine ⟨nonempty _ (by omega),nonempty _ (by omega),?_,by omega⟩
  by_cases he : LargeMark B K c ∧ LargeMark B K d
  · exact .inl he
  unfold LargeMark at he
  exact .inr ⟨hard_outside h (by omega),hard_outside h (by omega)⟩

end ParallelPlanes
