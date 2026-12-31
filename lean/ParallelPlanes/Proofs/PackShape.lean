-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma count_marks (P : Finset (Mark t)) (s : Finset (Fin t))
    (hs : ∀ a ∈ P, a.1 ∈ s) :
    P.card = ∑ i ∈ s, (marksAt P i).card := by
  unfold marksAt
  apply Finset.card_eq_sum_card_fiberwise (f := fun a : Mark t => a.1)
  exact hs

private lemma marks_saturate (b : Fin t → ℕ)
    (hb : ∀ i, (marksAt P i).card ≤ b i)
    (htot : (∑ i, b i) ≤ P.card) :
    P.card = (∑ i, b i) ∧ ∀ i, (marksAt P i).card = b i := by
  have hsum : P.card = ∑ i : Fin t, (marksAt P i).card :=
    count_marks P Finset.univ (fun a _ => Finset.mem_univ a.1)
  have heq : P.card = ∑ i, b i := by
    apply le_antisymm _ htot
    rw [hsum]
    exact Finset.sum_le_sum fun i _ => hb i
  refine ⟨heq, ?_⟩
  intro i
  by_contra hne
  have hlt : (∑ j : Fin t, (marksAt P j).card) < ∑ j, b j :=
    Finset.sum_lt_sum (fun j _ => hb j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hb i) hne⟩
  omega

theorem pack_shape (ht : 2 ≤ t) (hbig : 2*t < P.card)
    (hsize : ∀ i, (marksAt P i).card ≤ 3)
    (htwo : ∀ i j, i ≠ j → 3 ≤ (marksAt P i).card → 3 ≤ (marksAt P j).card → P.card ≤ 6) :
    (t = 2 ∧ P.card = 6 ∧ ∀ i, (marksAt P i).card = 3) ∨
    (P.card = 2*t+1 ∧ ∃ i, FilledTriple P i) := by
  by_cases h6 : P.card = 6
  · have ht2 : t = 2 := by omega
    have hsum3 : (∑ _i : Fin t, (3 : ℕ)) = P.card := by
      rw [h6]
      simp [ht2]
    exact Or.inl ⟨ht2, h6, (marks_saturate (P := P) (fun _ => 3) hsize hsum3.le).2⟩
  have hsum : P.card = ∑ i : Fin t, (marksAt P i).card :=
    count_marks P Finset.univ (fun a _ => Finset.mem_univ a.1)
  have hex : ∃ i : Fin t, 3 ≤ (marksAt P i).card := by
    by_contra hn
    have hle : (∑ i : Fin t, (marksAt P i).card) ≤
        ∑ _i : Fin t, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ¬ 3 ≤ (marksAt P i).card := fun h => hn ⟨i, h⟩
      omega
    have hsum2 : (∑ _i : Fin t, (2 : ℕ)) = 2*t := by
      simp [Nat.mul_comm]
    omega
  obtain ⟨i, hi⟩ := hex
  let b : Fin t → ℕ := fun j => 2 + if j = i then 1 else 0
  have hb : ∀ j, (marksAt P j).card ≤ b j := by
    intro j
    by_cases hji : j = i
    · simpa [b, hji] using hsize j
    · have hj : (marksAt P j).card ≤ 2 := by
        by_contra h
        have hij : i ≠ j := fun he => hji he.symm
        have hsmall := htwo i j hij hi (by omega)
        have hnot : j ∉ ({i} : Finset (Fin t)) := by
          simp [hji]
        have hpair : (marksAt P j).card + (marksAt P i).card ≤ P.card := by
          calc
            (marksAt P j).card + (marksAt P i).card =
                ∑ k ∈ ({j, i} : Finset (Fin t)), (marksAt P k).card := by
              rw [Finset.sum_insert hnot, Finset.sum_singleton]
            _ ≤ ∑ k : Fin t, (marksAt P k).card := by
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
            _ = P.card := hsum.symm
        omega
      simpa [b, hji] using hj
  have htotal : (∑ j, b j) = 2*t+1 := by
    simp [b, Finset.sum_add_distrib, Nat.mul_comm]
  obtain ⟨hcard, heq⟩ := marks_saturate (P := P) b hb (by omega)
  refine Or.inr ⟨hcard.trans htotal, i, ?_, ?_⟩
  · simpa [b] using heq i
  · intro j hji
    simpa [b, hji] using heq j

theorem cards_except {i : Fin t} (hi : FilledTriple P i) :
    (packedExcept P i).card = 2*(t-1) := by
  calc
    (packedExcept P i).card =
        ∑ j ∈ Finset.univ.erase i, (marksAt (packedExcept P i) j).card := by
      apply count_marks
      intro a ha
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp ha).2, Finset.mem_univ a.1⟩
    _ = ∑ _j ∈ Finset.univ.erase i, (2 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have heq : marksAt (packedExcept P i) j = marksAt P j := by
        apply Finset.ext
        intro a
        simp only [marksAt, packedExcept, Finset.mem_filter]
        constructor
        · rintro ⟨⟨ha, _⟩, haj⟩
          exact ⟨ha, haj⟩
        · rintro ⟨ha, haj⟩
          exact ⟨⟨ha, fun hai => hji (haj.symm.trans hai)⟩, haj⟩
      rw [heq]
      exact hi.2 j hji
    _ = 2*(t-1) := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.mul_comm]

end ParallelPlanes
