-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {B X : Set (Euc n)}

theorem optimal_grouping [NeZero n] (hb : IsConvexBody B) (hf : X.Finite) (hs : X ⊆ B) :
    ∃ G : Fin (minLights B X) → Finset (Euc n), Grouping B X G := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hb hs
  have hsel : ∀ x : Euc n, ∃ u : Euc n,
      x ∈ X → u ∈ U ∧ Illuminates B u x := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨u, hu, hill⟩ := hU x hx
      exact ⟨u, fun _ => ⟨hu, hill⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hdir using hsel
  have hhit : ∀ u ∈ U, ∃ x ∈ X, f x = u := by
    intro u hu
    by_contra hmiss
    have herase : IlluminatesSet B (U.erase u) X := by
      intro x hx
      refine ⟨f x, Finset.mem_erase.mpr ⟨?_, (hdir x hx).1⟩, (hdir x hx).2⟩
      exact fun he => hmiss ⟨x, hx, he⟩
    have hlt : (U.erase u).card < U.card := Finset.card_erase_lt_of_mem hu
    rw [hcard] at hlt
    exact (not_le_of_gt hlt) (minLights_le_of_illuminatesSet herase)
  let e : Fin (minLights B X) ≃ ↥U :=
    Fintype.equivOfCardEq (by simp [hcard])
  let G : Fin (minLights B X) → Finset (Euc n) :=
    fun i => hf.toFinset.filter fun x => f x = (e i).val
  have hG (i : Fin (minLights B X)) (x : Euc n) :
      x ∈ G i ↔ x ∈ X ∧ f x = (e i).val := by
    simp only [G, Finset.mem_filter, Set.Finite.mem_toFinset]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, hfx⟩ := hhit (e i).val (e i).property
    refine ⟨⟨x, (hG i x).mpr ⟨hx, hfx⟩⟩, (e i).val, ?_⟩
    intro y hy
    obtain ⟨hyX, hfy⟩ := (hG i y).mp hy
    rw [← hfy]
    exact (hdir y hyX).2
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    apply hij
    apply e.injective
    apply Subtype.ext
    exact ((hG i x).mp hxi).2.symm.trans ((hG j x).mp hxj).2
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ((hG i x).mp hi).1
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨f x, (hdir x hx).1⟩
      refine ⟨i, (hG i x).mpr ⟨hx, ?_⟩⟩
      rw [hi]

theorem grouping_card {m : ℕ} {G : Fin m → Finset (Euc n)} (hg : Grouping B X G) :
    ∑ i, (G i).card = X.ncard := by
  have hdis : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint G := by
    intro i _ j _ hij
    exact hg.2.1 hij
  have hcover : (↑(Finset.univ.biUnion G) : Set (Euc n)) = X := by
    rw [← hg.2.2]
    ext x
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Set.mem_iUnion]
  calc
    ∑ i, (G i).card = (Finset.univ.biUnion G).card :=
      (Finset.card_biUnion hdis).symm
    _ = X.ncard := by
      rw [← hcover, Set.ncard_coe_finset]

theorem grouping_estimate {m : ℕ} {G : Fin m → Finset (Euc n)} (hg : Grouping B X G)
    (hu : ∀ t, 1 ≤ t → planarNumber t ≤ 2*t+2) :
    ∑ i, planarNumber (G i).card ≤ 2*X.ncard + 2*m := by
  calc
    ∑ i, planarNumber (G i).card ≤ ∑ i, (2 * (G i).card + 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact hu _ (Finset.card_pos.mpr (hg.1 i).1)
    _ = 2 * X.ncard + 2 * m := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, grouping_card hg]
      simp [Nat.mul_comm]

end ParallelPlanes
