-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t}

theorem simultaneous_attained (h : Bodies C) :
    ∃ U : Finset Plane, U.card = simultaneous C ∧ Serves C U := by
  have hfin : ∀ i, ∃ V : Finset Plane, IlluminatesSet (C i) V (frontier (C i)) :=
    fun i => exists_finset_illuminates_subset (h i) (h i).frontier_subset
  choose V hV using hfin
  let W : Finset Plane := Finset.univ.biUnion V
  have hW : Serves C W := by
    intro i x hx
    obtain ⟨u, hu, hux⟩ := hV i x hx
    exact ⟨u, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩, hux⟩
  let S : Set ℕ := {m | ∃ U : Finset Plane, U.card ≤ m ∧ Serves C U}
  have hS : S.Nonempty := ⟨W.card, W, le_rfl, hW⟩
  have hbelow : BddBelow S := by
    refine ⟨0, ?_⟩
    intro m _
    exact Nat.zero_le m
  obtain ⟨U, hU, hserv⟩ := Nat.sInf_mem hS
  have hmem : U.card ∈ S := ⟨U, le_rfl, hserv⟩
  exact ⟨U, le_antisymm hU (csInf_le hbelow hmem), hserv⟩

theorem packing_bound (h : Bodies C) :
    packing C ≤ simultaneous C ∧ ∃ P, IsPacking C P ∧ P.card = packing C := by
  obtain ⟨U, hcard, hserv⟩ := simultaneous_attained h
  have hbound : ∀ P : Finset (Fin t × Plane), IsPacking C P →
      P.card ≤ simultaneous C := by
    intro P hP
    rw [← hcard]
    have hchoice : ∀ a : ↥P, ∃ u : ↥U, Illuminates (C a.val.1) u.val a.val.2 := by
      intro a
      obtain ⟨u, hu, hua⟩ :=
        hserv a.val.1 a.val.2 (hP.1 a.val a.property)
      exact ⟨⟨u, hu⟩, hua⟩
    choose f hf using hchoice
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      by_contra hne
      apply hP.2 a.val a.property b.val b.property hne
      refine ⟨(f a).val, hf a, ?_⟩
      rw [hab]
      exact hf b
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  let S : Set ℕ := {m | ∃ P, IsPacking C P ∧ P.card = m}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, ?_, Finset.card_empty⟩
    simp [IsPacking]
  have hub : ∀ m ∈ S, m ≤ simultaneous C := by
    rintro m ⟨P, hP, rfl⟩
    exact hbound P hP
  have hbd : BddAbove S := by
    refine ⟨simultaneous C, ?_⟩
    intro m hm
    exact hub m hm
  change sSup S ≤ simultaneous C ∧ sSup S ∈ S
  refine ⟨csSup_le hne hub, ?_⟩
  apply Nat.sSup_mem <;> assumption

end ParallelPlanes
