-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.Proofs.ConeLimit
public import ParallelPlanes.Proofs.ConeThree
public import ParallelPlanes.Proofs.AxisTie

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma along_self (u : Plane) : along u u :=
  ⟨1, one_pos, one_smul ℝ u⟩

private lemma along_reverse {u v : Plane} (h : along u v) : along v u := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  rw [← he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private lemma mark_chord_ne_zero {a b : Mark t} (hab : a ≠ b)
    (hi : a.1 = b.1) : b.2 - a.2 ≠ 0 := by
  intro h
  exact hab (Prod.ext hi (sub_eq_zero.mp h).symm)

private lemma exists_triple_chord (hc : Bodies C) (hp : IsPacking C P)
    {i : Fin t} (hi : FilledTriple P i) {a : Mark t}
    (ha : a ∈ packedExcept P i) :
    ∃ p : ↥((marksAt P i).offDiag),
      p.val.2.2 - p.val.1.2 ∈ closure (rays C a) := by
  unfold packedExcept at ha
  obtain ⟨haP, hai⟩ := Finset.mem_filter.mp ha
  have ham : a ∈ marksAt P a.1 := by
    unfold marksAt
    exact Finset.mem_filter.mpr ⟨haP, rfl⟩
  have hpos : 0 < ((marksAt P a.1).erase a).card := by
    rw [Finset.card_erase_of_mem ham, hi.2 a.1 hai]
    decide
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  obtain ⟨hba, hbm⟩ := Finset.mem_erase.mp hb
  unfold marksAt at hbm
  obtain ⟨hbP, hbi⟩ := Finset.mem_filter.mp hbm
  have hv : b.2 - a.2 ≠ 0 :=
    mark_chord_ne_zero hba.symm hbi.symm
  obtain ⟨hva, hvb⟩ :=
    chord_limit hc hp haP hbP hbi.symm (along_self (b.2 - a.2))
  have ht : marksAt P i ⊆ P := by
    unfold marksAt
    exact Finset.filter_subset _ _
  have hidx : ∀ c ∈ marksAt P i, c.1 = i := by
    intro c hcm
    unfold marksAt at hcm
    exact (Finset.mem_filter.mp hcm).2
  have hmiss : ∀ c ∈ marksAt P i, ¬ CoveredAxis C c (b.2 - a.2) := by
    intro c hcm hlight
    have hci := hidx c hcm
    have hca : c ≠ a := by
      intro e
      subst c
      exact hai hci
    have hcb : c ≠ b := by
      intro e
      subst c
      exact hai (hbi.symm.trans hci)
    rcases hlight with h | h
    · exact Set.disjoint_left.mp (cone_disjoint hp (ht hcm) haP hca) h hva
    · exact Set.disjoint_left.mp (cone_disjoint hp (ht hcm) hbP hcb) h hvb
  obtain ⟨c, hcm, d, hdm, hcd, halong⟩ :=
    axis_tie hc hp ht (le_of_eq hi.1.symm) i hidx hv hmiss
  refine ⟨⟨(c, d), Finset.mem_offDiag.mpr ⟨hcm, hdm, hcd⟩⟩, ?_⟩
  exact (chord_limit hc hp haP hbP hbi.symm (along_reverse halong)).1

private lemma triple_chord_unique (hc : Bodies C) (hp : IsPacking C P)
    {i : Fin t} {p : Mark t × Mark t} (hm : p ∈ (marksAt P i).offDiag)
    {a b : Mark t} (ha : a ∈ packedExcept P i) (hb : b ∈ packedExcept P i)
    (hua : p.2.2 - p.1.2 ∈ closure (rays C a))
    (hub : p.2.2 - p.1.2 ∈ closure (rays C b)) : a = b := by
  rcases p with ⟨c, d⟩
  obtain ⟨hcm, hdm, hcd⟩ := Finset.mem_offDiag.mp hm
  unfold marksAt at hcm hdm
  obtain ⟨hcP, hci⟩ := Finset.mem_filter.mp hcm
  obtain ⟨hdP, hdi⟩ := Finset.mem_filter.mp hdm
  unfold packedExcept at ha hb
  obtain ⟨haP, hai⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbP, hbi⟩ := Finset.mem_filter.mp hb
  have hca : c ≠ a := by
    intro e
    subst c
    exact hai hci
  have hcb : c ≠ b := by
    intro e
    subst c
    exact hbi hci
  have hidx : c.1 = d.1 := hci.trans hdi.symm
  have hu : d.2 - c.2 ≠ 0 := mark_chord_ne_zero hcd hidx
  have huc : d.2 - c.2 ∈ closure (rays C c) :=
    (chord_limit hc hp hcP hdP hidx (along_self (d.2 - c.2))).1
  exact cone_at_most_two hc hp hcP haP hbP hca hcb hu huc hua hub

theorem at_most_six (hc : Bodies C) (hp : IsPacking C P) {i : Fin t}
    (hi : FilledTriple P i) : (packedExcept P i).card ≤ 6 := by
  have hassign : ∀ a : ↥(packedExcept P i),
      ∃ p : ↥((marksAt P i).offDiag),
        p.val.2.2 - p.val.1.2 ∈ closure (rays C a.val) :=
    fun a => exists_triple_chord hc hp hi a.property
  choose f hf using hassign
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hua := hf a
    rw [hab] at hua
    exact triple_chord_unique hc hp (f b).property a.property b.property hua (hf b)
  calc
    (packedExcept P i).card ≤ (marksAt P i).offDiag.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
    _ = 6 := by
      first
      | rw [Finset.offDiag_card]
      | rw [Finset.card_offDiag]
      norm_num [hi.1]

end ParallelPlanes
