-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Obstruction
public import ParallelPlanes.Proofs.TiedPair
public import ParallelPlanes.Proofs.PlanarUpper

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {C : Family 2} {P : Finset (Mark 2)} {i j : Fin 2}

private theorem mark_front (hp : IsPacking C P) {a : Mark 2} (ha : a ∈ marksAt P i) :
    a.2 ∈ frontier (C i) := by
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
  have h := hp.1 a hm
  rwa [he] at h

private theorem mark_apart (hp : IsPacking C P) {a b : Mark 2} (ha : a ∈ marksAt P i)
    (hb : b ∈ marksAt P j) (hne : i ≠ j) : Apart (C i) a.2 (C j) b.2 := by
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
  obtain ⟨hm',he'⟩ := Finset.mem_filter.mp hb
  have h := hp.2 a hm b hm' (fun heq => hne (he.symm.trans ((congrArg Prod.fst heq).trans he')))
  rw [he,he'] at h
  exact h

private theorem mark_anti (hc : Bodies C) (hp : IsPacking C P) {a b : Mark 2}
    (ha : a ∈ marksAt P i) (hb : b ∈ marksAt P i) (hne : a ≠ b) :
    AreAntipodal (C i) a.2 b.2 := by
  have ha' := mark_front hp ha
  have hb' := mark_front hp hb
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
  obtain ⟨hm',he'⟩ := Finset.mem_filter.mp hb
  apply (not_areCompatible_iff_areAntipodal (hc i) ha' hb'
    (fun heq => hne (Prod.ext (he.trans he'.symm) heq))).mp
  have h := hp.2 a hm b hm' hne
  rw [he,he'] at h
  exact h

theorem marked_obstruction (hc : Bodies C) (hp : IsPacking C P) (hne : i ≠ j)
    (hi : 3 ≤ (marksAt P i).card) (hj : 2 ≤ (marksAt P j).card) :
    Obstruction (C i) (C j) := by
  obtain ⟨c,hc',d,hd,hcd⟩ := Finset.one_lt_card.mp hj
  obtain ⟨a,ha,b,hb,hab,hpar⟩ := tied_pair hc hp hne hi hc' hd hcd
  obtain ⟨e,he,hae,hbe⟩ : ∃ e ∈ marksAt P i, a ≠ e ∧ b ≠ e := by
    by_contra h
    have hsub : marksAt P i ⊆ ({a,b} : Finset (Mark 2)) := by
      intro e he
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra! h'
      exact h ⟨e,he,h'.1.symm,h'.2.symm⟩
    have hle := Finset.card_le_card hsub
    simp [hab] at hle
    omega
  exact obstruction_of_marks (hc i) (hc j) (mark_front hp ha) (mark_front hp hb)
    (mark_front hp hc') (mark_front hp hd) (mark_anti hc hp ha hb hab)
    (mark_anti hc hp hc' hd hcd) hpar (mark_apart hp ha hc' hne) (mark_apart hp hb hd hne)
    ⟨e.2,mark_front hp he,mark_anti hc hp ha he hae,mark_anti hc hp hb he hbe,
      mark_apart hp he hc' hne,mark_apart hp he hd hne⟩

theorem pair_obstruction (hc : Bodies C) (h : 4 < simultaneous C) :
    Obstruction (C 0) (C 1) := by
  obtain ⟨P,hp,_,⟨_,_,hm⟩|⟨_,i,hi⟩⟩ := high_packing (by decide) hc h
  · exact marked_obstruction hc hp (by decide : (0 : Fin 2) ≠ 1) (hm _).ge
      (by rw [hm]; decide)
  · fin_cases i
    · exact marked_obstruction hc hp (by decide : (0 : Fin 2) ≠ 1) hi.1.ge
        (hi.2 1 (by decide)).ge
    · exact (marked_obstruction hc hp (by decide : (1 : Fin 2) ≠ 0) hi.1.ge
        (hi.2 0 (by decide)).ge).flip

end ParallelPlanes
