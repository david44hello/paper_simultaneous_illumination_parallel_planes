-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AxisTie
public import ParallelPlanes.Proofs.GenericRay

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma mark_info {i : Fin t} {a : Mark t} (ha : a ∈ marksAt P i) :
    a ∈ P ∧ a.1 = i := by
  unfold marksAt at ha
  exact Finset.mem_filter.mp ha

private lemma unique_lit (hp : IsPacking C P) {a b : Mark t}
    (ha : a ∈ P) (hb : b ∈ P) {u : Plane}
    (hua : u ∈ rays C a) (hub : u ∈ rays C b) : a = b := by
  by_contra hab
  exact hp.2 a ha b hb hab ⟨u, hua, hub⟩

theorem misses_two (hc : Bodies C) (hp : IsPacking C P) {u : Plane}
    (hu : u ≠ 0) (ha : avoids P u) (i : Fin t) :
    ((marksAt P i).filter fun a => ¬ CoveredAxis C a u).card ≤ 2 := by
  let T := (marksAt P i).filter fun a => ¬ CoveredAxis C a u
  have hT : ∀ a ∈ T, a ∈ P ∧ a.1 = i := by
    intro a hat
    exact mark_info (Finset.mem_filter.mp hat).1
  have ht : T ⊆ P := by
    intro a hat
    exact (hT a hat).1
  have hi : ∀ a ∈ T, a.1 = i := by
    intro a hat
    exact (hT a hat).2
  have hm : ∀ a ∈ T, ¬ CoveredAxis C a u := by
    intro a hat
    exact (Finset.mem_filter.mp hat).2
  change T.card ≤ 2
  by_contra h
  have hs : 3 ≤ T.card := by omega
  obtain ⟨a, hat, b, hbt, hab, hal⟩ := axis_tie hc hp ht hs i hi hu hm
  exact ha a (ht hat) b (ht hbt) hab ((hi a hat).trans (hi b hbt).symm) hal

private lemma opposite_in_three (hc : Bodies C) (hp : IsPacking C P)
    (i : Fin t) (S : Finset (Mark t)) (hs : S ⊆ marksAt P i) (hcard : 3 ≤ S.card)
    {a : Mark t} (ha : a ∈ P) (hout : a ∉ S)
    {u : Plane} (hl : u ∈ rays C a) (hu : u ≠ 0) (hav : avoids P u) :
    ∃ b ∈ S, -u ∈ rays C b := by
  by_contra hn
  have hsub : S ⊆ (marksAt P i).filter (fun b => ¬ CoveredAxis C b u) := by
    intro b hb
    refine Finset.mem_filter.mpr ⟨hs hb, ?_⟩
    intro hcov
    rcases hcov with hpos | hneg
    · have heq : b = a := unique_lit hp (mark_info (hs hb)).1 ha hpos hl
      exact hout (heq ▸ hb)
    · exact hn ⟨b, hb, hneg⟩
  have hle := (Finset.card_le_card hsub).trans (misses_two hc hp hu hav i)
  omega

private lemma other_marks_le_three (hc : Bodies C) (hp : IsPacking C P)
    (i : Fin t) (S : Finset (Mark t)) (hs : S ⊆ marksAt P i)
    {a : Mark t} (ha : a ∈ P) (hout : a ∉ S) :
    S.card ≤ 3 := by
  by_contra h
  obtain ⟨u, hl, hu, hav⟩ := generic_lit hc hp ha
  obtain ⟨b, hb, hub⟩ :=
    opposite_in_three hc hp i S hs (by omega) ha hout hl hu hav
  have hsub : S.erase b ⊆ marksAt P i := by
    intro x hx
    exact hs (Finset.mem_of_mem_erase hx)
  have hcard : 3 ≤ (S.erase b).card := by
    rw [Finset.card_erase_of_mem hb]
    omega
  have hout' : a ∉ S.erase b := by
    intro ha'
    exact hout (Finset.mem_of_mem_erase ha')
  obtain ⟨c, hc', huc⟩ :=
    opposite_in_three hc hp i (S.erase b) hsub hcard ha hout' hl hu hav
  have heq : c = b :=
    unique_lit hp (mark_info (hsub hc')).1 (mark_info (hs hb)).1 huc hub
  exact (Finset.mem_erase.mp hc').1 heq

theorem no_four (hc : Bodies C) (hp : IsPacking C P) (hbig : 5 ≤ P.card) (i : Fin t) :
    (marksAt P i).card ≤ 3 := by
  by_contra h
  have hsub : P ⊆ marksAt P i := by
    intro a ha
    by_contra hout
    exact h (other_marks_le_three hc hp i (marksAt P i) (by
      intro x hx
      exact hx) ha hout)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have herase : P.erase a ⊆ marksAt P i := by
    intro x hx
    exact hsub (Finset.mem_of_mem_erase hx)
  have hle := other_marks_le_three hc hp i (P.erase a) herase ha
    (Finset.notMem_erase a P)
  rw [Finset.card_erase_of_mem ha] at hle
  omega

theorem no_two_triples (hc : Bodies C) (hp : IsPacking C P)
    (i j : Fin t) (hne : i ≠ j) (hi : 3 ≤ (marksAt P i).card) (hj : 3 ≤ (marksAt P j).card) :
    P.card ≤ 6 := by
  by_contra h
  have hbig : 5 ≤ P.card := by omega
  have hi' := no_four hc hp hbig i
  have hj' := no_four hc hp hbig j
  have hsub : P ⊆ marksAt P i ∪ marksAt P j := by
    intro a ha
    by_contra hout
    have houti : a ∉ marksAt P i := by
      intro hai
      exact hout (Finset.mem_union.mpr (Or.inl hai))
    have houtj : a ∉ marksAt P j := by
      intro haj
      exact hout (Finset.mem_union.mpr (Or.inr haj))
    obtain ⟨u, hl, hu, hav⟩ := generic_lit hc hp ha
    obtain ⟨b, hb, hub⟩ :=
      opposite_in_three hc hp i (marksAt P i) (by
        intro x hx
        exact hx) hi ha houti hl hu hav
    obtain ⟨c, hc', huc⟩ :=
      opposite_in_three hc hp j (marksAt P j) (by
        intro x hx
        exact hx) hj ha houtj hl hu hav
    have heq : b = c :=
      unique_lit hp (mark_info hb).1 (mark_info hc').1 hub huc
    exact hne ((mark_info hb).2.symm.trans
      ((congrArg Prod.fst heq).trans (mark_info hc').2))
  have hle := (Finset.card_le_card hsub).trans
    (Finset.card_union_le (marksAt P i) (marksAt P j))
  omega

theorem external_not_opposite (hc : Bodies C) (hp : IsPacking C P) {i : Fin t}
    (hi : 3 ≤ (marksAt P i).card) :
    ∀ a ∈ packedExcept P i, ∀ b ∈ packedExcept P i, ∀ u ∈ rays C a, -u ∉ rays C b := by
  intro a ha b hb u hua hub
  unfold packedExcept at ha hb
  have ha' : a ∈ P ∧ a.1 ≠ i := Finset.mem_filter.mp ha
  have hb' : b ∈ P ∧ b.1 ≠ i := Finset.mem_filter.mp hb
  let W : Set Plane := rays C a ∩ (fun v : Plane => -v) ⁻¹' rays C b
  have hoa : IsOpen (rays C a) := isOpen_illuminating_dirs (C a.1) a.2
  have hob : IsOpen (rays C b) := isOpen_illuminating_dirs (C b.1) b.2
  have ho : IsOpen W := hoa.inter (hob.preimage continuous_neg)
  have hw : W.Nonempty := ⟨u, hua, hub⟩
  obtain ⟨v, hv, hv0, hav⟩ := generic_ray P ho hw
  have hva : v ∈ rays C a := hv.1
  have hvb : -v ∈ rays C b := hv.2
  have hout : a ∉ marksAt P i := by
    intro hai
    exact ha'.2 (mark_info hai).2
  obtain ⟨c, hc', hvc⟩ :=
    opposite_in_three hc hp i (marksAt P i) (by
      intro x hx
      exact hx) hi ha'.1 hout hva hv0 hav
  have heq : b = c := unique_lit hp hb'.1 (mark_info hc').1 hvb hvc
  exact hb'.2 ((congrArg Prod.fst heq).trans (mark_info hc').2)

end ParallelPlanes
