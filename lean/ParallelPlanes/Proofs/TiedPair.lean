-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.AxisTie
public import ParallelPlanes.Proofs.ConeLimit

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {C : Family 2} {P : Finset (Mark 2)} {i j : Fin 2}

theorem tied_pair (hC : Bodies C) (hp : IsPacking C P) (hne : i ≠ j)
    (hi : 3 ≤ (marksAt P i).card) {c d : Mark 2}
    (hc : c ∈ marksAt P j) (hd : d ∈ marksAt P j) (hcd : c ≠ d) :
    ∃ a ∈ marksAt P i, ∃ b ∈ marksAt P i, a ≠ b ∧ along (b.2-a.2) (d.2-c.2) := by
  have hc' : c ∈ P ∧ c.1 = j := Finset.mem_filter.mp hc
  have hd' : d ∈ P ∧ d.1 = j := Finset.mem_filter.mp hd
  have hu : d.2 - c.2 ≠ 0 := by
    intro h0
    exact hcd (Prod.ext (hc'.2.trans hd'.2.symm) (sub_eq_zero.mp h0).symm)
  have hlim : d.2 - c.2 ∈ closure (rays C c) ∧ -(d.2 - c.2) ∈ closure (rays C d) :=
    chord_limit hC hp hc'.1 hd'.1 (hc'.2.trans hd'.2.symm) ⟨1, zero_lt_one, one_smul ℝ _⟩
  have hsub : marksAt P i ⊆ P := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hm : ∀ a ∈ marksAt P i, ¬ CoveredAxis C a (d.2 - c.2) := by
    intro a ha hcov
    have ha' : a ∈ P ∧ a.1 = i := Finset.mem_filter.mp ha
    have hac : a ≠ c := by
      intro h
      exact hne (ha'.2.symm.trans ((congrArg Prod.fst h).trans hc'.2))
    have had : a ≠ d := by
      intro h
      exact hne (ha'.2.symm.trans ((congrArg Prod.fst h).trans hd'.2))
    unfold CoveredAxis at hcov
    rcases hcov with h1 | h2
    · exact Set.disjoint_left.mp (cone_disjoint hp ha'.1 hc'.1 hac) h1 hlim.1
    · exact Set.disjoint_left.mp (cone_disjoint hp ha'.1 hd'.1 had) h2 hlim.2
  obtain ⟨a, ha, b, hb, hab, hba⟩ :=
    axis_tie hC hp hsub hi i (fun a ha => (Finset.mem_filter.mp ha).2) hu hm
  obtain ⟨r, hr, hru⟩ : ∃ r : ℝ, 0 < r ∧ r • (d.2 - c.2) = b.2 - a.2 := hba
  refine ⟨a, ha, b, hb, hab, ?_⟩
  unfold along
  exact ⟨r⁻¹, inv_pos.mpr hr, by
    rw [← hru, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul ℝ]⟩

end ParallelPlanes
