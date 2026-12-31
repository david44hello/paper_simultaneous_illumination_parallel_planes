-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PlanarEquality
public import ParallelPlanes.Proofs.PlanarBasic
public import ParallelPlanes.Proofs.PackShape
public import ParallelPlanes.Proofs.PairCount
public import ParallelPlanes.Proofs.ArcsSpace
public import ParallelPlanes.Proofs.NoBoxTriple
public import ParallelPlanes.Proofs.NoBoxPair

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t}

theorem high_packing (ht : 2 ≤ t) (hc : Bodies C) (h : 2*t < simultaneous C) :
    ∃ P, IsPacking C P ∧ P.card = simultaneous C ∧
      ((t = 2 ∧ P.card = 6 ∧ ∀ i, (marksAt P i).card = 3) ∨
       (P.card = 2*t+1 ∧ ∃ i, FilledTriple P i)) := by
  obtain ⟨hle,P,hp,hcard⟩ := packing_bound hc
  have hbig := (packing_criterion (by omega) hc (k := 2*t) (by omega)).mp h
  have hge := (packing_criterion (by omega) hc (k := packing C) (by omega)).not.mpr
    (lt_irrefl (packing C))
  exact ⟨P,hp,by omega,pack_shape ht (by omega) (no_four hc hp (by omega))
    (no_two_triples hc hp)⟩

theorem planar_upper (ht : 1 ≤ t) (hc : Bodies C) : simultaneous C ≤ planarValue t := by
  by_cases ht' : t = 1
  · subst t
    exact (planar_bound hc).1.trans (by rw [planar_one]; decide)
  by_cases h : 2*t < simultaneous C
  · obtain ⟨P,hp,he,⟨h2,h6,_⟩|⟨hcard,i,hi⟩⟩ := high_packing (by omega) hc h
    · unfold planarValue
      split_ifs <;> omega
    · have hbound := at_most_six hc hp hi
      rw [cards_except hi] at hbound
      unfold planarValue
      split_ifs <;> omega
  · unfold planarValue
    split_ifs <;> omega

theorem planar_box (ht : 2 ≤ t) (hc : Bodies C) (hb : ∃ i, IsParallelotope (C i)) :
    simultaneous C ≤ 2*t := by
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ : ∃ k : Fin t, k ≠ j := by
    by_cases he : j.val = 0
    · exact ⟨⟨1,by omega⟩,by intro hh; have := congrArg Fin.val hh; simp [he] at this⟩
    · exact ⟨⟨0,by omega⟩,by intro hh; exact he (congrArg Fin.val hh.symm)⟩
  by_contra! h
  obtain ⟨P,hp,_,⟨_,_,ha⟩|⟨_,i,hi⟩⟩ := high_packing ht hc h
  · exact no_box_triple hc hp (ha j) (by rw [ha k]; decide) hk hj
  · by_cases he : j = i
    · subst i
      exact no_box_triple hc hp hi.1 (hi.2 k hk).ge hk hj
    · exact no_box_pair hc hp hi.1.ge (hi.2 j he).ge he hj

theorem high_angle (ht : 3 ≤ t) (hc : Bodies C) (h : 2*t < simultaneous C)
    {φ : ℝ} (hφ : 0 < φ) (hm : φ ≤ 90) (ha : ∀ i, HasMinLightAngle (C i) φ) :
    2 * ((2*(t-1) : ℕ) : ℝ) * φ ≤ 360 := by
  obtain ⟨P,hp,_,⟨h2,_⟩|⟨_,i,hi⟩⟩ := high_packing (by omega) hc h
  · omega
  · rw [← cards_except hi]
    exact external_arcs_length hp hφ hm ha (Finset.filter_subset _ _)
      (external_not_opposite hc hp hi.1.ge)

end ParallelPlanes
