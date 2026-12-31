-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.Proofs.ConeLimit
public import ParallelPlanes.Proofs.BoxSelect
public import ParallelPlanes.Proofs.QuadAvoid
public import ParallelPlanes.Proofs.NoFlat
public import ParallelPlanes.Proofs.TripleGeneric

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma neg_mem_opposite_quad {L : Plane ≃ₗ[ℝ] Plane} {s r : Quadrant}
    (h : ¬ ∃ k, s k = r k) {u : Plane} (hu : u ∈ quad L s) :
    -u ∈ quad L r := by
  have hsign : ∀ p q : Bool, p ≠ q → signVal q = -signVal p := by
    intro p q
    cases p <;> cases q <;> simp [signVal]
  intro k
  have hk : s k ≠ r k := fun he => h ⟨k, he⟩
  rw [map_neg, hsign _ _ hk]
  change 0 < -signVal (s k) * (-(L u k))
  rw [neg_mul_neg]
  exact hu k

private lemma no_common_halfspace (hc : Bodies C) (hp : IsPacking C P)
    {i : Fin t} (hi : 3 ≤ (marksAt P i).card)
    (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ a ∈ marksAt P i, ∀ u ∈ rays C a, f u ≤ 0) : False := by
  have hclosed : IsClosed {u : Plane | f u ≤ 0} :=
    isClosed_le f.continuous_of_finiteDimensional continuous_const
  have hcl : ∀ a ∈ marksAt P i,
      closure (rays C a) ⊆ {u : Plane | f u ≤ 0} := by
    intro a ha
    apply closure_minimal _ hclosed
    intro u hu
    exact h a ha u hu
  apply no_flat_triple hc hp hi f hf
  intro a ha b hb
  have hca := hcl a ha
  have hcb := hcl b hb
  simp only [marksAt, Finset.mem_filter] at ha hb
  have hch := chord_limit hc hp ha.1 hb.1 (ha.2.trans hb.2.symm)
    (u := b.2 - a.2) ⟨1, one_pos, one_smul ℝ _⟩
  have h₁ : f (b.2 - a.2) ≤ 0 := hca hch.1
  have h₂ : f (-(b.2 - a.2)) ≤ 0 := hcb hch.2
  rw [map_neg] at h₂
  have hz : f (b.2 - a.2) = 0 := le_antisymm h₁ (neg_nonpos.mp h₂)
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

theorem no_box_pair (hc : Bodies C) (hp : IsPacking C P) {i j : Fin t}
    (hi : 3 ≤ (marksAt P i).card) (hj : 2 ≤ (marksAt P j).card)
    (hne : j ≠ i) (hb : IsParallelotope (C j)) : False := by
  obtain ⟨L, s, hs⟩ := box_select hc hp hb
  obtain ⟨a, ha, b, hb', hab⟩ :=
    Finset.one_lt_card.mp (show 1 < (marksAt P j).card from hj)
  have hsne : s a ≠ s b := fun he => hab (hs.1 ha hb' he)
  have hout : ∀ z ∈ marksAt P j, z ∈ packedExcept P i := by
    intro z hz
    simp only [marksAt, Finset.mem_filter] at hz
    simp only [packedExcept, Finset.mem_filter]
    exact ⟨hz.1, fun he => hne (hz.2.symm.trans he)⟩
  obtain ⟨u, hu⟩ := quad_nonempty L (s a)
  have hagree : ∃ k, s a k = s b k := by
    by_contra hop
    have hneg : -u ∈ quad L (s b) := neg_mem_opposite_quad hop hu
    exact external_not_opposite hc hp hi a (hout a ha) b (hout b hb')
      u (hs.2 a ha hu) (hs.2 b hb' hneg)
  obtain ⟨k, hk⟩ := hagree
  have hd : ∀ x ∈ marksAt P i, ∀ y ∈ marksAt P j,
      Disjoint (rays C x) (quad L (s y)) := by
    intro x hx y hy
    have hy' := hout y hy
    simp only [marksAt, Finset.mem_filter] at hx
    simp only [packedExcept, Finset.mem_filter] at hy'
    have hxy : x ≠ y := by
      rintro rfl
      exact hy'.2 hx.2
    apply Set.disjoint_left.mpr
    intro v hv hw
    exact hp.2 x hx.1 y hy'.1 hxy ⟨v, hv, hs.2 y hy hw⟩
  let coord : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => x k
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  let f : Plane →ₗ[ℝ] ℝ :=
    signVal (s a k) • (coord.comp L.toLinearMap)
  have hf : f ≠ 0 := by
    have hpos : 0 < f u := hu k
    intro he
    rw [he] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  apply no_common_halfspace hc hp hi f hf
  intro x hx v hv
  have ho : IsOpen (rays C x) :=
    isOpen_illuminating_dirs (C x.1) x.2
  exact quad_avoided_pair ho (hd x hx a ha) (hd x hx b hb') hsne hk hv

end ParallelPlanes
