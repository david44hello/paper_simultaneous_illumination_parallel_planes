-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma chord_limit_one (hc : Bodies C) (hp : IsPacking C P)
    {a b : Mark t} (ha : a ∈ P) (hb : b ∈ P) (hi : a.1 = b.1)
    {u : Plane} (hu : along u (b.2 - a.2)) :
    u ∈ closure (rays C a) := by
  obtain ⟨r, hr, hru⟩ := hu
  have ha' := hp.1 a ha
  rw [(hc a.1).frontier_eq_sdiff] at ha'
  have hb' : b.2 ∈ closure (interior (C a.1)) := by
    rw [(hc a.1).closure_interior_eq, hi]
    exact (hc b.1).frontier_subset (hp.1 b hb)
  let f : Plane → Plane := fun z => r⁻¹ • (z - a.2)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hsub : interior (C a.1) ⊆ f ⁻¹' closure (rays C a) := by
    intro z hz
    change f z ∈ closure (rays C a)
    apply subset_closure
    change Illuminates (C a.1) (r⁻¹ • (z - a.2)) a.2
    apply illuminates_smul_pos (inv_pos.mpr hr)
    refine ⟨sub_ne_zero.mpr ?_, 1, one_pos, ?_⟩
    · intro h
      apply ha'.2
      rw [← h]
      exact hz
    · rw [one_smul, add_comm, sub_add_cancel]
      exact hz
  have hlim : f b.2 ∈ closure (rays C a) :=
    (closure_minimal hsub (isClosed_closure.preimage hf)) hb'
  change r⁻¹ • (b.2 - a.2) ∈ closure (rays C a) at hlim
  rw [← hru, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hlim
  exact hlim

theorem chord_limit (hc : Bodies C) (hp : IsPacking C P)
    {a b : Mark t} (ha : a ∈ P) (hb : b ∈ P) (hi : a.1 = b.1)
    {u : Plane} (hu : along u (b.2 - a.2)) :
    u ∈ closure (rays C a) ∧ -u ∈ closure (rays C b) := by
  refine ⟨chord_limit_one hc hp ha hb hi hu, ?_⟩
  apply chord_limit_one hc hp hb ha hi.symm
  obtain ⟨r, hr, hru⟩ := hu
  refine ⟨r, hr, ?_⟩
  rw [smul_neg, hru, neg_sub]

theorem cone_disjoint (hp : IsPacking C P) {a b : Mark t} (ha : a ∈ P) (hb : b ∈ P)
    (hne : a ≠ b) : Disjoint (rays C a) (closure (rays C b)) := by
  have hopen : IsOpen (rays C a) :=
    isOpen_illuminating_dirs (C a.1) a.2
  have hsub : rays C b ⊆ (rays C a)ᶜ := by
    intro u hub hua
    exact hp.2 a ha b hb hne ⟨u, hua, hub⟩
  have hcl : closure (rays C b) ⊆ (rays C a)ᶜ :=
    closure_minimal hsub hopen.isClosed_compl
  exact Set.disjoint_left.mpr fun _ hua hub => hcl hub hua

end ParallelPlanes
