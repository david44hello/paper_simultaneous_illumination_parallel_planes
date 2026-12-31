-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Degenerate
public import ParallelPlanes.Proofs.ProjectionBase

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

/-- The target consists of extreme points over the selected set of locations. -/
def SiteCover (P : Project n) (K : Set (Euc (n+2))) (S : Set (Euc n)) (m : ℕ) :=
  ∃ U : Finset (Euc (n+2)), U.card ≤ m ∧
    ∀ x ∈ K.extremePoints ℝ, P x ∈ S → ∃ u ∈ U, Illuminates K u x

theorem cover_union {S T : Set (Euc n)} {j k : ℕ} (hs : SiteCover P K S j) (ht : SiteCover P K T k) :
    SiteCover P K (S ∪ T) (j+k) := by
  obtain ⟨U,hu,hl⟩ := hs
  obtain ⟨V,hv,hr⟩ := ht
  refine ⟨U ∪ V,(Finset.card_union_le _ _).trans (add_le_add hu hv),?_⟩
  intro x hx hp
  rcases hp with hpu | hpv
  · obtain ⟨u,hu',hx'⟩ := hl x hx hpu
    exact ⟨u, Finset.mem_union_left _ hu', hx'⟩
  · obtain ⟨v,hv',hx'⟩ := hr x hx hpv
    exact ⟨v, Finset.mem_union_right _ hv', hx'⟩

theorem cover_iUnion {ι : Type} [Fintype ι] {G : ι → Set (Euc n)} {m : ι → ℕ}
    (h : ∀ i, SiteCover P K (G i) (m i)) : SiteCover P K (⋃ i, G i) (∑ i, m i) := by
  unfold SiteCover at h
  choose U hu hl using h
  refine ⟨Finset.univ.biUnion U, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hu i),?_⟩
  intro x hx hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
  obtain ⟨v,hv,hx'⟩ := hl i x hx hi
  exact ⟨v,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩,hx'⟩

theorem small_sites (h : FiniteProjection P K B) (j : ℕ) (hj : j ≤ 1) :
    SiteCover P K (sites P K j) ((j+1)*(sites P K j).ncard) := by
  have hf : (sites P K j).Finite := h.2.2.2.subset (fun _ ha => ha.1)
  let S := sites P K j
  letI : Fintype S := hf.fintype
  have one (p : S) : SiteCover P K {p.val} (j+1) := by
    have hp : fiberDim (r := 2) P K p.val = j := p.2.2
    obtain ⟨ht,htc⟩ := degenerate_fiber P h.2.1 (hp.le.trans hj)
    let T := {x ∈ K.extremePoints ℝ | P x = p.val}
    have hsub : T ⊆ K := fun _ ha => ha.1.1
    obtain ⟨U,hu⟩ := exists_finset_illuminates_subset h.2.1 hsub
    choose! u hv hl using hu
    refine ⟨ht.toFinset.image u,Finset.card_image_le.trans ?_,?_⟩
    · rw [← Set.ncard_coe_finset, ht.coe_toFinset, ← hp]
      exact htc
    · intro x hx he
      have hx' : x ∈ T := ⟨hx,he⟩
      exact ⟨u x,Finset.mem_image_of_mem _ (ht.mem_toFinset.mpr hx'),hl x hx'⟩
  have hall := cover_iUnion (G := fun p : S => {p.val}) (m := fun _ => j+1) one
  have heq : (⋃ p : S, {p.val}) = S := by
    ext p
    simp
  rw [heq,Finset.sum_const,Finset.card_univ,smul_eq_mul, mul_comm] at hall
  rw [Set.fintypeCard_eq_ncard] at hall
  exact hall

theorem cover_bound (h : FiniteProjection P K B) {m : ℕ} (hu : SiteCover P K (sites P K 2) m) :
    illuminationNumber K ≤ 2 * (sites P K 1).ncard + (sites P K 0).ncard + m := by
  have h0 := small_sites h 0 (by decide)
  have h1 := small_sites h 1 (by decide)
  simp only [zero_add,one_mul] at h0
  obtain ⟨U,hU,hl⟩ := cover_union (cover_union h1 h0) hu
  refine (illuminationNumber_le_of_illuminates_extremePoints h.2.1 (U := U) ?_).trans hU
  intro x hx
  apply hl x hx
  have he : P x ∈ locations P K := ⟨x,hx,rfl⟩
  have hd := projection_fiberDim_le h (P x)
  change (P x ∈ sites P K 1 ∨ P x ∈ sites P K 0) ∨ P x ∈ sites P K 2
  unfold sites
  simp only [Set.mem_setOf_eq, he, true_and]
  omega

end ParallelPlanes
