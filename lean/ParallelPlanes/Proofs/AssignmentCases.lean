-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LineCases

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w : Euc n}

def CriticalEnds (P : Project n) (K : Set (Euc (n+2))) (B : Set (Euc n))
    (p v w : Euc n) : Prop :=
  p ∈ locations P K \ vertSet B ∧ v ∈ vertSet B ∧ w ∈ vertSet B ∧ v ≠ w ∧
  p ∈ openSegment ℝ v w ∧ ¬ AreCompatible B v w ∧
  p ∈ sites P K 2 ∧ v ∈ sites P K 2 ∧ w ∈ sites P K 2 ∧
  SiteCover P K {v} 3 ∧ SiteCover P K {w} 3 ∧ ¬ SiteCover P K {p,v,w} 7

theorem line_reduction [NeZero n] (h : FiniteProjection P K B)
    (hp : p ∈ locations P K \ vertSet B) (hv : v ∈ vertSet B) (hw : w ∈ vertSet B)
    (hne : v ≠ w) (hs : p ∈ openSegment ℝ v w) :
    Account P K {p,v,w} 8 ∨ CriticalEnds P K B p v w := by
  have hpv : p ≠ v := fun he => hp.2 (he.symm ▸ hv)
  have hpw : p ≠ w := fun he => hp.2 (he.symm ▸ hw)
  have hs' : p ∈ openSegment ℝ w v := by rwa [openSegment_symm]
  by_cases hm : SiteCover P K {p,v,w} 7
  · exact .inl (line_easy hm)
  by_cases hd : v ∈ sites P K 2
  case neg => exact .inl (line_minor h hp.1 hv hw hs hne hpv hpw hd)
  by_cases hd' : w ∈ sites P K 2
  case neg =>
    rw [Set.pair_comm v w]
    exact .inl (line_minor h hp.1 hw hv hs' hne.symm hpw hpv hd')
  have hdp : p ∈ sites P K 2 := ⟨hp.1,le_antisymm (projection_fiberDim_le h p)
    (hd.2.ge.trans (span_ray h hw.1 hs))⟩
  have hinc : ¬ AreCompatible B v w := fun hu => hm (line_three h hdp hd hd' hne hpv hpw hs hu)
  by_cases hv3 : SiteCover P K {v} 3
  case neg => exact .inl (line_four h hdp hd hd' hv hw hne hpv hpw hs hv3)
  by_cases hw3 : SiteCover P K {w} 3
  case neg =>
    rw [Set.pair_comm v w]
    exact .inl (line_four h hdp hd' hd hw hv hne.symm hpw hpv hs' hw3)
  exact .inr ⟨hp,hv,hw,hne,hs,hinc,hdp,hd,hd',hv3,hw3,hm⟩

/-- Combine the local budgets, leaving only two-vertex assignments
with full sections and a possible obstruction at both ends to test. -/
theorem assignment_cases (hn : 1 ≤ n) (h : FiniteProjection P K B)
    (A : Euc n → Finset (Euc n))
    (ha : ∀ p ∈ locations P K \ vertSet B, (A p : Set (Euc n)) ⊆ vertSet B ∧
      ((∃ v w, v ≠ w ∧ A p = {v, w} ∧ p ∈ openSegment ℝ v w) ∨
        ((A p).card = 3 ∧ (A p : Set (Euc n)) ⊆ minExposedFace B p)))
    (hd : (locations P K \ vertSet B).Pairwise (fun p q => Disjoint (A p) (A q)))
    (hl : ∀ p v w, A p = {v,w} → ¬ CriticalEnds P K B p v w) :
    illuminationNumber K ≤ 4*(vertSet B).ncard ∧
    (illuminationNumber K = 4*(vertSet B).ncard →
      ∃ X, antipodes K X ∧ X.card = 4*(vertSet B).ncard) ∧
    ((vertSet B).ncard ≤ 2^n → HadwigerBound K) := by
  have : NeZero n := ⟨by omega⟩
  have hl' (p) (hp : p ∈ locations P K \ vertSet B) :
      Account P K (insert p (A p : Set (Euc n))) (4*(A p).card) := by
    obtain ⟨hsub,⟨v,w,hne,he,hs⟩|⟨hc,hf⟩⟩ := ha p hp
    · rw [he] at hsub ⊢
      have hv := hsub (Finset.mem_insert_self _ _)
      have hw := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simpa [hne] using (line_reduction h hp hv hw hne hs).resolve_right (hl p v w he)
    · exact triple_assignment hn h (projected_vertices h).1 hp hc hsub hf
  obtain ⟨hu,he,hb⟩ := account_finish h.2.1 (assignment_sum hn h A (fun p hp => (ha p hp).1) hd hl')
  exact ⟨hu,he,fun hc => hb (by rw [pow_add]; norm_num; omega)⟩

end ParallelPlanes
