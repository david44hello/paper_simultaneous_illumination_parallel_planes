-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OneExtra
public import ParallelPlanes.Proofs.SiteSum
public import ParallelPlanes.Proofs.AccountFinish

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

theorem cover_by_cost (h : FiniteProjection P K B) {p : Euc n} :
    SiteCover P K {p} (cost P K p) := by
  obtain ⟨U,hu,hl⟩ := exists_minLights_attained h.2.1
    (show fiber (r := 2) P K p ⊆ K from fun _ hx => hx.1)
  exact ⟨U,hu.le,fun x hx he => hl x ⟨hx.1,he⟩⟩

theorem unsaturated_bound (h : FiniteProjection P K B)
    (hs : ∀ p ∈ locations P K, cost P K p ≤ 3) :
    illuminationNumber K ≤ 3*(locations P K).ncard := by
  have hh := site_sum (P := P) (K := K) (m := 3) h.2.2.2.toFinset
    (fun p hp => site_increase (cover_by_cost h) (hs p ((Set.Finite.mem_toFinset _).mp hp)))
  have he : h.2.2.2.toFinset.card = (locations P K).ncard := by
    rw [← Set.ncard_coe_finset,h.2.2.2.coe_toFinset]
  rw [h.2.2.2.coe_toFinset,he] at hh
  exact whole_cover h.2.1 hh

/-- The non-parallelotope branch of Theorem 1.4(d) in dimensions
n ≥ 3. Any obstruction at two extra sites requires both a saturated
location and a base attaining the largest possible illumination number. -/
theorem two_extra_obstruction (hn : 3 ≤ n) (h : FiniteProjection P K B)
    (hc : (locations P K).ncard ≤ 2^n+2) (hnp : ¬IsParallelotope B)
    (hg : 4*2^n ≤ illuminationNumber K) :
    (locations P K).ncard = 2^n+2 ∧ illuminationNumber B = 2^n-1 ∧
      4*2^n < budget P K B ∧ ¬IsParallelotope K ∧ ∃ p ∈ locations P K, 4 ≤ cost P K p := by
  have : NeZero n := ⟨by omega⟩
  have h8 : 8 ≤ 2^n := (show 8 = 2^3 by decide).le.trans (Nat.pow_le_pow_right (by decide) hn)
  have hsize : (locations P K).ncard = 2^n+2 := by
    by_contra hh
    have := (one_extra (by omega) h (by omega)).2 hnp
    omega
  have hnK : ¬ IsParallelotope K := by
    intro hp
    have := box_gap h hp
    omega
  have hbud : 4*2^n < budget P K B := by
    have he : 2^(n+2) = 4*2^n := by rw [pow_add]; ring
    by_contra! h'
    have hk := projection_rigidity (by omega) h (.inl (h'.trans he.ge))
    exact hnK (hk.2.mp (le_antisymm hk.1 (he.le.trans hg)))
  have hB := projected_base_bound (by omega) h hc hnp
  have hbb := budget_le h
  refine ⟨hsize,by omega,hbud,hnK,?_⟩
  by_contra! hx
  have hs := unsaturated_bound h (fun p hp => Nat.le_of_lt_succ (hx _ hp))
  omega

end ParallelPlanes
