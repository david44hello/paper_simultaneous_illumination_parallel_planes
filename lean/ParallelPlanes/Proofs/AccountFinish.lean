-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Accounts
public import ParallelPlanes.Proofs.Rigidity

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}
  {S : Set (Euc n)} {m : ℕ}

theorem whole_cover (hk : IsConvexBody K) (hc : SiteCover P K (locations P K) m) :
    illuminationNumber K ≤ m := by
  obtain ⟨U,hu,hl⟩ := hc
  exact (illuminationNumber_le_of_illuminates_extremePoints hk (U := U)
    (fun x hx => hl x hx ⟨x,hx,rfl⟩)).trans hu

theorem reserve_antipodes (hk : IsConvexBody K) {A : Finset (Euc (n+2))}
    (hr : Reserve P K (locations P K) A) (he : illuminationNumber K = A.card) :
    antipodes K A := by
  refine ⟨fun x hx => (hr.1 x hx).1,?_⟩
  rintro x hx y hy hne ⟨u,hux,huy⟩
  obtain ⟨U,T,hc,hs,hx',hy',hl⟩ := hr.2 x y ⟨u,hux,huy⟩
  have hsub : (T : Set (Euc (n+2))) ⊆ K := fun z hz => (hr.1 z (hs hz)).1
  obtain ⟨D,hD⟩ := exists_finset_illuminates_subset hk hsub
  choose! f hf hfl using hD
  let g (z : Euc (n+2)) := if z = x ∨ z = y then u else f z
  have hg (z : Euc (n+2)) (hz : z ∈ T) : Illuminates K (g z) z := by
    unfold g
    split
    · rename_i h
      rcases h with rfl|rfl <;> assumption
    · exact hfl z hz
  have hu : illuminationNumber K ≤ (U ∪ T.image g).card := by
    apply illuminationNumber_le_of_illuminates_extremePoints hk
    intro z hz
    rcases hl z ⟨hz,z,hz,rfl⟩ with hzt|⟨v,hv,hvz⟩
    · exact ⟨g z,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hzt),hg z hzt⟩
    · exact ⟨v,Finset.mem_union_left _ hv,hvz⟩
  have hge := hu.trans (Finset.card_union_le _ _)
  have he' : (T.image g).card = T.card := le_antisymm Finset.card_image_le (by omega)
  exact hne (Finset.card_image_iff.mp he' (hx' hx) (hy' hy) (by simp [g]))

theorem account_finish (hk : IsConvexBody K) (hc : Account P K (locations P K) m) :
    illuminationNumber K ≤ m ∧
    (illuminationNumber K = m → ∃ X, antipodes K X ∧ X.card = m) ∧
    (m ≤ 2^(n+2) → HadwigerBound K) := by
  have hu := whole_cover hk hc.1
  have ha (he : illuminationNumber K = m) : ∃ X, antipodes K X ∧ X.card = m := by
    rcases hc.2 with ⟨j,hj,hcover⟩|⟨A,hr,he'⟩
    · exact (hj.not_ge (he ▸ whole_cover hk hcover)).elim
    · exact ⟨A,reserve_antipodes hk hr (he.trans he'.symm),he'⟩
  exact ⟨hu,ha,fun hm => rigid_bound (by omega) hk m hm hu ha⟩

end ParallelPlanes
