-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FourthBand
public import ParallelPlanes.Proofs.ParallelSeven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

variable {N : Set Z} {b T H k m s : ℝ}

theorem band_nine (hm : Band M T H) (hn : InnerBand N b)
    (ha : Cap A 1 h l r) (hw : Cap W 1 k m s)
    (hl : 0 ≤ l) (hr : r < 1) (hm' : 0 < m) (hs : s ≤ 1) : FourLists A M N W := by
  obtain ⟨δ,hδ,hN⟩ := inner_pair hn
  obtain ⟨t,q,ht,htδ,he,he',hh⟩ := band_tilts hm ha hw hl hr hm' hs hδ
  obtain ⟨a₁,ha₁,hA⟩ := uniform_end he
  obtain ⟨a₂,ha₂,hW⟩ := uniform_end he'
  obtain ⟨a₃,ha₃,hM⟩ := uniform_endpoints hh
  obtain ⟨a₄,ha₄,hN'⟩ := uniform_endpoints (hN t ht htδ)
  let u := min a₁ (min a₂ (min a₃ a₄)) / 2
  have hu := lt_min ha₁ (lt_min ha₂ (lt_min ha₃ ha₄))
  have hp : 0 < u := half_pos hu
  obtain ⟨h1,h2,h3,h4⟩ := (show u < a₁ ∧ u < a₂ ∧ u < a₃ ∧ u < a₄ by
    simpa only [lt_min_iff] using half_lt_self hu)
  let D := horizontalPair u
  let U := insert (t,1) D
  let V := insert (-t,1) D
  let R := insert q V
  let S := insert (t,-1) R
  let F := insert (-t,-1) S
  refine ⟨U,F,?_,hA _ hp h1,?_,?_,?_⟩
  · have hD : D.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hU : U.card ≤ D.card+1 := Finset.card_insert_le _ _
    have hV : V.card ≤ D.card+1 := Finset.card_insert_le _ _
    have hR : R.card ≤ V.card+1 := Finset.card_insert_le _ _
    have hS : S.card ≤ R.card+1 := Finset.card_insert_le _ _
    have hF : F.card ≤ S.card+1 := Finset.card_insert_le _ _
    omega
  · intro z hz
    obtain ⟨v,hv,hv'⟩ := hW _ hp h2 z hz
    exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)),hv'⟩
  · intro z hz
    obtain ⟨v,hv,hv'⟩ := hM _ hp h3 z hz
    refine ⟨v,?_,hv'⟩
    simp only [U,F,S,R,V,D,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hv ⊢
    tauto
  · intro z hz
    obtain ⟨v,hv,hv'⟩ := hN' _ hp h4 z hz
    refine ⟨v,?_,hv'⟩
    simp only [U,F,S,R,V,D,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hv ⊢
    tauto

end ParallelPlanes
