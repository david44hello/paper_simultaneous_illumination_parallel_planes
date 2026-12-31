-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FourthCorners
public import ParallelPlanes.Proofs.CrossingEdges
public import ParallelPlanes.Proofs.FourTransfer

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

theorem cross_nine {N : Set Z} (ha : EndRays A d) (hw : EndRays (Prod.swap '' W) e)
    (hm : CrossRays M {d,Prod.swap e,(1,1)}) (hn : IsConvexBody N)
    (hd : d.1 < 0) (hd' : 0 < d.2) : FourLists A M N W := by
  obtain ⟨u₀,v₀,hN⟩ := fourth_corners hn hd hd'
  obtain ⟨c,hc,hn'⟩ := uniform_extended hN
  obtain ⟨r,hr,ha'⟩ := uniform_end ha
  obtain ⟨s,hs,hw'⟩ := uniform_end hw
  obtain ⟨b,hb,hm'⟩ := uniform_cross hm
  let t := min r (min s (min b c)) / 2
  have hp := lt_min hr (lt_min hs (lt_min hb hc))
  have ht : 0 < t := half_pos hp
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := (show t < r ∧ t < s ∧ t < b ∧ t < c by
    simpa only [lt_min_iff] using half_lt_self hp)
  let U := insert d (horizontalPair t)
  let V := insert ((1 : ℝ),(1 : ℝ)) (insert (Prod.swap e) (verticalPair t))
  refine ⟨U,insert u₀ (insert v₀ V),?_,ha' t ht ht₁,?_,?_,?_⟩
  · have hU := Finset.card_insert_le d (horizontalPair t)
    have hV := Finset.card_insert_le (Prod.swap e) (verticalPair t)
    have hV' := Finset.card_insert_le ((1 : ℝ),(1 : ℝ)) (insert (Prod.swap e) (verticalPair t))
    have hh : (horizontalPair t).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hv : (verticalPair t).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hv₀ := Finset.card_insert_le v₀ V
    have hu₀ := Finset.card_insert_le u₀ (insert v₀ V)
    unfold U V at *
    omega
  · intro z hz
    obtain ⟨u,hu,hl⟩ := hw' t ht ht₂ _ (Set.mem_image_of_mem _ hz)
    refine ⟨Prod.swap u,?_,(swap_light (d := Prod.swap u)).mp (by simpa using hl)⟩
    simp only [horizontalPair,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp [V,verticalPair]
  · intro z hz
    obtain ⟨u,hu,hl⟩ := hm' t ht ht₃ z hz
    refine ⟨u,?_,hl⟩
    simp only [U,V,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hu ⊢
    tauto
  · intro z hz
    obtain ⟨u,hu,hl⟩ := hn' t ht ht₄ z hz
    refine ⟨u,?_,hl⟩
    simp only [U,V,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hu ⊢
    tauto

theorem cross_four {A M N W : Set Plane} (hc : CrossCharts A M W)
    (hn : IsConvexBody N) : FourLists A M N W := by
  obtain ⟨e,f,i,hef,hei,d,u,hd,ht,ha,hw,hm⟩ := hc
  exact four_transfer e f f i hef hef hei (cross_nine ha hw hm (hn.affine_image f) hd ht)

end ParallelPlanes
