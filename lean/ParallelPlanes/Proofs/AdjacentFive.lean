-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AdjacentNE
public import ParallelPlanes.Proofs.AdjacentSouth
public import ParallelPlanes.Proofs.MirrorSides

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A : Finset (Set Z)} {F : Set Z}

theorem works_mono {V W : Finset Z} (h : Works F V) (hs : V ⊆ W) : Works F W := by
  intro x hx
  obtain ⟨d,hd,hr⟩ := h x hx
  exact ⟨d,hs hd,hr⟩

private theorem adjacent_single (h : GridFiber F) (hn : ¬OnlyN F) (he : ¬OnlyE F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ → Works F (AdjacentRays e) := by
  rcases adjacent_types h hn he with hs|hw|⟨hn',he'⟩
  · exact adjacent_south h hs
  · have hg : GridFiber (swapF F) := grid_mirror mirror_swap h
    obtain ⟨δ,hδ,h'⟩ := adjacent_south hg (show South (swapF F) from hw)
    refine ⟨δ,hδ,fun e he1 he2 => works_mono (works_mirror mirror_swap (h' e he1 he2)) ?_⟩
    intro d hd
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    simp only [AdjacentRays,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> simp [AdjacentRays,swapD]
  · exact ⟨1,zero_lt_one,fun _ he1 he2 => adjacent_ne h hn' he' he1 he2⟩

theorem adjacent_five (h : ∀ F ∈ A, GridFiber F) (hn : ∀ F ∈ A, ¬OnlyN F)
    (he : ∀ F ∈ A, ¬OnlyE F) : FiveCover A := by
  have hu : ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ → ∀ F ∈ A, Works F (AdjacentRays e) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert F A _ ih =>
      have hh := Finset.mem_insert_self F A
      have hh' := fun {S} (hS : S ∈ A) => (show S ∈ insert F A from Finset.mem_insert.mpr (.inr hS))
      obtain ⟨δ,hδ,hd⟩ := adjacent_single (h _ hh) (hn _ hh) (he _ hh)
      obtain ⟨r,hr,hr'⟩ := ih (fun _ hS => h _ (hh' hS))
        (fun _ hS => hn _ (hh' hS)) (fun _ hS => he _ (hh' hS))
      refine ⟨min δ r,lt_min hδ hr,?_⟩
      intro e he1 he2 S hS
      rcases Finset.mem_insert.mp hS with rfl|hs
      · exact hd e he1 (le_min_iff.mp he2).1
      · exact hr' e he1 (le_min_iff.mp he2).2 S hs
  obtain ⟨e,he1,hv⟩ := hu
  refine ⟨AdjacentRays e,?_,hv e he1 le_rfl⟩
  unfold AdjacentRays
  have step (x : Z) (T : Finset Z) := Finset.card_insert_le x T
  apply (step _ _).trans
  apply Nat.succ_le_succ
  apply (step _ _).trans
  apply Nat.succ_le_succ
  apply (step _ _).trans
  apply Nat.succ_le_succ
  exact (step _ _).trans (by simp)

theorem adjacent_no_north (h : ∀ F ∈ A, GridFiber F) (hn : ∀ F ∈ A, ¬OnlyN F)
    (hwe : ¬((∃ F ∈ A, OnlyW F) ∧ ∃ F ∈ A, OnlyE F)) : FiveCover A := by
  by_cases hE : ∃ F ∈ A, OnlyE F
  · apply five_mirror mirror_h
    apply adjacent_five
    · intro F hf
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hf
      exact grid_mirror mirror_h (h D hD)
    · intro F hf
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hf
      exact fun ha => hn D hD (only_hor.2.1.mp ha)
    · intro F hf
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hf
      exact fun ha => hwe ⟨⟨D,hD,only_hor.2.2.2.mp ha⟩,hE⟩
  · exact adjacent_five h hn (fun F hf he => hE ⟨F,hf,he⟩)

theorem no_opposed (h : ∀ F ∈ A, GridFiber F)
    (hsn : ¬((∃ F ∈ A, OnlyS F) ∧ ∃ F ∈ A, OnlyN F))
    (hwe : ¬((∃ F ∈ A, OnlyW F) ∧ ∃ F ∈ A, OnlyE F)) : FiveCover A := by
  by_cases hN : ∃ F ∈ A, OnlyN F
  · apply five_mirror mirror_v
    apply adjacent_no_north
    · intro F hf
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hf
      exact grid_mirror mirror_v (h D hD)
    · intro F hf
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hf
      exact fun ha => hsn ⟨⟨D,hD,only_ver.2.1.mp ha⟩,hN⟩
    · rintro ⟨⟨F,hf,ha⟩,⟨D,hd,hb⟩⟩
      obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hd
      exact hwe ⟨⟨S,hs,only_ver.2.2.1.mp ha⟩,⟨T,ht,only_ver.2.2.2.mp hb⟩⟩
  · exact adjacent_no_north h (fun F hf hn => hN ⟨F,hf,hn⟩) hwe

end ParallelPlanes
