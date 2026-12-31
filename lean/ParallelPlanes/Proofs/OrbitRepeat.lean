-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Orbit
public import ParallelPlanes.Proofs.ThreePass
public import ParallelPlanes.Proofs.ArcTrace

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

theorem repeat_three {α : Type} {A B : α → ℝ} (w : Walk A B)
    (hab : ∀ z, A z ≤ B z) {u v : ℝ} (hf : (Missed A B u v).Finite)
    (hk : (Missed A B u v).ncard + 6 < 3*k) (hh : ¬ Hits A B k) :
    ∃ i j, i < j ∧ j < 3*k ∧ w.label i = w.label j := by
  have hm := walk_strict w hab
  have hshort := walk_short w hh
  by_contra hrep
  have inj : Set.InjOn w.label (↑(Finset.range (3*k)) : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hrep ⟨i,j,hij,Finset.mem_range.mp hj,he⟩).elim
    · exact hij
    · exact (hrep ⟨j,i,hij,Finset.mem_range.mp hi,he.symm⟩).elim
  have hspan : w.r (3*k) < w.r 0 + 1080 := by
    rw [show 3*k = k+k+k by omega]
    have h0 := hshort 0
    rw [zero_add] at h0
    linarith [hshort k,hshort (k+k)]
  let T := Finset.range (3*k)
  let L (q : ℝ) := T.filter fun i => Inside (A (w.label i)) (B (w.label i)) q
  have cont : T.image w.label ⊆ hf.toFinset ∪ ((L u).image w.label ∪ (L v).image w.label) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    by_cases hu : Inside (A (w.label i)) (B (w.label i)) u
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hu⟩)))
    by_cases hv : Inside (A (w.label i)) (B (w.label i)) v
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hv⟩)))
    exact Finset.mem_union_left _ (hf.mem_toFinset.mpr ⟨hu,hv⟩)
  have hcount := (Finset.card_le_card cont).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (three_pass w hm hspan u))
        (Finset.card_image_le.trans (three_pass w hm hspan v)))) _))
  rw [Finset.card_image_of_injOn inj, Finset.card_range, ← Set.ncard_coe_finset, hf.coe_toFinset] at hcount
  omega

theorem walk_long {A B : Boundary C → ℝ} (w : Walk A B)
    (hs : Sample D A B) (hd : RobustSample C k D) (r : ℕ) :
    w.r r + 360 < w.r (r+k+1) := by
  have hm := walk_strict w hs.2.2.1
  by_contra! hle
  obtain ⟨i,j,hne,q,hq,_⟩ := hd (fun i => w.label (r + i.val))
  obtain ⟨hD,h1,h2⟩ := hq 0
  have h1' := hs.2.2.2.2 _ _ hD h1
  have h2' := hs.2.2.2.2 _ _ hD h2
  have hb (i j : Fin (k+1)) : w.r (r+j.val+1) ≤ w.r (r+i.val) + 360 :=
    (hm.monotone (by omega : r+j.val+1 ≤ r+k+1)).trans
      (hle.trans (add_le_add_left (hm.monotone (by omega : r ≤ r+i.val)) _))
  rcases lt_or_gt_of_ne hne with h|h
  · exact walk_separate_steps w hm (by omega : r+i.val < r+j.val) (hb i j) h1' h2'
  exact walk_separate_steps w hm (by omega : r+j.val < r+i.val) (hb j i) h2' h1'

theorem repeat_period {α : Type} {A B : α → ℝ} (w : Walk A B)
    (hm : StrictMono w.r) (hs : ∀ i, w.r (i+k) < w.r i + 360)
    (hl : ∀ i, w.r i + 360 < w.r (i+k+1))
    {i j : ℕ} (hi : i < j) (hj : j < 3*k) (he : w.label i = w.label j) :
    j = i+(2*k+1) ∧ w.r (j+1) = w.r (i+1)+720 := by
  let m := w.shift j - w.shift i
  have h : w.r (j+1) = w.r (i+1) + (m : ℝ)*360 := by
    rw [← w.stop,← w.stop,he]
    unfold m
    push_cast
    ring
  have hp : (0 : ℝ) < m := by linarith [hm (show i+1 < j+1 by omega)]
  have hu : (m : ℝ) < 3 := by
    have hle := hm.monotone (show j+1 ≤ i+1+k+k+k by omega)
    linarith [hs (i+1),hs (i+1+k),hs (i+1+k+k)]
  have hp' : 0 < m := by exact_mod_cast hp
  have hu' : m < 3 := by exact_mod_cast hu
  have h2 : m = 2 := by
    by_contra hh
    have h1 : m = 1 := by omega
    rw [h1,Int.cast_one] at h
    rcases le_or_gt (j+1) (i+1+k) with hle|hgt
    · linarith [hm.monotone hle,hs (i+1)]
    linarith [hm.monotone (show i+1+k+1 ≤ j+1 by omega),hl (i+1)]
  rw [h2] at h
  norm_num at h
  refine ⟨?_,by linarith⟩
  have hg : i+1+k+k < j+1 := by
    by_contra! hh
    linarith [hm.monotone hh,hs (i+1),hs (i+1+k)]
  have hf : j+1 < i+1+k+1+k+1 := by
    by_contra! hh
    linarith [hm.monotone hh,hl (i+1),hl (i+1+k+1)]
  omega

end ParallelPlanes
