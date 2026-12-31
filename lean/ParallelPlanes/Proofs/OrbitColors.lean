-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private theorem first_two {α : Type} [LinearOrder α] (s : Finset α) (hs : 2 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i < j := by
  let i := s.min' (Finset.card_pos.mp (by omega))
  have hi : i ∈ s := Finset.min'_mem _ _
  have he := Finset.card_erase_of_mem hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (s.erase i).card by omega)
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  exact ⟨i,hi,j,hj',lt_of_le_of_ne (Finset.min'_le _ j hj') hne.symm⟩

theorem first_three {α : Type} [LinearOrder α] (s : Finset α) (hs : 3 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ l ∈ s, i < j ∧ j < l := by
  let i := s.min' (Finset.card_pos.mp (by omega))
  have hi : i ∈ s := Finset.min'_mem _ _
  have he := Finset.card_erase_of_mem hi
  obtain ⟨j,hj,l,hl,hjl⟩ := first_two (s.erase i) (by omega)
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  exact ⟨i,hi,j,hj',l,Finset.mem_of_mem_erase hl,
    lt_of_le_of_ne (Finset.min'_le _ j hj') hne.symm,hjl⟩

variable {t n d : ℕ} {c : ℕ → Fin t}

structure ColorWheel (n d : ℕ) (c : ℕ → Fin t) : Prop where
  turn : ∀ i, c (i+n) = c i
  spaced : ∀ i j, i < j → c i = c j → i+d ≤ j
  tight : ∀ i, c i = c (i+d) → c (i+d+2) = c (i+d+2+d) → False

def colorSites (n : ℕ) (c : ℕ → Fin t) (a : Fin t) :=
  (Finset.range n).filter fun i => c i = a

theorem ColorWheel.triple (h : ColorWheel n d c) {a : Fin t}
    (ha : 3 ≤ (colorSites n c a).card) :
    ∃ i j l, i+d ≤ j ∧ j+d ≤ l ∧ l+d ≤ i+n ∧ l < n ∧
      i < j ∧ j < l ∧ c i = a ∧ c j = a ∧ c l = a := by
  obtain ⟨i,hi,j,hj,l,hl,hij,hjl⟩ := first_three _ ha
  obtain ⟨_,hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hj'⟩ := Finset.mem_filter.mp hj
  obtain ⟨hl0,hl'⟩ := Finset.mem_filter.mp hl
  have hln := Finset.mem_range.mp hl0
  exact ⟨i,j,l,h.spaced i j hij (hi'.trans hj'.symm),
    h.spaced j l hjl (hj'.trans hl'.symm),
    h.spaced l (i+n) (by omega) (by rw [h.turn,hi',hl']),hln,hij,hjl,hi',hj',hl'⟩

theorem ColorWheel.atMostThree (h : ColorWheel n d c) (hn : n < 4*d) (a : Fin t) :
    (colorSites n c a).card ≤ 3 := by
  by_contra! hlt
  let s := colorSites n c a
  let i := s.min' (Finset.card_pos.mp (by change 0 < (colorSites n c a).card; omega))
  have hi : i ∈ s := Finset.min'_mem _ _
  have he := Finset.card_erase_of_mem hi
  change 3 < s.card at hlt
  obtain ⟨j,hj,l,hl,m,hm,hjl,hlm⟩ := first_three (s.erase i) (by omega)
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  have hij : i < j := lt_of_le_of_ne (Finset.min'_le _ j hj') hne.symm
  have hi0 := (Finset.mem_filter.mp hi).2
  have hj0 := (Finset.mem_filter.mp hj').2
  have hl0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2
  obtain ⟨hmn,hm0⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)
  have hn' := Finset.mem_range.mp hmn
  have h1 := h.spaced i j hij (hi0.trans hj0.symm)
  have h2 := h.spaced j l hjl (hj0.trans hl0.symm)
  have h3 := h.spaced l m hlm (hl0.trans hm0.symm)
  have h4 := h.spaced m (i+n) (by omega) (by rw [h.turn,hi0,hm0])
  omega

theorem many_triples (h : ColorWheel n d c) (hn : n < 4*d) :
    n ≤ 2*t + (Finset.univ.filter (fun a => 3 ≤ (colorSites n c a).card)).card := by
  have he : (Finset.range n).card = ∑ a : Fin t, (colorSites n c a).card := by
    apply Finset.card_eq_sum_card_fiberwise (f := c)
    exact fun _ _ => Finset.mem_univ _
  rw [Finset.card_range] at he
  calc
    n = _ := he
    _ ≤ ∑ a : Fin t, (2 + if 3 ≤ (colorSites n c a).card then 1 else 0) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have := h.atMostThree hn a
      split <;> omega
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_boole, Nat.mul_comm]

end ParallelPlanes
