-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {α : Type} {A B : α → ℝ}

theorem arc_count {S : Finset α} (hs : DisjointFamily A B S) {u v : ℝ}
    (hf : (Missed A B u v).Finite) (hc : (Missed A B u v).ncard + 2 ≤ S.card) :
    Missed A B u v ⊆ (S : Set α) := by
  let H (q : ℝ) := S.filter fun x => Inside (A x) (B x) q
  have hH (q : ℝ) : (H q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxS, hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyq⟩ := Finset.mem_filter.mp hy
    by_contra hxy
    exact hs x hxS y hyS hxy ⟨q, hxq, hyq⟩
  intro x hx
  by_contra hxS
  change x ∉ S at hxS
  have hsub : insert x S ⊆ hf.toFinset ∪ (H u ∪ H v) := by
    intro y hy
    apply Finset.mem_union.mpr
    rcases Finset.mem_insert.mp hy with hxy | hyS
    · subst y
      exact Or.inl (hf.mem_toFinset.mpr hx)
    by_cases hu : Inside (A y) (B y) u
    · exact Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hyS, hu⟩)))
    by_cases hv : Inside (A y) (B y) v
    · exact Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hyS, hv⟩)))
    exact Or.inl (hf.mem_toFinset.mpr ⟨hu, hv⟩)
  have hle := (Finset.card_le_card hsub).trans
    (Finset.card_union_le hf.toFinset (H u ∪ H v))
  rw [Finset.card_insert_of_notMem hxS, ← Set.ncard_coe_finset hf.toFinset,
    hf.coe_toFinset] at hle
  have huv := (Finset.card_union_le (H u) (H v)).trans
    (Nat.add_le_add (hH u) (hH v))
  omega

private lemma finite_of_bounded_subsets {X : Set α} {n : ℕ}
    (h : ∀ Y : Set α, Y ⊆ X → Y.Finite → Y.ncard ≤ n) :
    X.Finite := by
  by_contra hX
  have aux (m : ℕ) : ∃ T : Finset α, (T : Set α) ⊆ X ∧ T.card = m := by
    induction m with
    | zero =>
      exact ⟨∅, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨T, hT, hcard⟩ := ih
      have hex : ∃ x ∈ X, x ∉ T := by
        by_contra hn
        apply hX
        apply T.finite_toSet.subset
        intro x hx
        by_contra hxT
        exact hn ⟨x, hx, hxT⟩
      obtain ⟨x, hx, hxT⟩ := hex
      refine ⟨insert x T, ?_, ?_⟩
      · intro y hy
        change y ∈ insert x T at hy
        rcases Finset.mem_insert.mp hy with hxy | hyT
        · subst y
          exact hx
        · exact hT hyT
      · rw [Finset.card_insert_of_notMem hxT, hcard]
  obtain ⟨T, hT, hcard⟩ := aux (n + 1)
  have hle := h (T : Set α) hT T.finite_toSet
  rw [Set.ncard_coe_finset, hcard] at hle
  omega

theorem distinguished_bound {t : ℕ} {C : Family t}
    (h : ∀ D : Finset ℝ, ∃ S : Finset (Boundary C), S.card = 2*t+2 ∧
      ∀ u ∈ D, ∀ v ∈ D, (AxisMiss C u v).Finite → (AxisMiss C u v).ncard ≤ 2*t →
        AxisMiss C u v ⊆ (S : Set (Boundary C))) :
    (Distinguished C).Finite ∧ (Distinguished C).ncard ≤ 2*t+2 := by
  have bound (Y : Set (Boundary C)) (hY : Y ⊆ Distinguished C)
      (hfin : Y.Finite) : Y.ncard ≤ 2*t+2 := by
    letI : Fintype Y := hfin.fintype
    have hw : ∀ x : Y, ∃ u v, (AxisMiss C u v).Finite ∧
        (AxisMiss C u v).ncard ≤ 2*t ∧ x.val ∈ AxisMiss C u v :=
      fun x => hY x.property
    choose u v huv using hw
    let D : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
    obtain ⟨S, hcard, hcover⟩ := h D
    have hsub : Y ⊆ (S : Set (Boundary C)) := by
      intro x hx
      let y : Y := ⟨x, hx⟩
      have hu : u y ∈ D := by
        apply Finset.mem_union.mpr
        exact Or.inl (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
      have hv : v y ∈ D := by
        apply Finset.mem_union.mpr
        exact Or.inr (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
      obtain ⟨hf, hc, hm⟩ := huv y
      exact hcover (u y) hu (v y) hv hf hc hm
    have hle := Set.ncard_le_ncard hsub S.finite_toSet
    rw [Set.ncard_coe_finset, hcard] at hle
    exact hle
  have hf : (Distinguished C).Finite := finite_of_bounded_subsets bound
  exact ⟨hf, bound (Distinguished C) (Set.Subset.refl _) hf⟩

end ParallelPlanes
