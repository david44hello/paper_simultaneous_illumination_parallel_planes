-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.CompactList

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma hull_insert_param {n : ℕ} {S : Set (Euc n)}
    (x : Euc n) (hs : S.Nonempty) :
    convexHull ℝ (insert x S) ⊆
      {p | ∃ y ∈ convexHull ℝ S, ∃ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • x + t • y = p} := by
  refine convexHull_min ?_ ?_
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · obtain ⟨y, hy⟩ := hs
      exact ⟨y, subset_convexHull ℝ S hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact ⟨p, subset_convexHull ℝ S hp, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  · rintro p ⟨y, hy, r, hr, rfl⟩ q ⟨z, hz, t, ht, rfl⟩ a b ha hb hab
    have har : 0 ≤ a * r := mul_nonneg ha hr.1
    have hbt : 0 ≤ b * t := mul_nonneg hb ht.1
    have htop : a * r + b * t ≤ 1 := by
      calc
        a * r + b * t ≤ a + b :=
          add_le_add (mul_le_of_le_one_right ha hr.2)
            (mul_le_of_le_one_right hb ht.2)
        _ = 1 := hab
    have hmix : ∃ w ∈ convexHull ℝ S,
        (a * r + b * t) • w = (a * r) • y + (b * t) • z := by
      rcases (add_nonneg har hbt).eq_or_lt with he | hpos
      · have he₁ : a * r = 0 := by linarith
        have he₂ : b * t = 0 := by linarith
        exact ⟨y, hy, by simp [he₁, he₂]⟩
      · refine ⟨_, (convex_convexHull ℝ S) hy hz
          (div_nonneg har hpos.le) (div_nonneg hbt hpos.le)
          (by rw [← add_div, div_self hpos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    obtain ⟨w, hw, he⟩ := hmix
    refine ⟨w, hw, a * r + b * t, ⟨add_nonneg har hbt, htop⟩, ?_⟩
    rw [he, show 1 - (a * r + b * t) = a * (1 - r) + b * (1 - t) by linarith]
    simp only [add_smul, smul_add, smul_smul]
    abel

private lemma compact_hull_cover {n : ℕ} {H : Set (Euc n)}
    (hH : IsCompact H) (k : ℕ) :
    ∃ C : Set (Euc n), IsCompact C ∧ C ⊆ convexHull ℝ H ∧
      ∀ t : Finset (Euc n), (t : Set (Euc n)) ⊆ H → t.card ≤ k →
        convexHull ℝ (t : Set (Euc n)) ⊆ C := by
  induction k with
  | zero =>
    refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
    intro t _ ht
    have he : t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    simp [he]
  | succ k ih =>
    obtain ⟨C, hC, hsub, hcov⟩ := ih
    let f : ℝ × Euc n × Euc n → Euc n :=
      fun p => (1 - p.1) • p.2.1 + p.1 • p.2.2
    have hf : Continuous f := by
      unfold f
      fun_prop
    refine ⟨H ∪ f '' (Icc (0 : ℝ) 1 ×ˢ H ×ˢ C),
      hH.union ((isCompact_Icc.prod (hH.prod hC)).image hf), ?_, ?_⟩
    · refine union_subset (subset_convexHull ℝ H) ?_
      rintro _ ⟨⟨r, x, y⟩, ⟨hr, hx, hy⟩, rfl⟩
      exact (convex_convexHull ℝ H) (subset_convexHull ℝ H hx) (hsub hy)
        (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    · intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert x t hx _ =>
        intro ht hn
        rw [Finset.card_insert_of_notMem hx] at hn
        rw [Finset.coe_insert] at ht ⊢
        have hxH : x ∈ H := ht (Set.mem_insert x _)
        have htH : (t : Set (Euc n)) ⊆ H := by
          intro y hy
          exact ht (Set.mem_insert_of_mem x hy)
        by_cases hne : (t : Set (Euc n)).Nonempty
        · intro p hp
          obtain ⟨y, hy, r, hr, he⟩ := hull_insert_param x hne hp
          have hyC := hcov t htH (Nat.le_of_succ_le_succ hn) hy
          exact Or.inr ⟨(r, x, y), ⟨hr, hxH, hyC⟩, he⟩
        · have hem : (t : Set (Euc n)) = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp hne
          have hsing : ({x} : Set (Euc n)) ⊆
              H ∪ f '' (Icc (0 : ℝ) 1 ×ˢ H ×ˢ C) :=
            Set.singleton_subset_iff.mpr (Or.inl hxH)
          simpa [hem] using hsing

lemma compact_convex_hull {n : ℕ} {H : Set (Euc n)}
    (hH : IsCompact H) : IsCompact (convexHull ℝ H) := by
  obtain ⟨C, hC, hsub, hcov⟩ :=
    compact_hull_cover hH (Module.finrank ℝ (Euc n) + 1)
  have hrev : convexHull ℝ H ⊆ C := by
    intro p hp
    rw [convexHull_eq_union] at hp
    simp only [Set.mem_iUnion, exists_prop] at hp
    obtain ⟨t, ht, ha, hp⟩ := hp
    have hai : AffineIndependent ℝ (Subtype.val : ↥t → Euc n) := ha
    have hcard : t.card ≤ Module.finrank ℝ (Euc n) + 1 := by
      by_cases ht0 : t = ∅
      · simp [ht0]
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr ht0
      letI : Nonempty ↥t := ⟨⟨x, hx⟩⟩
      have hle := hai.card_le_finrank_succ
      simp only [Fintype.card_coe, Nat.succ_eq_add_one] at hle
      exact hle.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    exact hcov t ht hcard hp
  rw [Set.Subset.antisymm hrev hsub]
  exact hC

theorem universal_sum {n : ℕ} [NeZero n] {H : Set (Euc n)} {K : Set (Space n)}
    (hk : IsConvexBody K) (hH : IsCompact H) (hd : (interior (convexHull ℝ H)).Nonempty)
    (hsix : ∀ G ⊆ H, IsCompact G → Inward (convexHull ℝ H) G → minLights K (aboveSet K G) ≤ 6) :
    minLights K (aboveSet K H) ≤ 6 * illuminationNumber (convexHull ℝ H) := by
  have hf : IsConvexBody (convexHull ℝ H) :=
    ⟨convex_convexHull ℝ H, compact_convex_hull hH, hd⟩
  have hsub : H ⊆ convexHull ℝ H := subset_convexHull ℝ H
  obtain ⟨U, hU, G, hG, hcover⟩ := compact_list hf hH hsub
  have hcount : U.card ≤ illuminationNumber (convexHull ℝ H) := by
    rw [hU, ← minLights_body hf]
    exact minLights_mono hf (fun _ hx => hx) hsub
  have hw : ∀ u : Euc n, ∃ V : Finset (Space n),
      V.card = minLights K (aboveSet K (G u)) ∧
      IlluminatesSet K V (aboveSet K (G u)) := by
    intro u
    apply exists_minLights_attained hk
    intro x hx
    exact hx.1
  choose V hVcard hVlight using hw
  have hbound : ∀ u ∈ U, (V u).card ≤ 6 := by
    intro u hu
    rw [hVcard u]
    obtain ⟨hc, hs, hi⟩ := hG u hu
    exact hsix (G u) hs hc ⟨u, hi⟩
  have hall : IlluminatesSet K (U.biUnion V) (aboveSet K H) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := hcover x.1 hx.2
    obtain ⟨v, hv, hvx⟩ := hVlight u x ⟨hx.1, hxu⟩
    exact ⟨v, Finset.mem_biUnion.mpr ⟨u, hu, hv⟩, hvx⟩
  calc
    minLights K (aboveSet K H) ≤ (U.biUnion V).card :=
      minLights_le_of_illuminatesSet hall
    _ ≤ ∑ u ∈ U, (V u).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, (6 : ℕ) := Finset.sum_le_sum hbound
    _ = 6 * U.card := by simp [Nat.mul_comm]
    _ ≤ 6 * illuminationNumber (convexHull ℝ H) :=
      Nat.mul_le_mul_left 6 hcount

end ParallelPlanes
