-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Reserve

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem triple_reserve (A : Finset (Euc n)) (hc : A.card = 3)
    (hfin : ∀ v ∈ A, (atSites P K {v}).Finite ∧ (atSites P K {v}).ncard = 4)
    (hpair : ∀ v ∈ A, SiteCover P K {p,v} 4) :
    ∃ X, Reserve P K (insert p (↑A : Set (Euc n))) X ∧ X.card = 12 := by
  let F : Euc n → Finset (Euc (n+2)) := fun w =>
    if h : (atSites P K {w}).Finite then h.toFinset else ∅
  have hmemF : ∀ w ∈ A, ∀ a, a ∈ F w ↔ a ∈ atSites P K {w} := by
    intro w hw a
    dsimp only [F]
    rw [dif_pos (hfin w hw).1, Set.Finite.mem_toFinset]
  have hcard_eq : ∀ t : Finset (Euc (n+2)), (t : Set (Euc (n+2))).ncard = t.card :=
    fun t => by simp
  have hcardF : ∀ w ∈ A, (F w).card = 4 := by
    intro w hw
    have hwf : (atSites P K {w}).Finite := (hfin w hw).1
    have hwn : (atSites P K {w}).ncard = 4 := (hfin w hw).2
    dsimp only [F]
    rw [dif_pos hwf, ← hcard_eq hwf.toFinset, hwf.coe_toFinset, hwn]
  have hdisj : (A : Set (Euc n)).PairwiseDisjoint F := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (F v₁) (F v₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have h1 : a ∈ atSites P K {v₁} := (hmemF v₁ (Finset.mem_coe.mp hv₁) a).mp ha₁
    have h2 : a ∈ atSites P K {v₂} := (hmemF v₂ (Finset.mem_coe.mp hv₂) a).mp ha₂
    have hv1 : P a = v₁ := Set.mem_singleton_iff.mp h1.2
    have hv2 : P a = v₂ := Set.mem_singleton_iff.mp h2.2
    exact hne (hv1.symm.trans hv2)
  let X : Finset (Euc (n+2)) := A.biUnion F
  have hXcard : X.card = 12 := by
    calc X.card = ∑ w ∈ A, (F w).card := Finset.card_biUnion hdisj
      _ = A.card * 4 := Finset.sum_const_nat hcardF
      _ = 12 := by omega
  refine ⟨X, ⟨?_, ?_⟩, hXcard⟩
  · intro a ha
    obtain ⟨w, hwA, haw⟩ := Finset.mem_biUnion.mp ha
    have hat : a ∈ atSites P K {w} := (hmemF w hwA a).mp haw
    have hPa : P a = w := Set.mem_singleton_iff.mp hat.2
    refine ⟨extremePoints_subset hat.1, ?_⟩
    rw [hPa]
    exact Set.mem_insert_of_mem p (Finset.mem_coe.mpr hwA)
  · intro x y _
    have hv_ex : ∃ w ∈ A, w ≠ P x ∧ w ≠ P y := by
      by_contra h
      have hsub : A ⊆ ({P x, P y} : Finset (Euc n)) := by
        intro w hw
        by_cases hwx : w = P x
        · simp [hwx]
        · by_cases hwy : w = P y
          · simp [hwy]
          · exact False.elim (h ⟨w, hw, hwx, hwy⟩)
      have hle : A.card ≤ ({P x, P y} : Finset (Euc n)).card := Finset.card_le_card hsub
      have h2 : ({P x, P y} : Finset (Euc n)).card ≤ 2 :=
        (Finset.card_insert_le (P x) {P y}).trans (by simp)
      omega
    obtain ⟨w, hwA, hwx, hwy⟩ := hv_ex
    obtain ⟨U, hUcard, hUcov⟩ := hpair w hwA
    let T : Finset (Euc (n+2)) := (A.erase w).biUnion F
    have hdisjT : ((A.erase w : Finset (Euc n)) : Set (Euc n)).PairwiseDisjoint F :=
      fun v₁ hv₁ v₂ hv₂ hne =>
        hdisj (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hv₁)))
              (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hv₂))) hne
    have hTcard : T.card = 8 := by
      have hcardFT : ∀ q ∈ A.erase w, (F q).card = 4 :=
        fun q hq => hcardF q (Finset.mem_of_mem_erase hq)
      have herase : (A.erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hwA, hc]
      calc T.card = ∑ q ∈ A.erase w, (F q).card := Finset.card_biUnion hdisjT
        _ = (A.erase w).card * 4 := Finset.sum_const_nat hcardFT
        _ = 8 := by omega
    have hretain : ∀ a ∈ X, w ≠ P a → a ∈ T := by
      intro a ha hwa
      obtain ⟨q, hqA, haq⟩ := Finset.mem_biUnion.mp ha
      have hat : a ∈ atSites P K {q} := (hmemF q hqA a).mp haq
      have hPa : P a = q := Set.mem_singleton_iff.mp hat.2
      have hqw : q ≠ w := fun h => hwa (h.symm.trans hPa.symm)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hqw, hqA⟩, haq⟩
    refine ⟨U, T, by omega, ?_, fun hx => hretain x hx hwx, fun hy => hretain y hy hwy, ?_⟩
    · intro a ha
      obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_of_mem_erase hq, haq⟩
    · intro z hz
      have hzext : z ∈ K.extremePoints ℝ := hz.1
      have hzmem : P z ∈ insert p (↑A : Set (Euc n)) := hz.2
      by_cases hzp : P z = p
      · right
        exact hUcov z hzext (Set.mem_insert_iff.mpr (Or.inl hzp))
      · by_cases hzw : P z = w
        · right
          exact hUcov z hzext (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr hzw)))
        · left
          have hzA : P z ∈ A := by
            rcases Set.mem_insert_iff.mp hzmem with h | h
            · exact False.elim (hzp h)
            · exact Finset.mem_coe.mp h
          have hzer : P z ∈ A.erase w := Finset.mem_erase.mpr ⟨hzw, hzA⟩
          have hzF : z ∈ F (P z) :=
            (hmemF (P z) hzA z).mpr ⟨hzext, Set.mem_singleton_iff.mpr rfl⟩
          exact Finset.mem_biUnion.mpr ⟨P z, hzer, hzF⟩

end ParallelPlanes
