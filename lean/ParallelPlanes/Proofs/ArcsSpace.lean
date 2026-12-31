-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import HadwigerChromatic.Core.Witnesses

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma unitVecDeg_many_turns (x : ℝ) (n : ℕ) :
    unitVecDeg (x + (n : ℝ) * 360) = unitVecDeg x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, unitVecDeg_periodic, ih]

private lemma unitVecDeg_half_turn (x : ℝ) :
    unitVecDeg (x + 180) = -unitVecDeg x := by
  ext i
  fin_cases i
  · change Real.cos (degToRad (x + 180)) = -Real.cos (degToRad x)
    rw [degToRad_add, degToRad_180, Real.cos_add_pi]
  · change Real.sin (degToRad (x + 180)) = -Real.sin (degToRad x)
    rw [degToRad_add, degToRad_180, Real.sin_add_pi]

private lemma lifted_arc_separation {a b x y φ : ℝ}
    (hd : Disjoint (openArcDeg a φ) (openArcDeg b φ))
    (hx : ∀ θ : ℝ, x < θ → θ < x + φ → unitVecDeg θ ∈ openArcDeg a φ)
    (hy : ∀ θ : ℝ, y < θ → θ < y + φ → unitVecDeg θ ∈ openArcDeg b φ)
    (hle : x ≤ y) : x + φ ≤ y := by
  by_contra! h
  obtain ⟨θ, hyθ, hθ⟩ := exists_between h
  exact Set.disjoint_left.mp hd
    (hx θ (hle.trans_lt hyθ) hθ)
    (hy θ hyθ (by linarith only [hle, hθ]))

private lemma separated_intervals_length {α : Type} (b : α → ℝ) (φ hi : ℝ)
    (hsep : ∀ i j, i ≠ j → b i ≤ b j → b i + φ ≤ b j)
    (s : Finset α) :
    ∀ lo : ℝ, lo ≤ hi → (∀ i ∈ s, lo ≤ b i) →
      (∀ i ∈ s, b i + φ ≤ hi) → (s.card : ℝ) * φ ≤ hi - lo := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro lo hle hlo hhi
    rcases s.eq_empty_or_nonempty with hs | hs
    · rw [hs, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact sub_nonneg.mpr hle
    obtain ⟨i, hi_mem, hmin⟩ := Finset.exists_min_image s b hs
    have hrest : ((s.erase i).card : ℝ) * φ ≤ hi - (b i + φ) := by
      refine ih (s.erase i) (Finset.erase_ssubset hi_mem) (b i + φ)
        (hhi i hi_mem) ?_ ?_
      · intro j hj
        obtain ⟨hne, hj_mem⟩ := Finset.mem_erase.mp hj
        exact hsep i j hne.symm (hmin j hj_mem)
      · intro j hj
        exact hhi j (Finset.mem_of_mem_erase hj)
    have hc : ((s.erase i).card : ℝ) + 1 = (s.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hi_mem
    rw [← hc, add_mul, one_mul]
    linarith only [hrest, hlo i hi_mem]

theorem uniform_arcs_length {α : Type} [Fintype α] (a : α → ℝ) {φ : ℝ} (hφ : 0 < φ)
    (hmax : φ ≤ 180) (hd : Pairwise fun i j => Disjoint (openArcDeg (a i) φ) (openArcDeg (a j) φ)) :
    (Fintype.card α : ℝ) * φ ≤ 360 := by
  classical
  rcases (Finset.univ : Finset α).eq_empty_or_nonempty with hu | hu
  · rw [← Finset.card_univ, hu]
    norm_num
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ a hu
  let k : α → ℕ := fun i => ⌊(a i - a i₀) / 360⌋₊
  let b : α → ℝ := fun i => a i - (k i : ℝ) * 360
  have hb (i : α) : a i₀ ≤ b i ∧ b i < a i₀ + 360 := by
    have hx : 0 ≤ (a i - a i₀) / 360 :=
      div_nonneg (sub_nonneg.mpr (hmin i (Finset.mem_univ i))) (by norm_num)
    dsimp only [b, k]
    constructor
    · linarith only [Nat.floor_le hx]
    · linarith only [Nat.lt_floor_add_one ((a i - a i₀) / 360)]
  have hlift (i : α) :
      ∀ θ : ℝ, b i < θ → θ < b i + φ → unitVecDeg θ ∈ openArcDeg (a i) φ := by
    intro θ hlo hhi
    refine ⟨θ + (k i : ℝ) * 360, ⟨?_, ?_⟩, (unitVecDeg_many_turns θ (k i)).symm⟩
    · dsimp only [b] at hlo
      linarith only [hlo]
    · dsimp only [b] at hhi
      linarith only [hhi]
  have hsep : ∀ i j, i ≠ j → b i ≤ b j → b i + φ ≤ b j := by
    intro i j hij hle
    exact lifted_arc_separation (hd hij) (hlift i) (hlift j) hle
  have htop (i : α) : b i + φ ≤ a i₀ + 360 := by
    by_cases hi : i = i₀
    · subst i
      have hb₀ : b i₀ = a i₀ := by simp [b, k]
      linarith only [hb₀, hmax]
    · refine lifted_arc_separation (hd hi) (hlift i) ?_ (hb i).2.le
      intro θ hlo hhi
      refine ⟨θ - 360, ⟨?_, ?_⟩, ?_⟩
      · linarith only [hlo]
      · linarith only [hhi]
      · simpa only [sub_add_cancel] using unitVecDeg_periodic (θ - 360)
  have hbound := separated_intervals_length b φ (a i₀ + 360) hsep
    Finset.univ (a i₀) (by linarith only [hφ, hmax])
    (fun i _ => (hb i).1) (fun i _ => htop i)
  rw [Finset.card_univ] at hbound
  linarith only [hbound]

theorem external_arcs_length (hp : IsPacking C P) {φ : ℝ} (hφ : 0 < φ) (hmax : φ ≤ 90)
    (ha : ∀ i, HasMinLightAngle (C i) φ) {Q : Finset (Mark t)} (hq : Q ⊆ P)
    (hopp : ∀ a ∈ Q, ∀ b ∈ Q, ∀ u ∈ rays C a, -u ∉ rays C b) :
    2 * (Q.card : ℝ) * φ ≤ 360 := by
  classical
  have hex : ∀ i : ↥Q, ∃ x : ℝ, openArcDeg x φ ⊆ rays C i.val := by
    intro i
    obtain ⟨x, hx⟩ := ha i.val.1 i.val.2 (hp.1 i.val (hq i.property))
    exact ⟨x, fun _ hu => (hx hu).2⟩
  choose a harc using hex
  have hneg (i : ↥Q) {u : Plane} (hu : u ∈ openArcDeg (a i + 180) φ) :
      -u ∈ rays C i.val := by
    apply harc i
    obtain ⟨θ, ⟨hlo, hhi⟩, rfl⟩ := hu
    refine ⟨θ - 180, ⟨?_, ?_⟩, ?_⟩
    · linarith only [hlo]
    · linarith only [hhi]
    · have he := unitVecDeg_half_turn (θ - 180)
      rw [sub_add_cancel] at he
      rw [he, neg_neg]
  have hdiff (i j : ↥Q) (hij : i ≠ j) (u : Plane)
      (hi : u ∈ rays C i.val) (hj : u ∈ rays C j.val) : False := by
    exact hp.2 i.val (hq i.property) j.val (hq j.property)
      (fun he => hij (Subtype.ext he)) ⟨u, hi, hj⟩
  let start : ↥Q ⊕ ↥Q → ℝ := Sum.elim a (fun i => a i + 180)
  have hd : Pairwise fun i j =>
      Disjoint (openArcDeg (start i) φ) (openArcDeg (start j) φ) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro u hi hj
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact hdiff i j (fun he => hij (by rw [he])) u
          (harc i hi) (harc j hj)
      | inr j =>
        exact hopp i.val i.property j.val j.property u (harc i hi) (hneg j hj)
    | inr i =>
      cases j with
      | inl j =>
        exact hopp j.val j.property i.val i.property u (harc j hj) (hneg i hi)
      | inr j =>
        exact hdiff i j (fun he => hij (by rw [he])) (-u)
          (hneg i hi) (hneg j hj)
  have h := uniform_arcs_length start hφ (by linarith only [hmax]) hd
  simpa only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add, two_mul] using h

end ParallelPlanes
