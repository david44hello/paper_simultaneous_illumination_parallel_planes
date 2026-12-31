-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.WeightedCover

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {D : Finset Z}

/-- One coefficient is at least one quarter. Removing that quarter
reduces the illumination problem to a weighted region. -/
theorem weighted_decompose (hd : D.card ≤ 4) {x : Z} (hx : x ∈ convexHull ℝ (D : Set Z)) :
    ∃ c ∈ D, ∃ z ∈ convexHull ℝ (D : Set Z), weighted c z = x := by
  obtain ⟨w,hw,hs,he⟩ := Finset.mem_convexHull'.mp hx
  obtain ⟨c,hc,hc'⟩ : ∃ c ∈ D, 1/4 ≤ w c := by
    by_contra! hn
    have hn' : D.Nonempty := by
      by_contra! he'
      simp [he'] at hs
    have hh := Finset.sum_lt_sum_of_nonempty hn' hn
    have hd' : (D.card : ℝ) ≤ 4 := by exact_mod_cast hd
    rw [Finset.sum_const,nsmul_eq_mul,hs] at hh
    linarith
  let u (b : Z) := w b - if b = c then (1/4 : ℝ) else 0
  have hu (b) (hb : b ∈ D) : 0 ≤ u b := by
    by_cases h : b=c
    · simpa [u,h] using sub_nonneg.mpr hc'
    simpa [u,h] using hw b hb
  have hsu : ∑ b ∈ D, u b = 3/4 := by
    simp only [u,Finset.sum_sub_distrib,hs,Finset.sum_ite_eq',hc,ite_true]
    norm_num
  let z := ∑ b ∈ D, ((4/3 : ℝ)*u b) • b
  refine ⟨c,hc,z,Finset.mem_convexHull'.mpr ⟨fun b => 4/3*u b,
    fun b hb => mul_nonneg (by norm_num) (hu b hb),?_,rfl⟩,?_⟩
  · rw [← Finset.mul_sum,hsu]; norm_num
  have hsum : ∑ b ∈ D, u b • b = x-(1/4 : ℝ) • c := by
    simp only [u,sub_smul,Finset.sum_sub_distrib,he,ite_smul,zero_smul,
      Finset.sum_ite_eq',hc,ite_true]
  have hz : z = (4/3 : ℝ) • (x-(1/4 : ℝ) • c) := by
    rw [← hsum,Finset.smul_sum]
    simp only [z,smul_smul]
  rw [weighted,hz]
  module

theorem FanChain.weighted_count (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hd : ∀ b ∈ D, LargeMark B K b) (hc : D.card ≤ 4) :
    ∃ U : Finset (Space 2), U.card ≤ 3*D.card ∧
      IlluminatesSet K U (B ×ˢ convexHull ℝ (D : Set Z)) := by
  choose! V hv hl using fun c (hm : c ∈ D) => hf.mark_three hk h hd hm
  refine ⟨D.biUnion V,Finset.card_biUnion_le.trans ?_,?_⟩
  · have hh := Finset.sum_le_sum hv
    simpa [Nat.mul_comm] using hh
  rintro ⟨p,x⟩ ⟨hp,hx⟩
  obtain ⟨c,hm,z,hz,he⟩ := weighted_decompose hc hx
  obtain ⟨d,hd',hd''⟩ := hl c hm p hp z hz
  rw [he] at hd''
  exact ⟨d,Finset.mem_biUnion.mpr ⟨c,hm,hd'⟩,hd''⟩

theorem FanChain.nine_lower (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hm : LowerMarks B K) : ∃ U : Finset (Space 2), U.card ≤ 9 ∧
      IlluminatesSet K U (B ×ˢ lowerTriangle) := by
  let D : Finset Z := {(0,0),(1,0),(0,1)}
  have hc : D.card ≤ 3 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hd : ∀ c ∈ D, LargeMark B K c := by
    intro c h'
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at h'
    rcases h' with rfl|rfl|rfl
    · exact hm.1
    · exact hm.2.1
    exact hm.2.2
  obtain ⟨U,hU,hu⟩ := hf.weighted_count hk h hd (by omega)
  have hs : lowerTriangle ⊆ convexHull ℝ (D : Set Z) :=
    lower_span (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [D]))
      (subset_convexHull ℝ _ (by simp [D])) (subset_convexHull ℝ _ (by simp [D]))
  exact ⟨U,by omega,fun x hx => hu x ⟨hx.1,hs hx.2⟩⟩

end ParallelPlanes
