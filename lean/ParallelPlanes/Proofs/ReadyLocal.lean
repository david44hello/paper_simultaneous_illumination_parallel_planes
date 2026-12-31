-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

private lemma sq_add_sq_pos_of_ne_zero {d : Z} (hd : d ≠ 0) :
    0 < d.1 ^ 2 + d.2 ^ 2 := by
  rcases lt_trichotomy d.1 0 with h1 | h1 | h1
  · nlinarith [sq_nonneg d.2]
  · rcases lt_trichotomy d.2 0 with h2 | h2 | h2
    · nlinarith [sq_nonneg d.1]
    · exact False.elim (hd (Prod.ext h1 h2))
    · nlinarith [sq_nonneg d.1]
  · nlinarith [sq_nonneg d.2]

private lemma reaches_of_parallel_pos {F : Set Z} {w q d : Z} (hd : d ≠ 0) (hq : q ∈ F)
    (hβ : -d.2 * (q.1 - w.1) + d.1 * (q.2 - w.2) = 0)
    (hα : 0 < d.1 * (q.1 - w.1) + d.2 * (q.2 - w.2)) :
    Reaches F w d := by
  have hN : 0 < d.1 ^ 2 + d.2 ^ 2 := sq_add_sq_pos_of_ne_zero hd
  have hN0 : d.1 ^ 2 + d.2 ^ 2 ≠ 0 := ne_of_gt hN
  let s : ℝ := (d.1 * (q.1 - w.1) + d.2 * (q.2 - w.2)) / (d.1 ^ 2 + d.2 ^ 2)
  have hs0 : 0 < s := div_pos hα hN
  have hsN : s * (d.1 ^ 2 + d.2 ^ 2) = d.1 * (q.1 - w.1) + d.2 * (q.2 - w.2) :=
    div_mul_cancel₀ _ hN0
  have hEq : w + s • d = q := by
    apply Prod.ext
    · have hw1 : (w + s • d).1 = w.1 + s * d.1 := by simp
      rw [hw1]
      apply mul_right_cancel₀ hN0
      calc (w.1 + s * d.1) * (d.1 ^ 2 + d.2 ^ 2)
          = w.1 * (d.1 ^ 2 + d.2 ^ 2) + (s * (d.1 ^ 2 + d.2 ^ 2)) * d.1 := by ring
        _ = w.1 * (d.1 ^ 2 + d.2 ^ 2) +
              (d.1 * (q.1 - w.1) + d.2 * (q.2 - w.2)) * d.1 := by rw [hsN]
        _ = q.1 * (d.1 ^ 2 + d.2 ^ 2) +
              d.2 * (-d.2 * (q.1 - w.1) + d.1 * (q.2 - w.2)) := by ring
        _ = q.1 * (d.1 ^ 2 + d.2 ^ 2) := by rw [hβ]; ring
    · have hw2 : (w + s • d).2 = w.2 + s * d.2 := by simp
      rw [hw2]
      apply mul_right_cancel₀ hN0
      calc (w.2 + s * d.2) * (d.1 ^ 2 + d.2 ^ 2)
          = w.2 * (d.1 ^ 2 + d.2 ^ 2) + (s * (d.1 ^ 2 + d.2 ^ 2)) * d.2 := by ring
        _ = w.2 * (d.1 ^ 2 + d.2 ^ 2) +
              (d.1 * (q.1 - w.1) + d.2 * (q.2 - w.2)) * d.2 := by rw [hsN]
        _ = q.2 * (d.1 ^ 2 + d.2 ^ 2) -
              d.1 * (-d.2 * (q.1 - w.1) + d.1 * (q.2 - w.2)) := by ring
        _ = q.2 * (d.1 ^ 2 + d.2 ^ 2) := by rw [hβ]; ring
  exact ⟨s, hs0, by rwa [hEq]⟩

private lemma reaches_local_side {F : Set Z} (hv : Convex ℝ F) {z d : Z} (hd : d ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hzr : z + r • d ∈ F) (s : ℝ) (hs : s ≠ 0) :
    ∀ᶠ w in 𝓝 z, w ∈ F → 0 < s * (-d.2 * (w.1 - z.1) + d.1 * (w.2 - z.2)) →
      Reaches F w d := by
  let α : Z → ℝ := fun w => d.1 * (w.1 - z.1) + d.2 * (w.2 - z.2)
  let β : Z → ℝ := fun w => -d.2 * (w.1 - z.1) + d.1 * (w.2 - z.2)
  let βs : Z → ℝ := fun w => s * β w
  by_cases hex : ∃ w₀ ∈ F, 0 < βs w₀
  · obtain ⟨w₀, hw₀F, hβ₀⟩ := hex
    have hN : 0 < d.1 ^ 2 + d.2 ^ 2 := sq_add_sq_pos_of_ne_zero hd
    let p : Z := z + r • d
    let g : Z → ℝ := fun w =>
      (1 - βs w / βs w₀) * (r * (d.1 ^ 2 + d.2 ^ 2)) + (βs w / βs w₀) * α w₀ - α w
    have hα_cont : Continuous α := by
      dsimp only [α]
      exact (continuous_const.mul (continuous_fst.sub continuous_const)).add
        (continuous_const.mul (continuous_snd.sub continuous_const))
    have hβ_cont : Continuous β := by
      dsimp only [β]
      exact (continuous_const.mul (continuous_fst.sub continuous_const)).add
        (continuous_const.mul (continuous_snd.sub continuous_const))
    have hβs_cont : Continuous βs := continuous_const.mul hβ_cont
    have hg_cont : Continuous g := by
      dsimp only [g]
      exact (((continuous_const.sub (hβs_cont.div_const (βs w₀))).mul continuous_const).add
        ((hβs_cont.div_const (βs w₀)).mul continuous_const)).sub hα_cont
    have h1 : ∀ᶠ w in 𝓝 z, βs w < βs w₀ :=
      (isOpen_lt hβs_cont (continuous_const : Continuous fun _ : Z => βs w₀)).mem_nhds (by
        change βs z < βs w₀
        have hβsz : βs z = 0 := by dsimp only [βs, β]; ring
        rw [hβsz]
        exact hβ₀)
    have h2 : ∀ᶠ w in 𝓝 z, 0 < g w :=
      (isOpen_lt (continuous_const : Continuous fun _ : Z => (0 : ℝ)) hg_cont).mem_nhds (by
        change 0 < g z
        have hαz : α z = 0 := by dsimp only [α]; ring
        have hβsz : βs z = 0 := by dsimp only [βs, β]; ring
        have hgz : g z = r * (d.1 ^ 2 + d.2 ^ 2) := by
          dsimp only [g]
          rw [hαz, hβsz, zero_div]
          ring
        rw [hgz]
        exact mul_pos hr0 hN)
    filter_upwards [h1, h2] with w hw1 hw2
    intro _hwF hpos
    let t : ℝ := βs w / βs w₀
    have ht0 : 0 < t := div_pos hpos hβ₀
    have ht1 : t < 1 := (div_lt_one hβ₀).2 hw1
    let q : Z := (1 - t) • p + t • w₀
    have hqF : q ∈ F :=
      hv hzr hw₀F (sub_nonneg.mpr (le_of_lt ht1)) (le_of_lt ht0) (sub_add_cancel (1 : ℝ) t)
    have htβ : t * β w₀ = β w := by
      apply mul_left_cancel₀ hs
      have hts : t * βs w₀ = βs w := div_mul_cancel₀ (βs w) (ne_of_gt hβ₀)
      dsimp only [βs] at hts
      rw [← hts]
      ring
    have hβq : -d.2 * (q.1 - w.1) + d.1 * (q.2 - w.2) = 0 := by
      have hq1 : q.1 = (1 - t) * (z.1 + r * d.1) + t * w₀.1 := by simp [q, p]; ring
      have hq2 : q.2 = (1 - t) * (z.2 + r * d.2) + t * w₀.2 := by simp [q, p]; ring
      rw [hq1, hq2]
      calc -d.2 * ((1 - t) * (z.1 + r * d.1) + t * w₀.1 - w.1) +
            d.1 * ((1 - t) * (z.2 + r * d.2) + t * w₀.2 - w.2)
          = t * β w₀ - β w := by dsimp only [β]; ring
        _ = 0 := by rw [htβ, sub_self]
    have hαq : 0 < d.1 * (q.1 - w.1) + d.2 * (q.2 - w.2) := by
      have hq1 : q.1 = (1 - t) * (z.1 + r * d.1) + t * w₀.1 := by simp [q, p]; ring
      have hq2 : q.2 = (1 - t) * (z.2 + r * d.2) + t * w₀.2 := by simp [q, p]; ring
      have hdiff : d.1 * (q.1 - w.1) + d.2 * (q.2 - w.2) = g w := by
        rw [hq1, hq2]
        dsimp only [g, α, t]
        ring
      rw [hdiff]
      exact hw2
    exact reaches_of_parallel_pos hd hqF hβq hαq
  · exact Filter.Eventually.of_forall fun w hwF hpos => False.elim (hex ⟨w, hwF, hpos⟩)

theorem reaches_local {F : Set Z} (hv : Convex ℝ F) {z d : Z} (hd : d ≠ 0)
    (hr : Reaches F z d) :
    ∀ᶠ w in 𝓝 z, w ∈ F → Reaches F w d := by
  obtain ⟨r, hr0, hzr⟩ := hr
  have hN : 0 < d.1 ^ 2 + d.2 ^ 2 := sq_add_sq_pos_of_ne_zero hd
  let α : Z → ℝ := fun w => d.1 * (w.1 - z.1) + d.2 * (w.2 - z.2)
  have hα_cont : Continuous α := by
    dsimp only [α]
    exact (continuous_const.mul (continuous_fst.sub continuous_const)).add
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have h0 : ∀ᶠ w in 𝓝 z, α w < r * (d.1 ^ 2 + d.2 ^ 2) :=
    (isOpen_lt hα_cont
      (continuous_const : Continuous fun _ : Z => r * (d.1 ^ 2 + d.2 ^ 2))).mem_nhds (by
        change α z < r * (d.1 ^ 2 + d.2 ^ 2)
        have hαz : α z = 0 := by dsimp only [α]; ring
        rw [hαz]
        exact mul_pos hr0 hN)
  have hpos := reaches_local_side hv hd hr0 hzr 1 one_ne_zero
  have hneg := reaches_local_side hv hd hr0 hzr (-1) (neg_ne_zero.mpr one_ne_zero)
  filter_upwards [h0, hpos, hneg] with w hw0 hwpos hwneg
  intro hwF
  rcases lt_trichotomy (-d.2 * (w.1 - z.1) + d.1 * (w.2 - z.2)) 0 with hlt | heq | hgt
  · exact hwneg hwF (by rw [neg_one_mul]; exact neg_pos.mpr hlt)
  · apply reaches_of_parallel_pos hd hzr
    · have hp1 : (z + r • d).1 = z.1 + r * d.1 := by simp
      have hp2 : (z + r • d).2 = z.2 + r * d.2 := by simp
      rw [hp1, hp2]
      calc -d.2 * (z.1 + r * d.1 - w.1) + d.1 * (z.2 + r * d.2 - w.2)
          = -(-d.2 * (w.1 - z.1) + d.1 * (w.2 - z.2)) := by ring
        _ = 0 := by rw [heq, neg_zero]
    · have hp1 : (z + r • d).1 = z.1 + r * d.1 := by simp
      have hp2 : (z + r • d).2 = z.2 + r * d.2 := by simp
      rw [hp1, hp2]
      have hdiff :
          d.1 * (z.1 + r * d.1 - w.1) + d.2 * (z.2 + r * d.2 - w.2) =
            r * (d.1 ^ 2 + d.2 ^ 2) - α w := by
        dsimp only [α]
        ring
      rw [hdiff]
      linarith
  · exact hwpos hwF (by rw [one_mul]; exact hgt)

end ParallelPlanes
