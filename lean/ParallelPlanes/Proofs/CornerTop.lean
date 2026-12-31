-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.FourLists
public import ParallelPlanes.Proofs.UniformRays

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

/-- Translate `(a, T)` to the origin and apply `top_band`. -/
private lemma top_band_shift {A : Set Z} {a b T c : ℝ}
    (ha : IsConvexBody A) (ht : ∀ z ∈ A, z.2 ≤ T)
    (hl : (a, T) ∈ A) (hr : (b, T) ∈ A) (hc : a < c) (hc' : c < b) :
    ∃ q : ℝ, q < 0 ∧ ∀ s ∈ Ioo q 0, (c, T + s) ∈ interior A := by
  let p : Z := (a, T)
  let B : Set Z := (fun w : Z => w + p) ⁻¹' A
  have hB_conv : Convex ℝ B := by
    intro x hx y hy u v hu hv huv
    change (u • x + v • y) + p ∈ A
    have h : (u • x + v • y) + p = u • (x + p) + v • (y + p) := by
      have hp : u • p + v • p = p := by rw [← add_smul, huv, one_smul]
      rw [smul_add, smul_add]
      calc (u • x + v • y) + p
          = (u • x + v • y) + (u • p + v • p) := by rw [hp]
        _ = (u • x + u • p) + (v • y + v • p) := by abel
    rw [h]
    exact ha.convex hx hy hu hv huv
  have hBeq : B = (fun w : Z => w - p) '' A := by
    ext w
    simp only [B, mem_preimage, mem_image]
    constructor
    · intro hw
      exact ⟨w + p, hw, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      have hsub : y - p + p = y := by abel
      rwa [hsub]
  have hB_comp : IsCompact B := by
    rw [hBeq]
    exact ha.isCompact.image (continuous_id.sub continuous_const)
  have hA_to_B : ∀ x ∈ interior A, x - p ∈ interior B := by
    have hsub : (fun w : Z => w + p) ⁻¹' interior A ⊆ interior B :=
      interior_maximal
        (fun w hw => by
          have hmem : w + p ∈ A := interior_subset hw
          exact hmem)
        (isOpen_interior.preimage (continuous_id.add continuous_const))
    intro x hx
    apply hsub
    change (x - p) + p ∈ interior A
    have hxp : (x - p) + p = x := by abel
    rwa [hxp]
  have hB_to_A : ∀ w ∈ interior B, w + p ∈ interior A := by
    have hsub : (fun x : Z => x - p) ⁻¹' interior B ⊆ interior A :=
      interior_maximal
        (fun x hx => by
          have hmem : x - p ∈ B := interior_subset hx
          change (x - p) + p ∈ A at hmem
          have hxp : (x - p) + p = x := by abel
          rwa [hxp] at hmem)
        (isOpen_interior.preimage (continuous_id.sub continuous_const))
    intro w hw
    apply hsub
    change (w + p) - p ∈ interior B
    have hwp : (w + p) - p = w := by abel
    rwa [hwp]
  have hB_int : (interior B).Nonempty := by
    obtain ⟨x, hx⟩ := ha.interior_nonempty
    exact ⟨x - p, hA_to_B x hx⟩
  have hB_body : IsConvexBody B := ⟨hB_conv, hB_comp, hB_int⟩
  have htB : ∀ w ∈ B, w.2 ≤ 0 := by
    intro w hw
    have hle : (w + p).2 ≤ T := ht (w + p) hw
    have h2 : (w + p).2 = w.2 + T := by simp [p]
    linarith
  have hoB : ((0 : ℝ), (0 : ℝ)) ∈ B := by
    change ((0 : ℝ), (0 : ℝ)) + p ∈ A
    have h0 : ((0 : ℝ), (0 : ℝ)) + p = (a, T) := by ext <;> simp [p]
    rwa [h0]
  have heB : (b - a, (0 : ℝ)) ∈ B := by
    change (b - a, (0 : ℝ)) + p ∈ A
    have h1 : (b - a, (0 : ℝ)) + p = (b, T) := by ext <;> simp [p] <;> ring
    rwa [h1]
  have hc1 : 0 < c - a := by linarith
  have hc2 : c - a < b - a := by linarith
  obtain ⟨q, hq, hband⟩ := top_band hB_body htB hoB heB hc1 hc2
  refine ⟨q, hq, fun s hs => ?_⟩
  have hmem : (c - a, s) + p ∈ interior A := hB_to_A (c - a, s) (hband s hs)
  have hpt : (c - a, s) + p = (c, T + s) := by ext <;> simp [p] <;> ring
  rwa [hpt] at hmem

/-- Aim along `(σ, -t)` (`σ = ±1`) from points near `z` into the vertical interior band at `x = c`. -/
private lemma corner_top_side {A : Set Z} {a b T c σ : ℝ} {z : Z}
    (ha : IsConvexBody A) (ht : ∀ w ∈ A, w.2 ≤ T)
    (hl : (a, T) ∈ A) (hr : (b, T) ∈ A)
    (hac : a < c) (hcb : c < b)
    (he : z.2 = T) (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < σ * (c - z.1)) :
    CornerPatch A z := by
  obtain ⟨q, hq, hband⟩ := top_band_shift ha ht hl hr hac hcb
  let δ : ℝ := σ * (c - z.1)
  have hδ' : 0 < δ := hδ
  refine ⟨Ioo (z.1 - δ) (z.1 + δ) ×ˢ Ioi (T + q / 2), -q / (4 * δ),
    isOpen_Ioo.prod isOpen_Ioi, ?_, div_pos (by linarith) (by linarith), ?_⟩
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    show T + q / 2 < z.2
    linarith
  · intro y hy t ht0 htr hyA
    have hy1 : z.1 - δ < y.1 := hy.1.1
    have hy2 : y.1 < z.1 + δ := hy.1.2
    have hy3 : T + q / 2 < y.2 := hy.2
    have hyT : y.2 ≤ T := ht y hyA
    let s : ℝ := σ * (c - y.1)
    have hs0 : 0 < s := by
      rcases hσ with rfl | rfl
      · dsimp only [s, δ] at hy1 hy2 ⊢; linarith
      · dsimp only [s, δ] at hy1 hy2 ⊢; linarith
    have hs_ub : s < 2 * δ := by
      rcases hσ with rfl | rfl
      · dsimp only [s, δ] at hy1 hy2 ⊢; linarith
      · dsimp only [s, δ] at hy1 hy2 ⊢; linarith
    refine ⟨(σ, -t), ?_, ?_, s, hs0, ?_⟩
    · rcases hσ with rfl | rfl <;> simp [horizontalPair]
    · intro h0
      have h1 : σ = 0 := by simpa using congrArg Prod.fst h0
      rcases hσ with rfl | rfl <;> norm_num at h1
    · have h1 : 4 * (t * δ) < -q := by
        have hmul : -q / (4 * δ) * (4 * δ) = -q :=
          div_mul_cancel₀ (-q) (ne_of_gt (by linarith))
        have hlt : t * (4 * δ) < -q / (4 * δ) * (4 * δ) :=
          mul_lt_mul_of_pos_right htr (by linarith : (0 : ℝ) < 4 * δ)
        have heq : t * (4 * δ) = 4 * (t * δ) := by ring
        linarith
      have h2 : t * s < 2 * (t * δ) := by
        have hlt : t * s < t * (2 * δ) := mul_lt_mul_of_pos_left hs_ub ht0
        have heq : t * (2 * δ) = 2 * (t * δ) := by ring
        linarith
      have hts_pos : 0 < t * s := mul_pos ht0 hs0
      have hmem : (c, T + (y.2 - t * s - T)) ∈ interior A :=
        hband (y.2 - t * s - T) ⟨by linarith, by linarith⟩
      have hpt : y + s • (σ, -t) = (c, T + (y.2 - t * s - T)) := by
        rcases hσ with rfl | rfl <;> (ext <;> simp [s] <;> ring)
      change y + s • (σ, -t) ∈ interior A
      rwa [hpt]

theorem corner_top {T b : ℝ} (ha : IsConvexBody A) (ht : ∀ z ∈ A, z.2 ≤ T)
    (hl : (a,T) ∈ A) (hr : (b,T) ∈ A) (hab : a < b)
    {z : Z} (hz : z ∈ A) (he : z.2 = T) : CornerPatch A z := by
  have _ := hz
  by_cases hzb : z.1 < b
  · let c : ℝ := (max a z.1 + b) / 2
    have hmax : max a z.1 < b := max_lt hab hzb
    have hac : a < c := by dsimp only [c]; have := le_max_left a z.1; linarith
    have hcb : c < b := by dsimp only [c]; linarith
    have hzc : z.1 < c := by dsimp only [c]; have := le_max_right a z.1; linarith
    exact corner_top_side ha ht hl hr hac hcb he (Or.inl rfl) (by linarith)
  · have hbz : b ≤ z.1 := not_lt.mp hzb
    let c : ℝ := (a + b) / 2
    have hac : a < c := by dsimp only [c]; linarith
    have hcb : c < b := by dsimp only [c]; linarith
    have hcz : c < z.1 := by linarith
    exact corner_top_side ha ht hl hr hac hcb he (Or.inr rfl) (by linarith)

end ParallelPlanes
