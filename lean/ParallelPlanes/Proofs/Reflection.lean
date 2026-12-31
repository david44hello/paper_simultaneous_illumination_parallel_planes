-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

def flipY (z : Z) : Z := (z.1, 1 - z.2)

private lemma flipY_flipY (z : Z) : flipY (flipY z) = z := by
  refine Prod.ext rfl ?_
  change 1 - (1 - z.2) = z.2
  ring

def flipLinear (n : ℕ) : Space n ≃ₗ[ℝ] Space n where
  toFun u := (u.1, u.2.1, -u.2.2)
  invFun u := (u.1, u.2.1, -u.2.2)
  left_inv := by
    intro u
    exact Prod.ext rfl (Prod.ext rfl (neg_neg u.2.2))
  right_inv := by
    intro u
    exact Prod.ext rfl (Prod.ext rfl (neg_neg u.2.2))
  map_add' := by
    intro u v
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change -(u.2.2 + v.2.2) = -u.2.2 + -v.2.2
    ring
  map_smul' := by
    intro c u
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change -(c * u.2.2) = c * (-u.2.2)
    ring

def flipSpace (n : ℕ) : Space n ≃ᵃ[ℝ] Space n where
  toFun u := (u.1, flipY u.2)
  invFun u := (u.1, flipY u.2)
  left_inv := by
    intro u
    exact Prod.ext rfl (flipY_flipY u.2)
  right_inv := by
    intro u
    exact Prod.ext rfl (flipY_flipY u.2)
  linear := flipLinear n
  map_vadd' := by
    intro p v
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have h (a b : ℝ) : 1 - (a + b) = -a + (1 - b) := by ring
    exact h v.2.2 p.2.2

lemma mem_flip_slice {n : ℕ} (K : Set (Space n)) (p : Euc n) (z : Z) :
    z ∈ slice (flipSpace n '' K) p ↔ flipY z ∈ slice K p := by
  change (p, z) ∈ flipSpace n '' K ↔ (p, flipY z) ∈ K
  have he : flipSpace n (p, flipY z) = (p, z) :=
    Prod.ext rfl (flipY_flipY z)
  constructor
  · rintro ⟨w, hw, hw'⟩
    have hwe : w = (p, flipY z) :=
      (flipSpace n).injective (hw'.trans he.symm)
    rw [← hwe]
    exact hw
  · intro hz
    exact ⟨(p, flipY z), hz, he⟩

lemma flip_inSquare {n : ℕ} {B : Set (Euc n)} {K : Set (Space n)}
    (h : InSquare B K) : InSquare B (flipSpace n '' K) := by
  refine ⟨⟨h.1.1, h.1.2.1.affine_image (flipSpace n), ?_⟩, ?_⟩
  · rw [Set.image_image]
    exact h.1.2.2
  · rintro _ ⟨w, hw, rfl⟩
    have hw' := h.2 hw
    have hy : w.2.2 ∈ Icc (0 : ℝ) 1 := hw'.2.2
    refine ⟨hw'.1, hw'.2.1, ?_⟩
    change 1 - w.2.2 ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩

lemma flip_hitsSides {n : ℕ} {B : Set (Euc n)} {K : Set (Space n)}
    (hs : HitsSides B K) : HitsSides B (flipSpace n '' K) := by
  intro p hp
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hs p hp
  refine ⟨⟨1 - a, ?_⟩, ⟨1 - b, ?_⟩, ⟨d, ?_⟩, ⟨c, ?_⟩⟩
  · simpa only [mem_flip_slice, flipY, sub_sub_cancel] using ha
  · simpa only [mem_flip_slice, flipY, sub_sub_cancel] using hb
  · simpa only [mem_flip_slice, flipY, sub_zero] using hd
  · simpa only [mem_flip_slice, flipY, sub_self] using hc

lemma flip_incident {n : ℕ} {K : Set (Space n)} {p : Euc n} {z : Z}
    (hi : Incident (slice K p) (flipY z)) :
    Incident (slice (flipSpace n '' K) p) z := by
  intro hz
  obtain ⟨w, hw, hne, hside⟩ := hi ((mem_flip_slice K p z).mp hz)
  refine ⟨flipY w, ?_, ?_, ?_⟩
  · rw [mem_flip_slice, flipY_flipY]
    exact hw
  · intro he
    apply hne
    rw [← he, flipY_flipY]
  · rcases hside with hx | hy
    · exact Or.inl hx
    · right
      change w.2 = 1 - z.2 at hy
      change 1 - w.2 = z.2
      rw [hy, sub_sub_cancel]

lemma flip_crosses {n : ℕ} {K : Set (Space n)}
    (hc : Crosses K (fun z => z.1 - z.2)) :
    Crosses (flipSpace n '' K) (fun z => z.1 + z.2 - 1) := by
  obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hc
  refine ⟨⟨flipSpace n u, ⟨u, hu, rfl⟩, ?_⟩,
    ⟨flipSpace n v, ⟨v, hv, rfl⟩, ?_⟩⟩
  · change u.2.1 + (1 - u.2.2) - 1 < 0
    change u.2.1 - u.2.2 < 0 at hu'
    linarith
  · change 0 < v.2.1 + (1 - v.2.2) - 1
    change 0 < v.2.1 - v.2.2 at hv'
    linarith

private lemma flip_locus {n : ℕ} (K : Set (Space n)) (z : Z) :
    locus (flipSpace n '' K) z = locus K (flipY z) := by
  exact Set.ext fun p => mem_flip_slice K p z

private lemma flip_budget {n : ℕ} (B : Set (Euc n)) (K : Set (Space n)) :
    diagonalBudget B (flipSpace n '' K) (0,1) (1,0) =
      diagonalBudget B K (0,0) (1,1) := by
  simp only [diagonalBudget, flip_locus, flipY, sub_self, sub_zero]

theorem reflect_diagonal {n : ℕ} {B : Set (Euc n)}
    (main : ∀ L : Set (Space n), InSquare B L → HitsSides B L →
      Crosses L (fun z => z.1 + z.2 - 1) →
      (∀ p ∈ B.extremePoints ℝ, Incident (slice L p) (0,0) ∧ Incident (slice L p) (1,1)) →
      illuminationNumber L ≤ diagonalBudget B L (0,1) (1,0))
    {K : Set (Space n)} (h : InSquare B K) (hs : HitsSides B K)
    (hc : Crosses K (fun z => z.1 - z.2))
    (hi : ∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,1) ∧ Incident (slice K p) (1,0)) :
    illuminationNumber K ≤ diagonalBudget B K (0,0) (1,1) := by
  have hi' : ∀ p ∈ B.extremePoints ℝ,
      Incident (slice (flipSpace n '' K) p) (0,0) ∧
      Incident (slice (flipSpace n '' K) p) (1,1) := by
    intro p hp
    constructor
    · apply flip_incident
      simpa only [flipY, sub_zero] using (hi p hp).1
    · apply flip_incident
      simpa only [flipY, sub_self] using (hi p hp).2
  have hmain := main (flipSpace n '' K) (flip_inSquare h) (flip_hitsSides hs)
    (flip_crosses hc) hi'
  rw [illuminationNumber_affine_image, flip_budget] at hmain
  exact hmain

end ParallelPlanes
