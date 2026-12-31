-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma ker_multiple {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0)
    {x y : Plane} (hx : x ≠ 0) (hfx : f x = 0) (hfy : f y = 0) :
    ∃ r : ℝ, r • x = y := by
  obtain ⟨v,_,_,hs⟩ := axis_kernel_generator f hf
  obtain ⟨a,ha⟩ := hs x hfx
  obtain ⟨b,hb⟩ := hs y hfy
  have hne : a ≠ 0 := by
    intro h
    apply hx
    rw [← ha,h,zero_smul]
  exact ⟨b/a,by rw [← ha,smul_smul,div_mul_cancel₀ _ hne,hb]⟩

private lemma marksAt_antipodal (hc : Bodies C) (hp : IsPacking C P)
    {i : Fin t} {a b : Mark t}
    (ha : a ∈ marksAt P i) (hb : b ∈ marksAt P i) (hab : a ≠ b) :
    AreAntipodal (C i) a.2 b.2 := by
  unfold marksAt at ha hb
  obtain ⟨haP, hai⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbP, hbi⟩ := Finset.mem_filter.mp hb
  have hne : a.2 ≠ b.2 := by
    intro he
    exact hab (Prod.ext (hai.trans hbi.symm) he)
  have haF := hp.1 a haP
  have hbF := hp.1 b hbP
  have hn := hp.2 a haP b hbP hab
  rw [hai] at haF
  rw [hbi] at hbF
  rw [hai, hbi] at hn
  exact (not_areCompatible_iff_areAntipodal (hc i) haF hbF hne).mp hn

private lemma antipodal_triple_not_flat {K : Set Plane} {a b c : Plane}
    (hab : AreAntipodal K a b) (hac : AreAntipodal K a c)
    (hbc : AreAntipodal K b c)
    (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (hf₁ : f a = f b) (hf₂ : f a = f c) : False := by
  obtain ⟨_, hb, u, hu, hU⟩ := hab
  obtain ⟨_, hc, v, hv, hV⟩ := hac
  obtain ⟨_, _, w, hw, _⟩ := hbc
  have hba : b - a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact hu.ne (congrArg u he.symm)
  have hfb : f (b - a) = 0 := by
    rw [map_sub, hf₁, sub_self]
  have hfc : f (c - a) = 0 := by
    rw [map_sub, hf₂, sub_self]
  obtain ⟨r, hr⟩ := ker_multiple hf hba hfb hfc
  have hval (g : Plane →ₗ[ℝ] ℝ) :
      g c - g a = r * (g b - g a) := by
    rw [← map_sub, ← hr, map_smul, map_sub, smul_eq_mul]
  have hr₀ : 0 ≤ r := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
    rw [zero_mul, ← hval u]
    exact sub_nonneg.mpr (hU c hc).1
  have hr₁ : r ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
    rw [one_mul, ← hval u]
    exact sub_le_sub (hU c hc).2 le_rfl
  have hr₂ : 1 ≤ r := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hv)
    rw [one_mul]
    calc
      v c - v a = r * (v b - v a) := hval v
      _ ≤ r * (v c - v a) :=
        mul_le_mul_of_nonneg_left (sub_le_sub (hV b hb).2 le_rfl) hr₀
  have he := hval w
  rw [le_antisymm hr₁ hr₂, one_mul] at he
  linarith only [hw, he]

theorem no_flat_triple (hc : Bodies C) (hp : IsPacking C P) {i : Fin t}
    (hi : 3 ≤ (marksAt P i).card) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ a ∈ marksAt P i, ∀ b ∈ marksAt P i, f a.2 = f b.2) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp
    (show 0 < (marksAt P i).card by omega)
  have herase : 1 < ((marksAt P i).erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp
    (show 0 < ((marksAt P i).erase a).card by omega)
  have herase' : 0 < (((marksAt P i).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb']
    omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp herase'
  obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb'
  obtain ⟨hcb, hc''⟩ := Finset.mem_erase.mp hc'
  obtain ⟨hca, hcm⟩ := Finset.mem_erase.mp hc''
  exact antipodal_triple_not_flat
    (marksAt_antipodal hc hp ha hb hba.symm)
    (marksAt_antipodal hc hp ha hcm hca.symm)
    (marksAt_antipodal hc hp hb hcm hcb.symm)
    f hf (h a ha b hb) (h a ha c hcm)

end ParallelPlanes
