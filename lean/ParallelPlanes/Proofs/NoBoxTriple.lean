-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.Proofs.ConeLimit
public import ParallelPlanes.Proofs.BoxSelect
public import ParallelPlanes.Proofs.QuadAvoid

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma mem_marksAt_iff {a : Mark t} {i : Fin t} :
    a ∈ marksAt P i ↔ a ∈ P ∧ a.1 = i := by
  unfold marksAt
  exact Finset.mem_filter

private lemma missing_quadrant {A : Finset (Mark t)} {s : Mark t → Quadrant}
    (hA : A.card = 3) (hinj : Set.InjOn s (A : Set (Mark t))) :
    ∃ q : Quadrant, ∀ r : Quadrant, r ≠ q → ∃ a ∈ A, s a = r := by
  have him : (A.image s).card = 3 :=
    (Finset.card_image_of_injOn hinj).trans hA
  have hfour : (Finset.univ : Finset Quadrant).card = 4 := by
    norm_num [Quadrant, Fintype.card_fun]
  have hdiff : (Finset.univ \ A.image s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hfour, him]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hdiff
  refine ⟨q, ?_⟩
  intro r hr
  apply Finset.mem_image.mp
  by_contra h
  have hm : r ∈ Finset.univ \ A.image s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
  rw [hq] at hm
  exact hr (Finset.mem_singleton.mp hm)

private def boxCoord (k : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma closure_avoided_three {W : Set Plane} (ho : IsOpen W)
    {L : Plane ≃ₗ[ℝ] Plane} {s : Quadrant}
    (hd : ∀ r, r ≠ s → Disjoint W (quad L r))
    {u : Plane} (hu : u ∈ closure W) :
    ∀ k, 0 ≤ signVal (s k) * L u k := by
  intro k
  let f : Plane →ₗ[ℝ] ℝ := (boxCoord k).comp L.toLinearMap
  have hclosed : IsClosed {v : Plane | 0 ≤ signVal (s k) * f v} :=
    isClosed_le continuous_const
      (continuous_const.mul f.continuous_of_finiteDimensional)
  have hsub : W ⊆ {v : Plane | 0 ≤ signVal (s k) * f v} := by
    intro v hv
    exact quad_avoided_three ho hd hv k
  exact closure_minimal hsub hclosed hu

private lemma opposite_in_weak_quadrant {L : Plane ≃ₗ[ℝ] Plane}
    {s : Quadrant} {u : Plane}
    (hpos : ∀ k, 0 ≤ signVal (s k) * L u k)
    (hneg : ∀ k, 0 ≤ signVal (s k) * L (-u) k) :
    u = 0 := by
  apply L.injective
  rw [map_zero]
  ext k
  have hn := hneg k
  rw [map_neg] at hn
  change 0 ≤ signVal (s k) * -(L u k) at hn
  rw [mul_neg, neg_nonneg] at hn
  have hs : signVal (s k) ≠ 0 := by
    cases s k <;> simp [signVal]
  have hz : signVal (s k) * L u k = 0 :=
    le_antisymm hn (hpos k)
  exact (mul_eq_zero.mp hz).resolve_left hs

theorem no_box_triple (hc : Bodies C) (hp : IsPacking C P) {i j : Fin t}
    (hi : (marksAt P i).card = 3) (hj : 2 ≤ (marksAt P j).card)
    (hne : j ≠ i) (hb : IsParallelotope (C i)) : False := by
  obtain ⟨L, s, hbox⟩ := box_select hc hp hb
  obtain ⟨q, hq⟩ := missing_quadrant hi hbox.1
  have hexternal : ∀ a ∈ marksAt P j, ∀ u ∈ closure (rays C a),
      ∀ k, 0 ≤ signVal (q k) * L u k := by
    intro a ha u hu
    obtain ⟨haP, haj⟩ := mem_marksAt_iff.mp ha
    have ho : IsOpen (rays C a) :=
      isOpen_illuminating_dirs (C a.1) a.2
    refine closure_avoided_three ho ?_ hu
    intro r hr
    obtain ⟨b, hbi, rfl⟩ := hq r hr
    obtain ⟨hbP, hbf⟩ := mem_marksAt_iff.mp hbi
    have hab : a ≠ b := by
      intro he
      exact hne (haj.symm.trans ((congrArg Prod.fst he).trans hbf))
    apply Set.disjoint_left.mpr
    intro v hva hvb
    exact hp.2 a haP b hbP hab ⟨v, hva, hbox.2 b hbi hvb⟩
  obtain ⟨a, ha, b, hbj, hab⟩ :=
    Finset.one_lt_card.mp (show 1 < (marksAt P j).card from hj)
  obtain ⟨haP, haj⟩ := mem_marksAt_iff.mp ha
  obtain ⟨hbP, hbj'⟩ := mem_marksAt_iff.mp hbj
  have hfirst : a.1 = b.1 := haj.trans hbj'.symm
  have halong : along (b.2 - a.2) (b.2 - a.2) :=
    ⟨1, zero_lt_one, one_smul ℝ _⟩
  obtain ⟨hpos, hneg⟩ := chord_limit hc hp haP hbP hfirst halong
  have hz : b.2 - a.2 = 0 :=
    opposite_in_weak_quadrant
      (hexternal a ha _ hpos) (hexternal b hbj _ hneg)
  exact hab (Prod.ext hfirst (sub_eq_zero.mp hz).symm)

end ParallelPlanes
