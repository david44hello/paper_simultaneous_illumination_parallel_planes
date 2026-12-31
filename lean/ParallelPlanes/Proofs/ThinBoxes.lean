-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.Proofs.Pack
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private def thinCoord (i : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def thinVec (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

private def thinForms (a : ℝ) : Fin 2 → (Plane →ₗ[ℝ] ℝ) :=
  ![thinCoord 1 - a • thinCoord 0, (a + 1) • thinCoord 0 - thinCoord 1]

private lemma thinForms_independent (a : ℝ) :
    LinearIndependent ℝ (thinForms a) := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  rw [Fin.sum_univ_two] at h
  have h₀ := congrArg
    (fun L : Plane →ₗ[ℝ] ℝ => L (thinVec 1 (a + 1))) h
  have h₁ := congrArg
    (fun L : Plane →ₗ[ℝ] ℝ => L (thinVec 1 a)) h
  change g 0 * (a + 1 - a * 1) + g 1 * ((a + 1) * 1 - (a + 1)) = 0 at h₀
  change g 0 * (a - a * 1) + g 1 * ((a + 1) * 1 - a) = 0 at h₁
  ring_nf at h₀ h₁
  fin_cases i
  · exact h₀
  · exact h₁

private def thinBody (a : ℝ) : Set Plane :=
  {x | ∀ j : Fin 2, thinForms a j x ∈ Icc (0 : ℝ) 1}

private lemma thinBody_spec (a : ℝ) :
    IsConvexBody (thinBody a) ∧ IsParallelotope (thinBody a) := by
  have h := parallelogram_of_forms_orthant_equiv (thinForms_independent a)
  exact ⟨h.1, h.2.1⟩

private def thinTip (a : ℝ) : Plane :=
  thinVec 2 (2 * a + 1)

private lemma thinTip_eval (a : ℝ) (j : Fin 2) :
    thinForms a j (thinTip a) = 1 := by
  fin_cases j
  · change 2 * a + 1 - a * 2 = 1
    ring
  · change (a + 1) * 2 - (2 * a + 1) = 1
    ring

private lemma thinTip_ne_zero (a : ℝ) : thinTip a ≠ 0 := by
  intro he
  have h := thinTip_eval a 0
  rw [he, map_zero] at h
  exact zero_ne_one h

private lemma thinBody_interior_strict (a : ℝ) {x : Plane}
    (hx : x ∈ interior (thinBody a)) (j : Fin 2) :
    thinForms a j x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨_, s, hs, hsx⟩ :=
    illuminates_of_mem_interior (thinTip_ne_zero a) hx
  obtain ⟨_, r, hr, hrx⟩ :=
    illuminates_of_mem_interior (neg_ne_zero.mpr (thinTip_ne_zero a)) hx
  have hsm : x + s • thinTip a ∈ thinBody a := interior_subset hsx
  have hrm : x + r • (-thinTip a) ∈ thinBody a := interior_subset hrx
  have hu : thinForms a j (x + s • thinTip a) ≤ 1 := (hsm j).2
  have hl : 0 ≤ thinForms a j (x + r • (-thinTip a)) := (hrm j).1
  rw [map_add, map_smul, thinTip_eval, smul_eq_mul] at hu
  rw [map_add, map_smul, map_neg, thinTip_eval, smul_eq_mul] at hl
  constructor
  · linarith only [hr, hl]
  · linarith only [hs, hu]

private def thinCorner (a : ℝ) (b : Bool) : Plane :=
  if b then thinTip a else 0

private lemma thinCorner_eval (a : ℝ) (b : Bool) (j : Fin 2) :
    thinForms a j (thinCorner a b) = if b then (1 : ℝ) else 0 := by
  cases b <;> simp [thinCorner, thinTip_eval]

private lemma thinCorner_injective (a : ℝ) :
    Function.Injective (thinCorner a) := by
  intro b c h
  have he := congrArg (fun x : Plane => thinForms a 0 x) h
  change thinForms a 0 (thinCorner a b) = thinForms a 0 (thinCorner a c) at he
  rw [thinCorner_eval, thinCorner_eval] at he
  cases b <;> cases c <;> simp at he ⊢

private lemma thinCorner_frontier (a : ℝ) (b : Bool) :
    thinCorner a b ∈ frontier (thinBody a) := by
  rw [(thinBody_spec a).1.frontier_eq_sdiff]
  constructor
  · intro j
    rw [thinCorner_eval]
    cases b <;> norm_num [Set.mem_Icc]
  · intro h
    have hj := thinBody_interior_strict a h 0
    rw [thinCorner_eval] at hj
    cases b <;> norm_num [Set.mem_Ioo] at hj

private lemma thin_light_sign {a : ℝ} {b : Bool} {u : Plane}
    (h : Illuminates (thinBody a) u (thinCorner a b)) (j : Fin 2) :
    if b then thinForms a j u < 0 else 0 < thinForms a j u := by
  obtain ⟨_, s, hs, hm⟩ := h
  have h' := thinBody_interior_strict a hm j
  rw [map_add, thinCorner_eval, map_smul, smul_eq_mul] at h'
  cases b
  · change 0 < thinForms a j u
    have hp : 0 < 0 + s * thinForms a j u := h'.1
    by_contra! hn
    linarith only [hp, mul_nonpos_of_nonneg_of_nonpos hs.le hn]
  · change thinForms a j u < 0
    have hn : 1 + s * thinForms a j u < 1 := h'.2
    by_contra! hp
    linarith only [hn, mul_nonneg hs.le hp]

private lemma thin_light_region {a : ℝ} {b : Bool} {u : Plane}
    (h : Illuminates (thinBody a) u (thinCorner a b)) :
    (b = false ∧ 0 < u 0 ∧ a * u 0 < u 1 ∧ u 1 < (a + 1) * u 0) ∨
    (b = true ∧ u 0 < 0 ∧ u 1 < a * u 0 ∧ (a + 1) * u 0 < u 1) := by
  have h₀ := thin_light_sign h 0
  have h₁ := thin_light_sign h 1
  cases b
  · change 0 < u 1 - a * u 0 at h₀
    change 0 < (a + 1) * u 0 - u 1 at h₁
    have hx : 0 < u 0 := by
      rw [add_mul, one_mul] at h₁
      linarith only [h₀, h₁]
    exact Or.inl ⟨rfl, hx, sub_pos.mp h₀, sub_pos.mp h₁⟩
  · change u 1 - a * u 0 < 0 at h₀
    change (a + 1) * u 0 - u 1 < 0 at h₁
    have hx : u 0 < 0 := by
      rw [add_mul, one_mul] at h₁
      linarith only [h₀, h₁]
    exact Or.inr ⟨rfl, hx, sub_neg.mp h₀, sub_neg.mp h₁⟩

private lemma thin_light_overlap {a d : ℝ} {b c : Bool} {u : Plane}
    (h : Illuminates (thinBody a) u (thinCorner a b))
    (h' : Illuminates (thinBody d) u (thinCorner d c)) :
    b = c ∧ d < a + 1 := by
  rcases thin_light_region h with ⟨hb, hx, _, hy⟩ | ⟨hb, hx, _, hy⟩ <;>
    rcases thin_light_region h' with ⟨hc, hx', hy', _⟩ | ⟨hc, hx', hy', _⟩
  · refine ⟨hb.trans hc.symm, ?_⟩
    by_contra! hd
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hd hx.le)) (hy'.trans hy)
  · exact False.elim (lt_asymm hx hx')
  · exact False.elim (lt_asymm hx hx')
  · refine ⟨hb.trans hc.symm, ?_⟩
    by_contra! hd
    exact (not_lt_of_ge (mul_le_mul_of_nonpos_right hd hx.le)) (hy.trans hy')

private def thinFamily (t : ℕ) : Family t :=
  fun i => thinBody (i.val : ℝ)

private def thinMarks (t : ℕ) : (Fin t × Bool) ↪ Mark t where
  toFun p := (p.1, thinCorner (p.1.val : ℝ) p.2)
  inj' := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    change (i, thinCorner (i.val : ℝ) b) =
      (j, thinCorner (j.val : ℝ) c) at h
    have hij : i = j := congrArg Prod.fst h
    subst j
    have hbc : b = c :=
      thinCorner_injective (i.val : ℝ) (congrArg Prod.snd h)
    subst c
    rfl

private lemma thin_isPacking (t : ℕ) :
    IsPacking (thinFamily t) (Finset.univ.map (thinMarks t)) := by
  constructor
  · intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
    exact thinCorner_frontier (p.1.val : ℝ) p.2
  · intro a ha b hb hab
    obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨⟨j, r⟩, _, rfl⟩ := Finset.mem_map.mp hb
    rintro ⟨u, hu, hv⟩
    change Illuminates (thinBody (i.val : ℝ)) u
      (thinCorner (i.val : ℝ) s) at hu
    change Illuminates (thinBody (j.val : ℝ)) u
      (thinCorner (j.val : ℝ) r) at hv
    obtain ⟨hsr, hji⟩ := thin_light_overlap hu hv
    have hij := (thin_light_overlap hv hu).2
    have h₁ : j.val < i.val + 1 := by exact_mod_cast hji
    have h₂ : i.val < j.val + 1 := by exact_mod_cast hij
    have he : i = j := by
      apply Fin.ext
      omega
    subst j
    subst r
    exact hab rfl

private lemma thin_packing_bounded (h : Bodies C) :
    BddAbove {m : ℕ | ∃ Q : Finset (Mark t), IsPacking C Q ∧ Q.card = m} := by
  obtain ⟨U, _, hU⟩ := simultaneous_attained h
  refine ⟨U.card, ?_⟩
  rintro m ⟨Q, hQ, rfl⟩
  have hserve : ∀ a : ↥Q, ∃ u : ↥U,
      Illuminates (C a.val.1) u.val a.val.2 := by
    intro a
    obtain ⟨u, hu, hux⟩ := hU a.val.1 a.val.2 (hQ.1 a.val a.property)
    exact ⟨⟨u, hu⟩, hux⟩
  choose f hf using hserve
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    apply hQ.2 a.val a.property b.val b.property hne
    refine ⟨(f a).val, hf a, ?_⟩
    rw [hab]
    exact hf b
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem thin_parallelograms (t : ℕ) :
    ∃ C : Family t, Bodies C ∧ (∀ i, IsParallelotope (C i)) ∧ 2*t ≤ packing C := by
  have hC : Bodies (thinFamily t) := fun i => (thinBody_spec (i.val : ℝ)).1
  refine ⟨thinFamily t, hC, fun i => (thinBody_spec (i.val : ℝ)).2, ?_⟩
  unfold packing
  apply le_csSup (thin_packing_bounded hC)
  refine ⟨Finset.univ.map (thinMarks t), thin_isPacking t, ?_⟩
  simp [Fintype.card_prod, Nat.mul_comm]

end ParallelPlanes
