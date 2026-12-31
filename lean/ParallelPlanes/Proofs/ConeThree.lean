-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

private lemma cone_neighborhood {E : Type*} [TopologicalSpace E]
    {S U : Set E} {x : E} (hx : x ∈ closure S) (ho : IsOpen U) (hu : x ∈ U) :
    ∃ y ∈ S, y ∈ U := by
  by_contra h
  have hsub : S ⊆ Uᶜ := by
    intro y hy hy'
    exact h ⟨y, hy, hy'⟩
  exact (closure_minimal hsub ho.isClosed_compl hx) hu

private lemma cone_plane_span {u : Plane} (hu : u ≠ 0) :
    ∃ v : Plane, ∀ x : Plane, ∃ a b : ℝ, x = a • u + b • v := by
  obtain ⟨i, j, hij, hi⟩ :
      ∃ i j : Fin 2, i ≠ j ∧ u i ≠ 0 := by
    by_cases h : u 0 = 0
    · refine ⟨1, 0, by decide, ?_⟩
      intro h1
      apply hu
      ext k
      fin_cases k
      · exact h
      · exact h1
    · exact ⟨0, 1, by decide, h⟩
  let v : Plane :=
    WithLp.toLp 2 (fun k : Fin 2 => if k = i then (0 : ℝ) else 1)
  have vi : v i = 0 := by
    change (if i = i then (0 : ℝ) else 1) = 0
    simp
  have vj : v j = 1 := by
    change (if j = i then (0 : ℝ) else 1) = 1
    simp [Ne.symm hij]
  refine ⟨v, ?_⟩
  intro x
  refine ⟨x i / u i, x j - x i / u i * u j, ?_⟩
  ext k
  change x k = (x i / u i) * u k + (x j - x i / u i * u j) * v k
  have hk : k = i ∨ k = j := by omega
  rcases hk with hk | hk
  · rw [hk, vi, mul_zero, add_zero, div_mul_cancel₀ _ hi]
  · rw [hk, vj, mul_one]
    ring

private lemma cone_add {S : Set Plane} (hv : Convex ℝ S)
    (hs : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r • x ∈ S)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S := by
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
    hv hx hy (by norm_num) (by norm_num) (by norm_num)
  have h := hs _ hmid 2 (by norm_num)
  rw [smul_add, smul_smul, smul_smul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h
  exact h

private lemma cone_shift {S : Set Plane} (ho : IsOpen S) (hv : Convex ℝ S)
    (hs : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r • x ∈ S)
    {u v : Plane} (hm : u ∈ closure S)
    {a b : ℝ} (hx : a • u + v ∈ S) (hab : a < b) :
    b • u + v ∈ S := by
  let r := b - a
  have hr : 0 < r := sub_pos.mpr hab
  have har : a + r = b := by
    dsimp [r]
    ring
  have hf : Continuous (fun y : Plane => (a • u + v) + r • (u - y)) := by
    fun_prop
  have h0 : (a • u + v) + r • (u - u) ∈ S := by
    simpa only [sub_self, smul_zero, add_zero] using hx
  obtain ⟨y, hy, hxy⟩ := cone_neighborhood hm (ho.preimage hf) h0
  change (a • u + v) + r • (u - y) ∈ S at hxy
  have h := cone_add hv hs hxy (hs y hy r hr)
  rw [add_assoc, ← smul_add, sub_add_cancel, add_right_comm,
    ← add_smul, har] at h
  exact h

private lemma cone_side {S : Set Plane} (ho : IsOpen S)
    (hs : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r • x ∈ S)
    {u v : Plane} (hm : u ∈ closure S)
    (hspan : ∀ x : Plane, ∃ a b : ℝ, x = a • u + b • v) :
    (∃ a : ℝ, a • u + v ∈ S) ∨ (∃ a : ℝ, a • u + (-v) ∈ S) := by
  obtain ⟨x, hx, _⟩ := cone_neighborhood hm isOpen_univ (mem_univ u)
  obtain ⟨a, b, rfl⟩ := hspan x
  have hpos (w : Plane) (d : ℝ) (hd : 0 < d)
      (h : a • u + d • w ∈ S) : ∃ c : ℝ, c • u + w ∈ S := by
    refine ⟨d⁻¹ * a, ?_⟩
    have h' := hs _ h d⁻¹ (inv_pos.mpr hd)
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at h'
    exact h'
  rcases lt_trichotomy b 0 with hb | hb | hb
  · right
    apply hpos (-v) (-b) (neg_pos.mpr hb)
    simpa only [neg_smul, smul_neg, neg_neg] using hx
  · left
    subst b
    have hz : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact le_rfl
    have hf : Continuous (fun d : ℝ => a • u + d • v) := by
      fun_prop
    obtain ⟨d, hd, hd'⟩ := cone_neighborhood hz (ho.preimage hf) hx
    exact hpos v d hd hd'
  · exact Or.inl (hpos v b hb hx)

theorem cones_three {A : Fin 3 → Set Plane} (ho : ∀ i, IsOpen (A i))
    (hv : ∀ i, Convex ℝ (A i)) (hs : ∀ i, ∀ x ∈ A i, ∀ r : ℝ, 0 < r → r • x ∈ A i)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    {u : Plane} (hu : u ≠ 0) (hm : ∀ i, u ∈ closure (A i)) : False := by
  obtain ⟨v, hspan⟩ := cone_plane_span hu
  have side (i : Fin 3) :
      (∃ a : ℝ, a • u + v ∈ A i) ∨ (∃ a : ℝ, a • u + (-v) ∈ A i) :=
    cone_side (ho i) (hs i) (hm i) hspan
  have incompatible (i j : Fin 3) (hij : i ≠ j) (w : Plane)
      (hi : ∃ a : ℝ, a • u + w ∈ A i)
      (hj : ∃ b : ℝ, b • u + w ∈ A j) : False := by
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    obtain ⟨d, hdm⟩ := exists_gt (max a b)
    have had : a < d := lt_of_le_of_lt (le_max_left a b) hdm
    have hbd : b < d := lt_of_le_of_lt (le_max_right a b) hdm
    have hi' : d • u + w ∈ A i :=
      cone_shift (ho i) (hv i) (hs i) (hm i) ha had
    have hj' : d • u + w ∈ A j :=
      cone_shift (ho j) (hv j) (hs j) (hm j) hb hbd
    exact Set.disjoint_left.mp (hd hij) hi' hj'
  rcases side 0 with h0 | h0
  · have h1 := (side 1).resolve_left (incompatible 0 1 (by decide) v h0)
    have h2 := (side 2).resolve_left (incompatible 0 2 (by decide) v h0)
    exact incompatible 1 2 (by decide) (-v) h1 h2
  · have h1 := (side 1).resolve_right (incompatible 0 1 (by decide) (-v) h0)
    have h2 := (side 2).resolve_right (incompatible 0 2 (by decide) (-v) h0)
    exact incompatible 1 2 (by decide) v h1 h2

theorem cone_at_most_two (hc : Bodies C) (hp : IsPacking C P)
    {a b c : Mark t} (ha : a ∈ P) (hb : b ∈ P) (hd : c ∈ P)
    (hab : a ≠ b) (hac : a ≠ c) {u : Plane} (hu : u ≠ 0)
    (hua : u ∈ closure (rays C a)) (hub : u ∈ closure (rays C b))
    (huc : u ∈ closure (rays C c)) : b = c := by
  by_contra hbc
  let f : Fin 3 → Mark t := ![a, b, c]
  have hmem (i : Fin 3) : f i ∈ P := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab h).elim
    · exact (hac h).elim
    · exact (hab h.symm).elim
    · rfl
    · exact (hbc h).elim
    · exact (hac h.symm).elim
    · exact (hbc h.symm).elim
    · rfl
  refine cones_three (A := fun i => rays C (f i)) ?_ ?_ ?_ ?_ hu ?_
  · intro i
    exact isOpen_illuminating_dirs (C (f i).1) (f i).2
  · intro i
    exact convex_illuminating_dirs (hc (f i).1).convex
      (hp.1 (f i) (hmem i)) (hc (f i).1).isClosed
  · intro i x hx r hr
    exact illuminates_smul_pos hr hx
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hp.2 (f i) (hmem i) (f j) (hmem j)
      (fun h => hij (hinj h)) ⟨x, hx, hy⟩
  · intro i
    fin_cases i
    · exact hua
    · exact hub
    · exact huc

end ParallelPlanes
