-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TriUse
public import ParallelPlanes.Proofs.TriForms
public import ParallelPlanes.Proofs.AngleWedge
public import ParallelPlanes.Proofs.PackTuple

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma left_period (a : ℝ) : leftForm (a+360) = leftForm a := by
  ext x
  simp [leftForm,unitVecDeg_periodic]

/-- Two equal base angles determine the three light intervals of a triangle. -/
theorem realize_triangle (a p : ℝ) (hp : 0 < p) (hp' : p ≤ 60) :
    ∃ K, Realizes K a p := by
  obtain ⟨h,c,hc,he⟩ := tri_forms a p hp hp'
  refine ⟨_,realize_forms hp hp' h ?_ ?_ ?_⟩
  · have hl := angle_wedge (a-180+p) p hp (by linarith)
    rw [show a-180+p+180-p = a by ring] at hl
    have he' : leftForm (a+180+p) = leftForm (a-180+p) := by
      rw [show a+180+p = (a-180+p)+360 by ring, left_period]
    rw [he,he']
    intro θ
    rw [← hl θ]
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc, and_comm]
  · rw [he]
    intro θ
    rw [← angle_wedge a p hp (by linarith) θ]
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc]
  · have ht := angle_wedge (a+180-p) (180-2*p) (by linarith) (by linarith)
    rw [show a+180-p+180-(180-2*p) = a+180+p by ring] at ht
    exact ht

theorem rotate_vertex {K : Set Plane} {a p : ℝ} (h : AngularVertex K a p) :
    AngularVertex K (a-360) p := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,?_⟩
  intro θ
  rw [he θ]
  constructor
  · rintro ⟨m,h1,h2⟩
    refine ⟨m-1,?_⟩
    rw [Int.cast_sub,Int.cast_one]
    constructor <;> linarith
  · rintro ⟨m,h1,h2⟩
    refine ⟨m+1,?_⟩
    rw [Int.cast_add,Int.cast_one]
    constructor <;> linarith

theorem vertex_pack {t : ℕ} {C : Family t} (hc : Bodies C)
    {m : ℕ} (a b : Fin m → ℕ)
    (ho : ∀ i j, i < j → b i ≤ a j) (hb : ∀ i, b i ≤ 360)
    (hv : ∀ i, ∃ j, AngularVertex (C j) (a i : ℝ) ((b i : ℝ) - a i)) :
    m ≤ packing C := by
  choose j x hx he using hv
  let f : Fin m → Boundary C := fun i => ⟨(j i,x i),hx i⟩
  have sep : ∀ i k, i < k → ∀ q, Lit (f i) q → Lit (f k) q → False := by
    intro i k hik q hi hk
    obtain ⟨n,hn,hn'⟩ := (he i q).mp hi
    obtain ⟨r,hr,hr'⟩ := (he k q).mp hk
    have hle : (b i : ℝ) ≤ a k := by exact_mod_cast ho i k hik
    have hb' : (b k : ℝ) ≤ 360 := by exact_mod_cast hb k
    have hnr : n < r := by
      have : (n : ℝ) < r := by linarith
      exact_mod_cast this
    have hne : (n : ℝ) + 1 ≤ r := by exact_mod_cast (show n + 1 ≤ r by omega)
    linarith [Nat.cast_nonneg (α := ℝ) (a i)]
  refine packing_tuple hc m f ?_
  rintro i k hne ⟨q,hi,hk⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact sep i k h q hi hk
  · exact sep k i h q hk hi

end ParallelPlanes
