-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Polygon

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem half_enumeration {E : Set ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hn : (E ∩ Ico 0 360).ncard = 2*k) (hs : ∀ q, q ∈ E ↔ q+180 ∈ E) :
    ∃ a : ℕ → ℝ, StrictMono a ∧ (∀ i, a (i+k) = a i + 180) ∧
      (∀ i, a i ∈ E) ∧ (∀ i q, a i < q → q < a (i+1) → q ∉ E) := by
  let L := E ∩ Ico 0 180
  let R := E ∩ Ico 180 360
  have hf := Set.finite_of_ncard_pos (show 0 < (E ∩ Ico 0 360).ncard by omega)
  have hu : L ∪ R = E ∩ Ico 0 360 := by
    ext q
    simp only [L,R,mem_union,mem_inter_iff,mem_Ico]
    grind
  rw [← hu] at hn hf
  have hd : Disjoint L R := Set.disjoint_left.mpr (fun _ hp hq => hp.2.2.not_ge hq.2.1)
  have hL := (Set.finite_union.mp hf).1
  have hR := (Set.finite_union.mp hf).2
  have hb : BijOn (fun q => q+180) L R := by
    refine ⟨fun q h => ⟨(hs q).mp h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩,
      fun _ _ _ _ he => add_right_cancel he,?_⟩
    intro q h
    refine ⟨q-180,⟨(hs _).mpr (by rw [sub_add_cancel]; exact h.1),
      by constructor <;> linarith [h.2.1,h.2.2]⟩,sub_add_cancel _ _⟩
  rw [Set.ncard_union_eq hd hL hR,← hb.ncard_eq] at hn
  let S := hL.toFinset
  have hS : S.card = k := by
    have he : L.ncard = S.card := by rw [← Set.ncard_coe_finset,show (S : Set ℝ) = L from hL.coe_toFinset]
    omega
  let f := S.orderEmbOfFin hS
  have hmem (j : Fin k) : f j ∈ L :=
    hL.mem_toFinset.mp (S.orderEmbOfFin_mem hS j)
  have hk0 : 0 < k := by omega
  let j (i : ℕ) : Fin k := ⟨i%k,Nat.mod_lt i hk0⟩
  let a (i : ℕ) := f (j i) + (i/k : ℕ) * (180 : ℝ)
  have hmono : StrictMono a := by
    intro x y hxy
    rcases (show x/k ≤ y/k from Nat.div_le_div_right hxy.le).eq_or_lt with h|h
    · have he := Nat.div_add_mod x k
      rw [h] at he
      have hlt : j x < j y := Fin.mk_lt_mk.mpr (by have := Nat.div_add_mod y k; omega)
      dsimp only [a]
      rw [h]
      exact add_lt_add_left (f.strictMono hlt) _
    have hgap : (x/k : ℕ) + (1 : ℝ) ≤ (y/k : ℕ) :=
      by exact_mod_cast (show x/k+1 ≤ y/k by omega)
    dsimp only [a]
    linarith [(hmem (j x)).2.2,(hmem (j y)).2.1]
  have hshift (i : ℕ) : a (i+k) = a i+180 := by
    have he : j (i+k) = j i := Fin.ext (Nat.add_mod_right i k)
    dsimp only [a]
    rw [he,Nat.add_div_right _ hk0]
    push_cast
    ring
  have hstep (x : ℝ) (m : ℕ) : x ∈ E ↔ x + m*180 ∈ E := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hs _
  have hall (i : ℕ) : a i ∈ E := (hstep _ _).mp (hmem (j i)).1
  refine ⟨a,hmono,hshift,hall,?_⟩
  intro i q hq hq' hqE
  have h0 : 0 ≤ q := by
    have h0 : 0 ≤ a i := add_nonneg (hmem _).2.1 (by positivity)
    exact h0.trans hq.le
  let m := ⌊q/180⌋₊
  have hlo : (m : ℝ) ≤ q/180 := Nat.floor_le (by positivity)
  have hhi : q/180 < m+1 := Nat.lt_floor_add_one _
  let y := q - m*180
  have hy : y ∈ L := ⟨(hstep _ m).mpr (by unfold y; rw [sub_add_cancel]; exact hqE),
    by unfold y; constructor <;> linarith⟩
  obtain ⟨l,hl⟩ : y ∈ Set.range f := by
    rw [show Set.range f = (S : Set ℝ) from S.range_orderEmbOfFin hS]
    exact hL.mem_toFinset.mpr hy
  have hbase : a l.val = y := by
    have hj : j l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
    simp [a,hj,Nat.div_eq_of_lt l.isLt,hl]
  have hrep (u : ℕ) : a (l.val+u*k) = y+u*180 := by
    induction u with
    | zero => simp [hbase]
    | succ u ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,hshift,ih]
      push_cast
      ring
  have hqeq : a (l.val+m*k) = q := by rw [hrep]; exact sub_add_cancel _ _
  rw [← hqeq] at hq hq'
  have := hmono.lt_iff_lt.mp hq
  have := hmono.lt_iff_lt.mp hq'
  omega

end ParallelPlanes
