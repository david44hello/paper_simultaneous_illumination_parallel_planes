-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Grid

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma int_mul_ediv_add_emod (a : ℤ) (n : ℕ) (hn : 0 < n) :
    (n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ) = a := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    have hneg : ∀ x : ℕ, Int.negSucc x = -(((x + 1 : ℕ) : ℤ)) := fun x => by omega
    cases a with
    | ofNat m =>
      have hdiv : Int.ofNat m / ((k + 1 : ℕ) : ℤ) = ((m / (k + 1) : ℕ) : ℤ) := rfl
      have hmod : Int.ofNat m % ((k + 1 : ℕ) : ℤ) = ((m % (k + 1) : ℕ) : ℤ) := rfl
      rw [hdiv, hmod]
      have hnat : (k + 1) * (m / (k + 1)) + m % (k + 1) = m := Nat.div_add_mod m (k + 1)
      have hcast : (((k + 1) * (m / (k + 1)) + m % (k + 1) : ℕ) : ℤ) = (m : ℤ) :=
        congrArg Nat.cast hnat
      simp only [Nat.cast_add, Nat.cast_mul] at hcast
      change ((k + 1 : ℕ) : ℤ) * ((m / (k + 1) : ℕ) : ℤ) + ((m % (k + 1) : ℕ) : ℤ) = (m : ℤ)
      rw [Nat.cast_add]
      exact hcast
    | negSucc m =>
      have hdiv : Int.negSucc m / ((k + 1 : ℕ) : ℤ) = Int.negSucc (m / (k + 1)) := rfl
      have hmod : Int.negSucc m % ((k + 1 : ℕ) : ℤ) =
          Int.subNatNat (k + 1) (m % (k + 1) + 1) := rfl
      have hlt : m % (k + 1) < k + 1 := Nat.mod_lt m hk
      have hsub : Int.subNatNat (k + 1) (m % (k + 1) + 1) =
          (((k + 1) - (m % (k + 1) + 1) : ℕ) : ℤ) := by
        unfold Int.subNatNat
        have hzero : (m % (k + 1) + 1) - (k + 1) = 0 := Nat.sub_eq_zero_of_le hlt
        rw [hzero]
        rfl
      rw [hdiv, hmod, hsub, hneg (m / (k + 1)), hneg m]
      have hnat : (k + 1) * (m / (k + 1)) + m % (k + 1) = m := Nat.div_add_mod m (k + 1)
      have h1 : (((k + 1) - (m % (k + 1) + 1) : ℕ) : ℤ) =
          ((k + 1 : ℕ) : ℤ) - ((m % (k + 1) + 1 : ℕ) : ℤ) := by omega
      rw [h1]
      have hcast : (((k + 1) * (m / (k + 1)) + m % (k + 1) : ℕ) : ℤ) = (m : ℤ) :=
        congrArg Nat.cast hnat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hcast ⊢
      linear_combination -hcast

private lemma int_mul_ediv_add_emod_pos {d : ℤ} (hd : 0 < d) (a : ℤ) :
    d * (a / d) + a % d = a := by
  have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (le_of_lt hd)
  rw [← hdn]
  exact int_mul_ediv_add_emod a d.toNat (by omega)

private lemma int_ediv_emod_unique {d a q r : ℤ} (hd : 0 < d)
    (heq : d * q + r = a) (hr0 : 0 ≤ r) (hrd : r < d) :
    a / d = q ∧ a % d = r := by
  have hdiv : d * (a / d) + a % d = a := int_mul_ediv_add_emod_pos hd a
  have hm0 : 0 ≤ a % d := Int.emod_nonneg a (ne_of_gt hd)
  have hmd : a % d < d := Int.emod_lt_of_pos a hd
  have hq : a / d = q := by
    rcases lt_trichotomy (a / d) q with hlt | heq' | hgt
    · exfalso
      have h1 : a / d + 1 ≤ q := by omega
      have hmul : d * (a / d + 1) ≤ d * q := mul_le_mul_of_nonneg_left h1 (le_of_lt hd)
      have hdiff : d * (a / d + 1) - d * q = (d - a % d) + r := by
        linear_combination hdiv - heq
      linarith
    · exact heq'
    · exfalso
      have h1 : q + 1 ≤ a / d := by omega
      have hmul : d * (q + 1) ≤ d * (a / d) := mul_le_mul_of_nonneg_left h1 (le_of_lt hd)
      have hdiff : d * (q + 1) - d * (a / d) = (d - r) + a % d := by
        linear_combination heq - hdiv
      linarith
  refine ⟨hq, ?_⟩
  linear_combination hdiv - heq - d * hq

variable {n t : ℕ} {x : ℤ → ℝ} {y : Fin n → ℕ}

theorem grid_reduce (hn : 2 ≤ n) (h : ∀ i, y i < afterStep n y i 1) :
    StrictMono (gridLift n y) ∧ (∀ z : ℤ, gridLift n y (z+n) = gridLift n y z + 360) ∧
    (∀ i : Fin n, ∀ k : ℕ, gridLift n y (i.val + k : ℤ) = afterStep n y i k) ∧
    (∀ i : Fin n, gridLift n y i.val = (y i : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hnz : (0 : ℤ) < (n : ℤ) := by omega
  have hshift_mul : ∀ z q : ℤ, gridLift n y (z + q * (n : ℤ)) = gridLift n y z + (q : ℝ) * 360 := by
    intro z q
    have hr0 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (ne_of_gt hnz)
    have hrn : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hnz
    have hdiv : (n : ℤ) * (z / (n : ℤ)) + z % (n : ℤ) = z := int_mul_ediv_add_emod z n hn0
    have heq : (n : ℤ) * (z / (n : ℤ) + q) + z % (n : ℤ) = z + q * (n : ℤ) := by
      linear_combination hdiv
    have ⟨hq', hr'⟩ := int_ediv_emod_unique hnz heq hr0 hrn
    unfold gridLift
    rw [hr', hq', Int.cast_add]
    ring
  have hshift : ∀ z : ℤ, gridLift n y (z + n) = gridLift n y z + 360 := by
    intro z
    simpa only [one_mul, Int.cast_one] using hshift_mul z 1
  have hstep : ∀ i : Fin n, ∀ k : ℕ, gridLift n y (i.val + k : ℤ) = afterStep n y i k := by
    intro i k
    have hnat : n * ((i.val + k) / n) + (i.val + k) % n = i.val + k :=
      Nat.div_add_mod (i.val + k) n
    have hint : (n : ℤ) * (((i.val + k) / n : ℕ) : ℤ) + (((i.val + k) % n : ℕ) : ℤ) =
        (i.val + k : ℤ) := by
      have h1 : ((n * ((i.val + k) / n) + (i.val + k) % n : ℕ) : ℤ) = ((i.val + k : ℕ) : ℤ) :=
        congrArg Nat.cast hnat
      simpa only [Nat.cast_add, Nat.cast_mul] using h1
    have hmlt : (i.val + k) % n < n := Nat.mod_lt (i.val + k) hn0
    have ⟨hdiv, hmod⟩ := int_ediv_emod_unique hnz hint (by omega) (by omega)
    have htoNat : ((((i.val + k) % n : ℕ) : ℤ)).toNat = (i.val + k) % n := rfl
    unfold gridLift afterStep
    rw [hmod, hdiv, htoNat]
    simp only [dif_pos hmlt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast]
  have hval : ∀ i : Fin n, gridLift n y i.val = (y i : ℝ) := by
    intro i
    have h0 := hstep i 0
    have hadd : (i.val + (0 : ℕ) : ℤ) = (i.val : ℤ) := by simp
    rw [hadd] at h0
    rw [h0]
    unfold afterStep
    have hmod : (i.val + 0) % n = i.val := by rw [add_zero]; exact Nat.mod_eq_of_lt i.isLt
    have hdiv : (i.val + 0) / n = 0 := by rw [add_zero]; exact Nat.div_eq_of_lt i.isLt
    rw [hmod, hdiv]
    simp [i.isLt]
  have hstrict : StrictMono (gridLift n y) := by
    apply strictMono_int_of_lt_succ
    intro z
    set q : ℤ := z / (n : ℤ)
    set r : ℤ := z % (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hnz)
    have hrn : r < (n : ℤ) := Int.emod_lt_of_pos z hnz
    have hdiv : (n : ℤ) * q + r = z := int_mul_ediv_add_emod z n hn0
    have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hr_lt : r.toNat < n := by omega
    let i : Fin n := ⟨r.toNat, hr_lt⟩
    have hi_val : (i.val : ℤ) = r := hr_eq
    have hz : z = (i.val : ℤ) + q * (n : ℤ) := by
      linear_combination -hdiv - hi_val
    have hz1 : z + 1 = (i.val + (1 : ℕ) : ℤ) + q * (n : ℤ) := by
      rw [hz]
      push_cast
      ring
    have hL : gridLift n y z = (y i : ℝ) + (q : ℝ) * 360 := by
      rw [hz, hshift_mul, hval i]
    have hR : gridLift n y (z + 1) = (afterStep n y i 1 : ℝ) + (q : ℝ) * 360 := by
      rw [hz1, hshift_mul, hstep i 1]
    rw [hL, hR]
    have hlt : (y i : ℝ) < (afterStep n y i 1 : ℝ) := Nat.cast_lt.mpr (h i)
    linarith
  exact ⟨hstrict, hshift, hstep, hval⟩

end ParallelPlanes
