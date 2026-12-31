-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OrbitRepeat

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

variable {α : Type} {A B : α → ℝ} {l : ℕ}

theorem walk_translate (w : Walk A B) {i j : ℕ} (he : w.r j = w.r i+720) :
    w.r (j+1) = w.r (i+1)+720 := by
  have h1 := w.first j (w.label i) (w.shift i + 2) (by
    push_cast
    linarith [w.sep i])
  have h2 := w.first i (w.label j) (w.shift j - 2) (by
    push_cast
    linarith [w.sep j])
  push_cast at h1 h2
  linarith [w.stop i,w.stop j]

theorem walk_displace (w : Walk A B) (he : w.r (l+(2*k+1)) = w.r l + 720)
    (i j : ℕ) : w.r (l+i+j*(2*k+1)) = w.r (l+i) + j*720 := by
  have hs (m : ℕ) : w.r (l+m+(2*k+1)) = w.r (l+m) + 720 := by
    induction m with
    | zero => simpa
    | succ n ih =>
      rw [show l+n.succ+(2*k+1) = l+n+(2*k+1)+1 by omega]
      exact walk_translate w ih
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,
      show l+i+j*(2*k+1)+(2*k+1) = l+(i+j*(2*k+1))+(2*k+1) by omega,
      hs,← add_assoc,ih]
    push_cast
    ring

/-- Read the orbit in spatial order. Advancing k+1 steps forward
and subtracting a turn gives the next spatial position. -/
theorem orbit_positions (w : Walk A B) (hl : ∀ i, w.r i + 360 < w.r (i+k+1))
    (he : w.r (l+(2*k+1)) = w.r l + 720) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ (∀ i, x (i+(2*k+1)) = x i + 360) ∧
      (∀ i, x i = w.r (l+i*(k+1)) - i*360) ∧
      (∀ i, x (i+2) = w.r (l+i*(k+1)+1) - i*360) := by
  let x (i : ℕ) := w.r (l+i*(k+1)) - i*360
  refine ⟨x,?_,?_,fun _ => rfl,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    unfold x
    rw [show l+i.succ*(k+1) = l+i*(k+1)+k+1 by rw [Nat.succ_eq_add_one]; ring]
    push_cast
    linarith [hl (l+i*(k+1))]
  · intro i
    unfold x
    rw [show l+(i+(2*k+1))*(k+1) = l+i*(k+1)+(k+1)*(2*k+1) by ring,
      walk_displace w he]
    push_cast
    ring
  · intro i
    unfold x
    rw [show l+(i+2)*(k+1) = l+(i*(k+1)+1)+1*(2*k+1) by ring,
      walk_displace w he,← add_assoc]
    push_cast
    ring

theorem advance_grid (hx : ∀ i, x (i+(2*k+1)) = x i + 360) (i j : ℕ) :
    x (i+j*(2*k+1)) = x i + j*360 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc,hx,ih]
    push_cast
    ring

theorem orbit_residue (hx : ∀ i, x (i+(2*k+1)) = x i + 360)
    (i : ℕ) : x i = x (i%(2*k+1)) + (i/(2*k+1) : ℕ)*360 ∧
      x (i+2) = x (i%(2*k+1)+2) + (i/(2*k+1) : ℕ)*360 := by
  have hh := Nat.mod_add_div i (2*k+1)
  rw [mul_comm (2*k+1) (i/(2*k+1))] at hh
  constructor
  · rw [← advance_grid hx,hh]
  · rw [← advance_grid hx,show i%(2*k+1)+2+i/(2*k+1)*(2*k+1) = i+2 by omega]

theorem different_stops (hm : StrictMono x)
    (hx : ∀ i, x (i+(2*k+1)) = x i + 360) {i j : ℕ} (hi : i < j) (hj : j < i+(2*k+1))
    (m : ℤ) : x (j+2) ≠ x (i+2) + m*360 := by
  have h1 := hm (show i+2 < j+2 by omega)
  have h2 := hm (show j+2 < i+2+(2*k+1) by omega)
  rw [hx] at h2
  intro he
  have h : (0 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> linarith
  have : 0 < m ∧ m < 1 := by exact_mod_cast h
  omega

end ParallelPlanes
