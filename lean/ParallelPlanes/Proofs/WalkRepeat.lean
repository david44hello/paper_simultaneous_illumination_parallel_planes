-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {α : Type} {A B : α → ℝ}

private lemma one_turn_between (q : ℝ) (m n : ℤ)
    (hlt : q + (m : ℝ) * 360 < q + (n : ℝ) * 360)
    (hub : q + (n : ℝ) * 360 < q + (m : ℝ) * 360 + 720) :
    q + (n : ℝ) * 360 = q + (m : ℝ) * 360 + 360 := by
  have h₁ : (m : ℝ) < (n : ℝ) := by
    linarith only [hlt]
  have h₂ : (n : ℝ) < (m : ℝ) + 2 := by
    linarith only [hub]
  have h₃ : m < n := by exact_mod_cast h₁
  have h₄ : n < m + 2 := by exact_mod_cast h₂
  have h₅ : n = m + 1 := by omega
  have h₆ : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h₅
  linarith only [h₆]

private lemma walk_repeat_stop (w : Walk A B) {k : ℕ}
    (hmono : StrictMono w.r) (hshort : ∀ i, w.r (i+k) < w.r i + 360)
    {i j : ℕ} (hij : i < j) (hj : j < 2*k) (he : w.label i = w.label j) :
    w.r (j+1) = w.r (i+1) + 360 := by
  have hlt : w.r (i+1) < w.r (j+1) :=
    hmono (by omega)
  have hle : w.r (j+1) ≤ w.r (i+1+k+k) :=
    hmono.monotone (by omega)
  have hub : w.r (j+1) < w.r (i+1) + 720 := by
    linarith only [hle, hshort (i+1), hshort (i+1+k)]
  have hi := w.stop i
  have hj' := w.stop j
  rw [he] at hi
  norm_num [Int.cast_mul] at hi hj'
  rw [← hi, ← hj'] at hlt hub ⊢
  exact one_turn_between (B (w.label j)) (w.shift i) (w.shift j) hlt hub

private lemma walk_inside_lift (w : Walk A B) (l : ℕ) {q : ℝ}
    (h : Inside (A (w.label l)) (B (w.label l)) q) :
    ∃ m : ℤ, w.r l < q + (m : ℝ) * 360 ∧
      q + (m : ℝ) * 360 ≤ w.r (l+1) := by
  obtain ⟨m, hm, hm'⟩ := h
  have hs := w.sep l
  have ht := w.stop l
  norm_num [Int.cast_mul] at hm hm' hs ht
  refine ⟨m + w.shift l, ?_⟩
  rw [Int.cast_add]
  constructor <;> linarith only [hm, hm', hs, ht]

lemma walk_separate_steps (w : Walk A B) (hmono : StrictMono w.r)
    {a b : ℕ} (hab : a < b) (hbound : w.r (b+1) ≤ w.r a + 360)
    {q : ℝ} (ha : Inside (A (w.label a)) (B (w.label a)) q)
    (hb : Inside (A (w.label b)) (B (w.label b)) q) : False := by
  obtain ⟨m, hm₁, hm₂⟩ := walk_inside_lift w a ha
  obtain ⟨n, hn₁, hn₂⟩ := walk_inside_lift w b hb
  have hmid : w.r (a+1) ≤ w.r b :=
    hmono.monotone (by omega)
  have hlt : q + (m : ℝ) * 360 < q + (n : ℝ) * 360 := by
    linarith only [hm₂, hmid, hn₁]
  have hub : q + (n : ℝ) * 360 < q + (m : ℝ) * 360 + 360 := by
    linarith only [hm₁, hn₂, hbound]
  have heq := one_turn_between q m n hlt (by linarith only [hub])
  linarith only [heq, hub]

theorem walk_repeat (w : Walk A B) (hab : ∀ x, A x ≤ B x) {k : ℕ}
    (hmono : StrictMono w.r) (hshort : ∀ i, w.r (i+k) < w.r i + 360)
    {i j : ℕ} (hij : i < j) (hj : j < 2*k) (he : w.label i = w.label j) :
    ∃ S : Finset α, S.card = k+1 ∧ DisjointFamily A B S := by
  have hturn : w.r (j+1) = w.r (i+1) + 360 :=
    walk_repeat_stop w hmono hshort hij hj he
  have hfar : i+1+k < j+1 := by
    by_contra! h
    have hle := hmono.monotone h
    linarith only [hle, hturn, hshort (i+1)]
  let f : ℕ → α := fun a => w.label (i+1+a)
  have hsep : ∀ a b : ℕ, a < b → b < k+1 → ∀ q : ℝ,
      Inside (A (f a)) (B (f a)) q →
      Inside (A (f b)) (B (f b)) q → False := by
    intro a b hab' hb q haq hbq
    have hstart : w.r (i+1) ≤ w.r (i+1+a) :=
      hmono.monotone (by omega)
    have hend : w.r (i+1+b+1) ≤ w.r (j+1) :=
      hmono.monotone (by omega)
    have hbound : w.r (i+1+b+1) ≤ w.r (i+1+a) + 360 := by
      linarith only [hstart, hend, hturn]
    exact walk_separate_steps w hmono
      (a := i+1+a) (b := i+1+b) (by omega) hbound haq hbq
  have huniq : ∀ a ∈ Finset.range (k+1), ∀ b ∈ Finset.range (k+1),
      ∀ q : ℝ, Inside (A (f a)) (B (f a)) q →
        Inside (A (f b)) (B (f b)) q → a = b := by
    intro a ha b hb q haq hbq
    rcases lt_trichotomy a b with h | h | h
    · exact (hsep a b h (Finset.mem_range.mp hb) q haq hbq).elim
    · exact h
    · exact (hsep b a h (Finset.mem_range.mp ha) q hbq haq).elim
  have hinj : Set.InjOn f (↑(Finset.range (k+1)) : Set ℕ) := by
    intro a ha b hb heq
    have hq : Inside (A (f a)) (B (f a)) (A (f a)) := by
      refine ⟨0, ?_, ?_⟩
      · simp
      · simpa using hab (f a)
    have hq' : Inside (A (f b)) (B (f b)) (A (f a)) := by
      rw [← heq]
      exact hq
    exact huniq a ha b hb (A (f a)) hq hq'
  refine ⟨(Finset.range (k+1)).image f, ?_, ?_⟩
  · exact (Finset.card_image_of_injOn hinj).trans (Finset.card_range _)
  · intro x hx y hy hne hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, haq, hbq⟩ := hxy
    exact hne (congrArg f (huniq a ha b hb q haq hbq))

end ParallelPlanes
