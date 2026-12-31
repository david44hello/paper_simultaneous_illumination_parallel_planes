-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OrbitAssembly

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

def Sampled (D : Finset ℝ) (p : ℝ) := ∃ d ∈ D, ∃ m : ℤ, p = d + m*360

private theorem shared_window (ho : Orbit C k D x z)
    {i : ℕ} {a b : Fin (k+1)} (hab : a < b) {q : ℝ}
    (ha : Window x (i+2*a.val) q) (hb : Window x (i+2*b.val) q) :
    ∃ m : ℤ, x i < q + m*360 ∧ q + m*360 ≤ x (i+1) := by
  obtain ⟨m,hm,hm'⟩ := ha
  obtain ⟨n,hn,hn'⟩ := hb
  have hsep := ho.strict.monotone (show i+2*a.val+2 ≤ i+2*b.val by omega)
  have hmn : (m : ℝ) < n := by linarith
  have hmn' : m < n := by exact_mod_cast hmn
  have hh : (m : ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
  have he := ho.strict.monotone (show i+2*b.val+2 ≤ i+1+(2*k+1) by omega)
  rw [ho.shift] at he
  exact ⟨m,(ho.strict.monotone (by omega : i ≤ i+2*a.val)).trans_lt hm,by linarith⟩

theorem gap_samples (ho : Orbit C k D x z) (hd : RobustSample C k D) (i : ℕ) :
    ∃ f : Fin 3 → ℝ, Function.Injective f ∧
      ∀ j, Sampled D (f j) ∧ x i < f j ∧ f j ≤ x (i+1) := by
  obtain ⟨a,b,hab,q,hq,hinj⟩ := hd (fun r => z (i+2*r.val))
  have hh (j) : ∃ m : ℤ, x i < q j + m*360 ∧ q j + m*360 ≤ x (i+1) := by
    obtain ⟨hD,h1,h2⟩ := hq j
    have hs : Sampled D (q j) := ⟨q j,hD,0,by simp⟩
    have h1' := ho.inside _ _ ⟨hs,h1⟩
    have h2' := ho.inside _ _ ⟨hs,h2⟩
    rcases lt_or_gt_of_ne hab with h|h
    · exact shared_window ho h h1' h2'
    exact shared_window ho h h2' h1'
  choose m hm using hh
  refine ⟨fun j => q j + m j * 360,?_,fun j => ⟨⟨q j,(hq j).1,m j,rfl⟩,hm j⟩⟩
  intro u v he
  apply hinj
  rw [← angle_periodic (q u) (m u),← angle_periodic (q v) (m v)]
  exact congrArg unitVecDeg he

theorem Sampled.half {p : ℝ} (hp : Sampled D p) (hm : Mirrored D) :
    Sampled D (p-180) := by
  obtain ⟨d,hd,m,rfl⟩ := hp
  obtain ⟨e,he,n,hn⟩ := hm d hd
  refine ⟨e,he,n+m-1,?_⟩
  push_cast
  linarith

theorem Sampled.back {p : ℝ} (hp : Sampled D p) : Sampled D (p-360) := by
  obtain ⟨d,hd,m,rfl⟩ := hp
  refine ⟨d,hd,m-1,?_⟩
  push_cast
  ring

end ParallelPlanes
