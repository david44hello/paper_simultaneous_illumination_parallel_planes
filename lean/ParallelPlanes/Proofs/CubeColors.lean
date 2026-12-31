-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

abbrev CubeIndex := Fin 3 → Bool
abbrev CubeCoord := Fin 3 → ℝ

def cubeCorner (b : CubeIndex) : CubeCoord := fun i => if b i then 1 else 0

def inCube (p : CubeCoord) := ∀ i, p i ∈ Icc (0 : ℝ) 1

def activeCorner (p : CubeCoord) (b : CubeIndex) :=
  ∀ i, p i = 0 ∨ p i = 1 → cubeCorner b i = p i

def parity3 (b : CubeIndex) : Bool := (b 0 ^^ b 1) ^^ b 2

theorem cube_mem (b : CubeIndex) : inCube (cubeCorner b) := by
  intro i
  simp only [cubeCorner]
  split <;> simp

theorem cube_active {p : CubeCoord} (_hp : inCube p) :
    ∃ b, activeCorner p b ∧ (p = cubeCorner b ∨
      ∃ c, activeCorner p c ∧ parity3 c ≠ parity3 b) := by
  let b : CubeIndex := fun i => decide (p i = 1)
  have hb : activeCorner p b := by
    rintro i (he|he) <;> simp [cubeCorner,b,he]
  refine ⟨b,hb,?_⟩
  by_cases he : ∀ i, p i = 0 ∨ p i = 1
  · exact Or.inl (funext fun i => (hb i (he i)).symm)
  push Not at he
  obtain ⟨j,hj,hj'⟩ := he
  let c := Function.update b j (!(b j))
  refine Or.inr ⟨c,?_,?_⟩
  · intro i hi
    have hne : i ≠ j := by rintro rfl; tauto
    simpa [cubeCorner,c,hne] using hb i hi
  · have hflip (b : CubeIndex) (j : Fin 3) :
        parity3 (Function.update b j (!(b j))) ≠ parity3 b := by
      fin_cases j <;> cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
        simp [parity3,Function.update,h0,h1,h2]
    exact hflip b j

theorem cube_extend {p : CubeCoord} (hp : inCube p) {b : CubeIndex} (hb : activeCorner p b) :
    ∃ r : ℝ, 0 < r ∧ inCube (p + r • (p - cubeCorner b)) := by
  have H (i : Fin 3) : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ),
      p i + r * (p i - cubeCorner b i) ∈ Icc (0 : ℝ) 1 := by
    by_cases he : p i = 0 ∨ p i = 1
    · exact Eventually.of_forall fun r => by simpa [hb i he] using hp i
    have hc : Continuous (fun r : ℝ => p i + r*(p i-cubeCorner b i)) := by fun_prop
    have hi : p i ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (hp i).1 (fun h => he (.inl h.symm)),
        lt_of_le_of_ne (hp i).2 (fun h => he (.inr h))⟩
    have hh := hc.continuousAt (x := 0) (Ioo_mem_nhds
      (show (0 : ℝ) < p i + 0*(p i-cubeCorner b i) by simpa using hi.1)
      (show p i + 0*(p i-cubeCorner b i) < 1 by simpa using hi.2))
    exact Filter.mem_of_superset hh fun _ h => ⟨h.1.le,h.2.le⟩
  have hmem : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), inCube (p + r • (p - cubeCorner b)) :=
    Filter.eventually_all.mpr H
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hpos.and (hmem.filter_mono nhdsWithin_le_nhds)).exists

theorem cheap_parity (Z : Finset CubeIndex) : ∃ W : Finset CubeIndex,
    Z.card + 2*W.card ≤ 16 ∧
    ∀ p, inCube p → (∀ b, p = cubeCorner b → b ∉ Z) → ∃ b ∈ W, activeCorner p b := by
  let H := Z.filter fun b => parity3 b = true
  let J := Z.filter fun b => parity3 b = false
  have hpart : H.card + J.card = Z.card := by
    simpa [H,J] using Finset.card_filter_add_card_filter_not (s := Z) (fun b => parity3 b = true)
  have hcase : ∃ d : Bool, 2*(Z.filter fun b => parity3 b = d).card ≤ Z.card := by
    by_cases hh : H.card ≤ J.card
    · exact ⟨true,show 2*H.card ≤ _ by omega⟩
    exact ⟨false,show 2*J.card ≤ _ by omega⟩
  obtain ⟨d,hd⟩ := hcase
  let W := (Finset.univ \ Z) ∪ Z.filter fun b => parity3 b = d
  have hZ : (Finset.univ \ Z).card + Z.card = 8 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp [CubeIndex]
  refine ⟨W,?_,?_⟩
  · unfold W
    have := Finset.card_union_le (Finset.univ \ Z) (Z.filter fun b => parity3 b = d)
    omega
  intro p hp hx
  obtain ⟨b,hb,he|⟨c,hc,hne⟩⟩ := cube_active hp
  · exact ⟨b,Finset.mem_union_left _ (by simp [hx b he]),hb⟩
  have hin (a) (ha : parity3 a = d) : a ∈ W := by
    by_cases hh : a ∈ Z <;> simp [W,hh,ha]
  by_cases hbd : parity3 b = d
  · exact ⟨b,hin b hbd,hb⟩
  exact ⟨c,hin c (by cases e : parity3 c <;> cases e' : parity3 b <;> cases d <;> simp_all),hc⟩

end ParallelPlanes
