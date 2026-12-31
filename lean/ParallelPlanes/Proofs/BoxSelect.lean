-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.ConePack
public import ParallelPlanes.BoxRays
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t} {P : Finset (Mark t)}

theorem quad_nonempty (L : Plane ≃ₗ[ℝ] Plane) (s : Quadrant) : (quad L s).Nonempty := by
  let v : Plane := WithLp.toLp 2 (fun j : Fin 2 => signVal (s j))
  refine ⟨L.symm v, ?_⟩
  intro j
  rw [L.apply_symm_apply]
  change 0 < signVal (s j) * signVal (s j)
  cases s j <;> norm_num [signVal]

private def inwardSigns (x : Plane) : Quadrant :=
  fun j => if x j = 0 then true else false

private lemma inward_step {x v : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hv : 0 < signVal (if x = 0 then true else false) * v) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r < d → x + r * v ∈ Ioo (0 : ℝ) 1 := by
  by_cases h : x = 0
  · subst x
    have hv' : 0 < v := by simpa [signVal] using hv
    refine ⟨1 / v, div_pos zero_lt_one hv', ?_⟩
    intro r hr hrd
    rw [zero_add]
    exact ⟨mul_pos hr hv', (lt_div_iff₀ hv').mp hrd⟩
  · have hv' : 0 < -v := by simpa [signVal, h] using hv
    have hx' : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h)
    refine ⟨x / (-v), div_pos hx' hv', ?_⟩
    intro r hr hrd
    have hrx : r * (-v) < x := (lt_div_iff₀ hv').mp hrd
    have hrv : 0 < r * (-v) := mul_pos hr hv'
    rw [mul_neg] at hrx hrv
    constructor <;> linarith only [hrx, hrv, hx.2]

private lemma cube_step {x v : Plane} (hx : x ∈ unitCube 2)
    (hv : ∀ j, 0 < signVal (inwardSigns x j) * v j) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, (x + r • v) j ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨d₀, hd₀, h₀⟩ := inward_step (x := x 0) (v := v 0) (hx 0) (hv 0)
  obtain ⟨d₁, hd₁, h₁⟩ := inward_step (x := x 1) (v := v 1) (hx 1) (hv 1)
  obtain ⟨r, hr, hrd⟩ := exists_between (lt_min hd₀ hd₁)
  refine ⟨r, hr, ?_⟩
  intro j
  change x j + r * v j ∈ Ioo (0 : ℝ) 1
  fin_cases j
  · exact h₀ r hr (hrd.trans_le (min_le_left _ _))
  · exact h₁ r hr (hrd.trans_le (min_le_right _ _))

private lemma box_interior (e : Plane ≃ᵃ[ℝ] Plane) {y : Plane}
    (hy : ∀ j, e.symm y j ∈ Ioo (0 : ℝ) 1) :
    y ∈ interior (e '' unitCube 2) := by
  let S : Fin 2 → Set Plane :=
    fun j => {z | e.symm z j ∈ Ioo (0 : ℝ) 1}
  have ho : IsOpen (⋂ j, S j) := by
    apply isOpen_iInter_of_finite
    intro j
    let p : Plane →ₗ[ℝ] ℝ :=
      { toFun := fun z => z j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hj : Continuous (fun z : Plane => e.symm z j) :=
      p.continuous_of_finiteDimensional.comp e.symm.continuous_of_finiteDimensional
    exact isOpen_Ioo.preimage hj
  have hs : (⋂ j, S j) ⊆ e '' unitCube 2 := by
    intro z hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    intro j
    have hj : e.symm z j ∈ Ioo (0 : ℝ) 1 := mem_iInter.mp hz j
    exact ⟨hj.1.le, hj.2.le⟩
  apply interior_maximal hs ho
  exact mem_iInter.mpr hy

private lemma box_ray (e : Plane ≃ᵃ[ℝ] Plane) {x u : Plane}
    (hx : x ∈ e '' unitCube 2)
    (hu : u ∈ quad e.symm.linear (inwardSigns (e.symm x))) :
    Illuminates (e '' unitCube 2) u x := by
  have hx' : e.symm x ∈ unitCube 2 := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [e.symm_apply_apply]
    exact hz
  have hv : ∀ j, 0 < signVal (inwardSigns (e.symm x) j) * e.symm.linear u j := hu
  have hne : u ≠ 0 := by
    intro h
    have h₀ := hv 0
    rw [h, map_zero] at h₀
    change 0 < signVal (inwardSigns (e.symm x) 0) * (0 : ℝ) at h₀
    simp at h₀
  obtain ⟨r, hr, hstep⟩ := cube_step (v := e.symm.linear u) hx' hv
  refine ⟨hne, r, hr, box_interior e ?_⟩
  have hmap : e.symm (x + r • u) = e.symm x + r • e.symm.linear u := by
    have heq : e.symm ((r • u) +ᵥ x) =
        e.symm.linear (r • u) +ᵥ e.symm x := by
      first
      | exact e.symm.map_vadd _ _
      | exact e.symm.map_vadd' _ _
      | exact e.symm.toAffineMap.map_vadd _ _
    change e.symm (r • u + x) = e.symm.linear (r • u) + e.symm x at heq
    rw [add_comm x, heq, map_smul, add_comm]
  intro j
  rw [hmap]
  exact hstep j

theorem box_select (hc : Bodies C) (hp : IsPacking C P) {i : Fin t} (hb : IsParallelotope (C i)) :
    ∃ L s, BoxMarks C P i L s := by
  obtain ⟨e, he⟩ := hb
  let s : Mark t → Quadrant := fun a => inwardSigns (e.symm a.2)
  have hsub : ∀ a ∈ marksAt P i, quad e.symm.linear (s a) ⊆ rays C a := by
    intro a ha u hu
    have haP : a ∈ P := (Finset.mem_filter.mp ha).1
    have hai : a.1 = i := (Finset.mem_filter.mp ha).2
    have hx : a.2 ∈ C a.1 := (hc a.1).frontier_subset (hp.1 a haP)
    change Illuminates (C a.1) u a.2
    rw [hai, ← he] at hx ⊢
    exact box_ray e hx hu
  refine ⟨e.symm.linear, s, ?_, hsub⟩
  intro a ha b hb hab
  change a ∈ marksAt P i at ha
  change b ∈ marksAt P i at hb
  have haP : a ∈ P := (Finset.mem_filter.mp ha).1
  have hbP : b ∈ P := (Finset.mem_filter.mp hb).1
  by_contra hne
  obtain ⟨u, hu⟩ := quad_nonempty e.symm.linear (s a)
  have hu' : u ∈ quad e.symm.linear (s b) := by
    rw [← hab]
    exact hu
  exact hp.2 a haP b hbP hne ⟨u, hsub a ha hu, hsub b hb hu'⟩

end ParallelPlanes
