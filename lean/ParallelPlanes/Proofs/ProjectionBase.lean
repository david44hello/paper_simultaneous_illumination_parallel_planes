-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.CompactList

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

theorem projection_body (h : FiniteProjection P K B) : IsConvexBody B ∧ locations P K ⊆ B := by
  have hK := h.2.1
  have hc : Continuous P := P.continuous_of_finiteDimensional
  let Q : Euc (n+2) →L[ℝ] Euc n := ⟨P, hc⟩
  have ho : IsOpenMap P := Q.isOpenMap h.1
  rw [← h.2.2.1]
  refine ⟨⟨hK.convex.linear_image P, hK.isCompact.image hc, ?_⟩, ?_⟩
  · have hs : P '' interior K ⊆ P '' K := Set.image_mono interior_subset
    exact (hK.interior_nonempty.image P).mono
      (interior_maximal hs (ho _ isOpen_interior))
  · unfold locations
    exact Set.image_mono (show K.extremePoints ℝ ⊆ K from fun _ hx => hx.1)

lemma projection_fiberDim_le (h : FiniteProjection P K B) (p : Euc n) :
    fiberDim (r := 2) P K p ≤ 2 := by
  have hspan : vectorSpan ℝ (fiber (r := 2) P K p) ≤ LinearMap.ker P := by
    unfold vectorSpan
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' : P x = p := hx.2
    have hy' : P y = p := hy.2
    change (x - y) ∈ LinearMap.ker P
    rw [LinearMap.mem_ker, map_sub, hx', hy', sub_self]
  have hk : Module.finrank ℝ (LinearMap.ker P) = 2 := by
    have hr := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h.1] at hr
    simp [Euc] at hr
    omega
  unfold fiberDim
  exact (Submodule.finrank_mono hspan).trans hk.le

private lemma projection_sites_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (sites P K i) (sites P K j) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  exact hij (hi.2.symm.trans hj.2)

lemma projection_sites_union (h : FiniteProjection P K B) :
    sites P K 2 ∪ sites P K 1 ∪ sites P K 0 = locations P K := by
  apply Set.Subset.antisymm
  · rintro p ((hp | hp) | hp) <;> exact hp.1
  · intro p hp
    have hle := projection_fiberDim_le h p
    have hd : fiberDim (r := 2) P K p = 2 ∨
        fiberDim (r := 2) P K p = 1 ∨ fiberDim (r := 2) P K p = 0 := by
      omega
    rcases hd with hd | hd | hd
    · exact Or.inl (Or.inl ⟨hp, hd⟩)
    · exact Or.inl (Or.inr ⟨hp, hd⟩)
    · exact Or.inr ⟨hp, hd⟩

theorem projection_sites (h : FiniteProjection P K B) :
    (sites P K 2).ncard + (sites P K 1).ncard + (sites P K 0).ncard = (locations P K).ncard := by
  have hf : ∀ d : ℕ, (sites P K d).Finite := by
    intro d
    exact h.2.2.2.subset (fun _ hp => hp.1)
  have hd21 : Disjoint (sites P K 2) (sites P K 1) :=
    projection_sites_disjoint (by decide)
  have hd20 : Disjoint (sites P K 2) (sites P K 0) :=
    projection_sites_disjoint (by decide)
  have hd10 : Disjoint (sites P K 1) (sites P K 0) :=
    projection_sites_disjoint (by decide)
  have hd : Disjoint (sites P K 2 ∪ sites P K 1) (sites P K 0) := by
    apply Set.disjoint_left.mpr
    intro p hp hp0
    rcases hp with hp2 | hp1
    · exact Set.disjoint_left.mp hd20 hp2 hp0
    · exact Set.disjoint_left.mp hd10 hp1 hp0
  rw [← Set.ncard_union_eq hd21 (hf 2) (hf 1),
      ← Set.ncard_union_eq hd ((hf 2).union (hf 1)) (hf 0),
      projection_sites_union h]

theorem budget_le [NeZero n] (h : FiniteProjection P K B) :
    budget P K B ≤ 2 * (locations P K).ncard + 2 * illuminationNumber B := by
  obtain ⟨hB, hloc⟩ := projection_body h
  have hs : sites P K 2 ⊆ B := fun _ hp => hloc hp.1
  have hg : groupCount P K B ≤ illuminationNumber B := by
    unfold groupCount
    rw [← minLights_body hB]
    exact minLights_mono hB (Set.Subset.rfl) hs
  unfold budget
  rw [← projection_sites h]
  omega

end ParallelPlanes
