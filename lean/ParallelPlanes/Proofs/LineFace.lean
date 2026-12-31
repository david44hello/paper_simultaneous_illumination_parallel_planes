-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Polygon
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem line_face (h : IsConvexBody B) (g : Plane →ₗ[ℝ] ℝ) (hg : g ≠ 0)
    (ht : {x ∈ B | ∀ y ∈ B, g y ≤ g x}.Nontrivial) :
    Edge B {x ∈ B | ∀ y ∈ B, g y ≤ g x} := by
  let F := {x ∈ B | ∀ y ∈ B, g y ≤ g x}
  obtain ⟨u,hu,w,hw,huw⟩ := ht
  have hc : Continuous g := g.continuous_of_finiteDimensional
  have hf : IsCompact F := by
    have he : F = B ∩ (⋂ y ∈ B, {x | g y ≤ g x}) := by ext; simp [F]
    rw [he]
    exact h.isCompact.inter_right (isClosed_biInter fun _ _ => isClosed_le continuous_const hc)
  have he (x : Plane) (hx : x ∈ F) : g x = g u := le_antisymm (hu.2 _ hx.1) (hx.2 _ hu.1)
  obtain ⟨v,hv,_,hv'⟩ := axis_kernel_generator g hg
  let f := (innerSL ℝ v).toLinearMap
  have hp : 0 < f v := real_inner_self_pos.mpr hv
  have hinj (x y : Plane) (hx : x ∈ F) (hy : y ∈ F) (heq : f x = f y) : x = y := by
    obtain ⟨t,ht⟩ := hv' (x-y) (by rw [map_sub,he x hx,he y hy,sub_self])
    have h0 : f (x-y) = 0 := by rw [map_sub,heq,sub_self]
    rw [← ht,map_smul,smul_eq_mul] at h0
    have := (mul_eq_zero.mp h0).resolve_right hp.ne'
    rw [this,zero_smul] at ht
    exact sub_eq_zero.mp ht.symm
  have hcont : ContinuousOn f F := f.continuous_of_finiteDimensional.continuousOn
  obtain ⟨x,hx,hxmin⟩ := hf.exists_isMinOn ⟨u,hu⟩ hcont
  obtain ⟨y,hy,hymax⟩ := hf.exists_isMaxOn ⟨u,hu⟩ hcont
  have hne : x ≠ y := by
    intro hxy
    subst y
    have hval (z) (hz : z ∈ F) : f z = f x := le_antisymm (hymax hz) (hxmin hz)
    exact huw (hinj u w hu hw ((hval u hu).trans (hval w hw).symm))
  have hseg : segment ℝ x y ⊆ F := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨h.convex hx.1 hy.1 ha hb hab,fun z hz => ?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he x hx,he y hy,← add_mul,hab,one_mul]
    exact hu.2 z hz
  refine ⟨⟨fun _ hz => hz.1,g,rfl⟩,x,y,hne,Set.Subset.antisymm ?_ hseg⟩
  intro z hz
  have ho := convex_iff_ordConnected.mp ((convex_segment x y).linear_image f)
  obtain ⟨p,hp',he'⟩ : f z ∈ f '' segment ℝ x y :=
    ho.out ⟨x,left_mem_segment _ _ _,rfl⟩ ⟨y,right_mem_segment _ _ _,rfl⟩
      ⟨hxmin hz,hymax hz⟩
  exact (hinj p z (hseg hp') hz he') ▸ hp'

end ParallelPlanes
