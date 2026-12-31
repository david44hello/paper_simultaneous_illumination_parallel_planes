-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Sliding

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane}

private theorem two_options {F G : Plane → ℝ} (hW : IsConvexBody W)
    (hf : Continuous F) (hg : Continuous G)
    (ht : ¬ Slides W M 2)
    (h₁ : ∀ r : ℝ, 0 < r → ∃ u : Plane, ∀ x ∈ W, r < F x → x+u ∈ interior M)
    (h₂ : ∀ r : ℝ, 0 < r → ∃ u : Plane, ∀ x ∈ W, r < G x → x+u ∈ interior M) :
    ∃ x ∈ W, F x ≤ 0 ∧ G x ≤ 0 := by
  obtain ⟨z,hz,hm⟩ := hW.isCompact.exists_isMinOn (hW.interior_nonempty.mono interior_subset)
    (hf.max hg).continuousOn
  let r := max (F z) (G z) / 2
  by_cases hr : 0 < r
  · obtain ⟨u,hu⟩ := h₁ r hr
    obtain ⟨v,hv⟩ := h₂ r hr
    apply False.elim
    apply ht
    refine ⟨{u,v},(Finset.card_insert_le _ _).trans (by simp),?_⟩
    intro x hx
    have h : r < max (F x) (G x) := lt_of_lt_of_le
      (half_lt_self (by dsimp [r] at hr; linarith)) (hm hx)
    rcases lt_max_iff.mp h with h|h
    · exact ⟨u,by simp,hu x hx h⟩
    · exact ⟨v,by simp,hv x hx h⟩
  · refine ⟨z,hz,max_le_iff.mp ?_⟩
    dsimp [r] at hr
    linarith

private theorem shifted_vertices (hW : IsConvexBody W) {o u : Plane}
    {f g : Plane →ₗ[ℝ] ℝ} (hs : ∀ a b : ℝ, ∃ x, f x = a ∧ g x = b)
    (hm : ∀ z, z ∈ M ↔ 0 ≤ f (z-o) ∧ 0 ≤ g (z-o) ∧ f (z-o) + g (z-o) ≤ 1)
    (hu : ∀ x ∈ W, x + u ∈ M)
    {x y z : Plane} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (hx' : f (x+u-o) = 0 ∧ g (x+u-o) = 0)
    (hy' : f (y+u-o) = 1 ∧ g (y+u-o) = 0)
    (hz' : f (z+u-o) = 0 ∧ g (z+u-o) = 1) :
    SameShift W M := by
  let L := f.prod g
  have hsurj : Function.Surjective L := by
    rintro ⟨a,b⟩
    obtain ⟨v,hv,hv'⟩ := hs a b
    exact ⟨v,Prod.ext hv hv'⟩
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Plane,Euc,Module.finrank_prod] : Module.finrank ℝ Plane =
        Module.finrank ℝ (ℝ × ℝ))).mpr hsurj
  refine ⟨u,Set.Subset.antisymm (Set.image_subset_iff.mpr hu) ?_⟩
  intro w hw
  let s := f (w-o)
  let t := g (w-o)
  obtain ⟨hs₀,ht₀,hst⟩ := (hm w).mp hw
  let v : Plane := (1-s-t) • x + s • y + t • z
  have hv : v ∈ W := by
    have hpos : ∀ i : Fin 3, 0 ≤ ![1-s-t,s,t] i := by
      intro i
      fin_cases i
      · change 0 ≤ 1-s-t
        dsimp [s,t]; linarith
      · exact hs₀
      · exact ht₀
    have hone : ∑ i : Fin 3, ![1-s-t,s,t] i = 1 := by simp [Fin.sum_univ_succ]
    have hmem : ∀ i : Fin 3, ![x,y,z] i ∈ W := by
      intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    simpa [v,Fin.sum_univ_succ,add_assoc] using
      hW.convex.sum_mem (t := Finset.univ) (w := ![1-s-t,s,t]) (z := ![x,y,z])
        (fun i _ => hpos i) hone (fun i _ => hmem i)
  refine ⟨v,hv,?_⟩
  change v+u = w
  suffices v+u-o = w-o from sub_left_inj.mp this
  apply hinj
  have he : v+u-o = (1-s-t) • (x+u-o) + s • (y+u-o) + t • (z+u-o) := by
    unfold v; module
  rw [he]
  apply Prod.ext
  · change f _ = f _
    rw [map_add,map_add,map_smul,map_smul,map_smul,hx'.1,hy'.1,hz'.1]
    simp [s]
  · change g _ = g _
    rw [map_add,map_add,map_smul,map_smul,map_smul,hx'.2,hy'.2,hz'.2]
    simp [t]

/-- A proper compact convex subset of a triangle misses one vertex.
Two small translations then suffice to move every point to the interior. -/
theorem fit_slides (hW : IsConvexBody W) (hc : TriangleChart M)
    (h : Fits W M) : Slides W M 2 ∨ SameShift W M := by
  by_cases h₂ : Slides W M 2
  · exact .inl h₂
  right
  obtain ⟨o,f,g,hs,hm⟩ := hc
  obtain ⟨u,hu⟩ := h
  let F (x : Plane) := f (x+u-o)
  let G (x : Plane) := g (x+u-o)
  let H (x : Plane) := 1 - F x - G x
  have hF : Continuous F := f.continuous_of_finiteDimensional.comp
    ((continuous_id.add continuous_const).sub continuous_const)
  have hG : Continuous G := g.continuous_of_finiteDimensional.comp
    ((continuous_id.add continuous_const).sub continuous_const)
  have hH : Continuous H := (continuous_const.sub hF).sub hG
  have hmem (x) (hx : x ∈ W) : 0 ≤ F x ∧ 0 ≤ G x ∧ F x + G x ≤ 1 :=
    (hm _).mp (hu x hx)
  have hmove (s t : ℝ) : ∃ v : Plane, ∀ x, 0 < F x + s → 0 < G x + t →
      s+t < H x → x+v ∈ interior M := by
    obtain ⟨v,hfv,hgv⟩ := hs s t
    refine ⟨u+v,?_⟩
    intro x h₁ h₂ h₃
    let T := {z : Plane | 0 < f (z-o)} ∩ {z | 0 < g (z-o)} ∩ {z | f (z-o) + g (z-o) < 1}
    have hf := f.continuous_of_finiteDimensional.comp
      (continuous_id.sub (continuous_const : Continuous fun _ : Plane => o))
    have hg := g.continuous_of_finiteDimensional.comp
      (continuous_id.sub (continuous_const : Continuous fun _ : Plane => o))
    have ht : IsOpen T := ((isOpen_lt continuous_const hf).inter
      (isOpen_lt continuous_const hg)).inter (isOpen_lt (hf.add hg) continuous_const)
    refine interior_maximal (show T ⊆ M from ?_) ht ?_
    swap
    · change (0 < f (x+(u+v)-o) ∧ 0 < g (x+(u+v)-o)) ∧
        f (x+(u+v)-o) + g (x+(u+v)-o) < 1
      rw [show x+(u+v)-o = x+u-o+v by abel,map_add,map_add,hfv,hgv]
      refine ⟨⟨h₁,h₂⟩,?_⟩
      change F x + s + (G x + t) < 1
      unfold H at h₃
      linarith
    · rintro z ⟨⟨hz,hz'⟩,hz''⟩
      exact (hm z).mpr ⟨le_of_lt hz,le_of_lt hz',le_of_lt hz''⟩
  have hf (r : ℝ) (hr : 0 < r) : ∃ v, ∀ x ∈ W, r < F x → x+v ∈ interior M := by
    obtain ⟨v,hv⟩ := hmove (-r) (r/2)
    refine ⟨v,?_⟩
    intro x hx ht
    obtain ⟨_,h₀,h₁⟩ := hmem x hx
    exact hv x (by linarith) (by linarith) (by unfold H; linarith)
  have hg (r : ℝ) (hr : 0 < r) : ∃ v, ∀ x ∈ W, r < G x → x+v ∈ interior M := by
    obtain ⟨v,hv⟩ := hmove (r/2) (-r)
    refine ⟨v,?_⟩
    intro x hx ht
    obtain ⟨h₀,_,h₁⟩ := hmem x hx
    exact hv x (by linarith) (by linarith) (by unfold H; linarith)
  have hh (r : ℝ) (hr : 0 < r) : ∃ v, ∀ x ∈ W, r < H x → x+v ∈ interior M := by
    obtain ⟨v,hv⟩ := hmove (r/2) (r/2)
    refine ⟨v,?_⟩
    intro x hx ht
    obtain ⟨h₀,h₁,_⟩ := hmem x hx
    exact hv x (by linarith) (by linarith) (by linarith)
  obtain ⟨x,hx,hx₁,hx₂⟩ := two_options hW hF hG h₂ hf hg
  obtain ⟨y,hy,hy₁,hy₂⟩ := two_options hW hG hH h₂ hg hh
  obtain ⟨z,hz,hz₁,hz₂⟩ := two_options hW hF hH h₂ hf hh
  apply shifted_vertices hW hs hm hu hx hy hz
  · exact ⟨hx₁.antisymm (hmem x hx).1,hx₂.antisymm (hmem x hx).2.1⟩
  · change F y = 1 ∧ G y = 0
    unfold H at hy₂
    obtain ⟨_,h1,h2⟩ := hmem y hy
    constructor <;> linarith
  · change F z = 0 ∧ G z = 1
    unfold H at hz₂
    obtain ⟨h1,_,h2⟩ := hmem z hz
    constructor <;> linarith

end ParallelPlanes
