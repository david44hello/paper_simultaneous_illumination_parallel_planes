-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParityCover

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

variable {F : Set Plane} {U : Finset Plane}

/-- The endpoint of a base step may be moved slightly away from a fixed
point. Compactness gives the same perturbation size across the base. -/
private theorem uniform_floor (hb : IsCompact B) (p₀ : Plane)
    (hr : ∀ p ∈ B, ∃ u ∈ U, OnRoute (interior F) u p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ B, ∃ u ∈ U, ∃ t : ℝ, 0 < t ∧ t*ε < 1/2 ∧
      ∃ q ∈ F, (1-t*ε) • q + (t*ε) • p₀ = p + t • u := by
  let W (u : Plane) (s : ℝ) := {z : Plane × ℝ | s*z.2 < 1 ∧
      z.1 + s • u + (s*z.2) • (z.1-p₀) ∈ interior F}
  let N := ⋃ u ∈ U, ⋃ s > (0 : ℝ), W u s
  have ho : IsOpen N := isOpen_iUnion fun u => isOpen_iUnion fun _ =>
    isOpen_iUnion fun s => isOpen_iUnion fun _ =>
      (isOpen_lt (show Continuous (fun z : Plane × ℝ => s*z.2) by fun_prop)
        continuous_const).inter (isOpen_interior.preimage
          (show Continuous (fun z : Plane × ℝ => z.1+s • u+(s*z.2) • (z.1-p₀)) by fun_prop))
  have hsub : B ×ˢ ({0} : Set ℝ) ⊆ N := by
    rintro ⟨p,r⟩ ⟨hp,hr'⟩
    change r = 0 at hr'
    subst r
    obtain ⟨u,hu,s,hs,hs'⟩ := hr p hp
    exact mem_iUnion₂.mpr ⟨u,hu,mem_iUnion₂.mpr ⟨s,hs,by simpa [W] using hs'⟩⟩
  obtain ⟨A,C,_,hC,hA,h0,hh⟩ := generalized_tube_lemma hb isCompact_singleton ho hsub
  obtain ⟨ε,hε,hε'⟩ := mem_closure_iff.mp
    (show (0 : ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact le_rfl) C hC (h0 rfl)
  refine ⟨ε,hε',?_⟩
  intro p hp
  obtain ⟨u,hu,hw⟩ := mem_iUnion₂.mp (hh (show (p,ε) ∈ A ×ˢ C from ⟨hA hp,hε⟩))
  obtain ⟨s,hs,hs'⟩ := mem_iUnion₂.mp hw
  have hlt : s*ε < 1 := hs'.1
  have he : 0 < ε := hε'
  have hd : 0 < 1+s*ε := by positivity
  let t := s/(1+s*ε)
  have ht : t*(1+s*ε) = s := div_mul_cancel₀ _ hd.ne'
  refine ⟨u,hu,t,div_pos hs hd,?_,_,interior_subset hs'.2,?_⟩
  · dsimp only [t]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hd).mpr (by linarith)
  change (1-t*ε) • (p+s • u+(s*ε) • (p-p₀)) + (t*ε) • p₀ = _
  have hts : (1-t*ε)*s = t := by linarith
  rw [smul_add,smul_add,smul_smul,smul_smul,← mul_assoc,hts,smul_sub]
  module

def floorLit (K : Set (Space 2)) (V : Finset (Space 2)) (p : Plane) (x : ℝ) :=
  ∃ d ∈ V, Illuminates K d (p,x,0)

theorem floor_lift (h : InSquare B K) (c : ℝ)
    (hr : ∀ p ∈ B, ∃ u ∈ U, OnRoute (interior F) u p) :
    ∃ V : Finset (Space 2), V.card ≤ U.card ∧ ∀ p ∈ B, ∀ x : ℝ,
      (∀ q ∈ F, ∀ r : ℝ, 1/2 < r → r ≤ 1 → (q,c+(x-c)/r,0) ∈ K) →
      floorLit K V p x := by
  obtain ⟨⟨p₀,x₀,y₀⟩,h₀⟩ := h.1.2.1.interior_nonempty
  have hy : 0 < y₀ := by
    obtain ⟨_,t,ht,ht'⟩ := illuminates_of_mem_interior
      (show ((0,0,-1) : Space 2) ≠ 0 by simp) h₀
    have hh : 0 ≤ y₀+t*(-1) := (h.2 (interior_subset ht')).2.2.1
    linarith
  obtain ⟨ε,he,hm⟩ := uniform_floor h.1.1.isCompact p₀ hr
  let d (u : Plane) : Space 2 := (u,ε*(x₀-c),ε*y₀)
  refine ⟨U.image d,Finset.card_image_le,?_⟩
  intro p hp x hx
  obtain ⟨u,hu,t,ht,ht',q,hq,heq⟩ := hm p hp
  have hpos := mul_pos ht he
  have hd : d u ≠ 0 := fun h0 => (mul_pos he hy).ne' (congrArg (fun w : Space 2 => w.2.2) h0)
  refine ⟨d u,Finset.mem_image_of_mem _ hu,hd,t,ht,?_⟩
  have ha : 1/2 < 1-t*ε := by linarith
  have hq' := hx _ hq _ ha (by linarith)
  have hi := h.1.2.1.convex.combo_self_interior_mem_interior hq' h₀
    (show 0 ≤ 1-t*ε by linarith) hpos (sub_add_cancel _ _)
  convert hi using 1
  refine Prod.ext heq.symm (Prod.ext ?_ ?_)
  · change x+t*(ε*(x₀-c)) = (1-t*ε)*(c+(x-c)/(1-t*ε)) + t*ε*x₀
    rw [mul_add,mul_div_cancel₀ _ (by linarith : 1-t*ε ≠ 0)]
    ring
  change 0+t*(ε*y₀) = (1-t*ε)*0+t*ε*y₀
  ring

end ParallelPlanes
