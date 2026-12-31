-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CubeProject
public import ParallelPlanes.Proofs.CompactList

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {K : Set (Space 2)} {P : Space 2 → CubeCoord} {x y : Space 2} {b : CubeIndex}

private theorem anchor_negative {f : Dual 2} (hf : UnitSupport K y f)
    (hx : Illuminates K x y) : f x < 0 := by
  obtain ⟨_,t,ht,hi⟩ := hx
  by_contra! hn
  have hle : f y ≤ f (y+t • x) := by
    rw [map_add,map_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg ht.le hn)
  have hz := local_max_zero hi (g := f.toLinearMap)
    (fun z hz => (hf.2.2 z hz).trans hle)
  have he : f = 0 := ContinuousLinearMap.ext hz
  have hh := hf.2.1
  rw [he,norm_zero] at hh
  exact zero_ne_one hh

theorem CubeProject.unique (h : CubeProject K P) (hr : ¬ VerticalRoom K upRay x)
    (hy : y ∈ K) (he : P y = P x) : y = x := by
  obtain ⟨t,ht⟩ := h.vertical _ _ he
  by_cases hs : t = 0
  · rwa [hs,zero_smul,add_zero] at ht
  exact (hr ⟨t,hs,ht ▸ hy⟩).elim

theorem CubeProject.pin (h : CubeProject K P) (hx : x ∈ K)
    (hr : ¬ VerticalRoom K upRay x) (ha : activeCorner (P x) b) :
    collapsed K P b := by
  obtain ⟨z,hz,r,s,hr',hs,hrs,he⟩ := h.extend hx ha
  intro u hu w hw
  have hu' := h.unique hr (h.body.convex hu.1 hz hr'.le hs.le hrs) (he _ hu.2)
  have hw' := h.unique hr (h.body.convex hw.1 hz hr'.le hs.le hrs) (he _ hw.2)
  exact smul_right_injective _ hr'.ne' (add_right_cancel (hu'.trans hw'.symm))

theorem CubeProject.move (h : CubeProject K P) (hx : x ∈ K) (ha : activeCorner (P x) b)
    (hy : y ∈ K) (hb : P y = cubeCorner b) {w : Space 2} (hw : Illuminates K w y)
    {f : Dual 2} (hf : UnitSupport K x f)
    (hh : f upRay = 0 ∨ ¬ VerticalRoom K upRay x) : f w < 0 := by
  obtain ⟨z,hz,r,s,hr,hs,hrs,he⟩ := h.extend hx ha
  have heq : f (r • y + s • z) = f x := by
    rcases hh with h0|h0
    · obtain ⟨t,ht⟩ := h.vertical _ _ (he y hb)
      rw [ht,map_add,map_smul,h0,smul_zero,add_zero]
    rw [h.unique h0 (h.body.convex hy hz hr.le hs.le hrs) (he y hb)]
  have hxy : f x ≤ f y := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at heq
    have hle := mul_le_mul_of_nonneg_left (hf.2.2 _ hz) hs.le
    apply le_of_not_gt
    intro hgt
    have hlt := mul_lt_mul_of_pos_left hgt hr
    have he' := congrArg (fun t : ℝ => t * f x) hrs
    linarith
  exact anchor_negative ⟨hy,hf.2.1,fun q hq => (hf.2.2 _ hq).trans hxy⟩ hw

def flatten (w : Space 2) : Space 2 := w - w.2.2 • upRay

theorem flat_ne (w : Space 2) (t : ℝ) :
    upRay + t • flatten w ≠ 0 ∧ -upRay + t • flatten w ≠ 0 := by
  constructor <;> intro h <;>
    have hh := congrArg (fun p : Space 2 => p.2.2) h <;>
    simp [upRay,flatten] at hh

/-- The upper bound in the cubical projection lemma. Singleton fibers
receive a fixed light. Steep pairs serve every other corner and one
parity class of singleton corners. -/
theorem CubeProject.sixteen (h : CubeProject K P) : illuminationNumber K ≤ 16 := by
  let Z := Finset.univ.filter (collapsed K P)
  obtain ⟨W,hW,hcover⟩ := cheap_parity Z
  choose z hz he using fun b => h.onto _ (cube_mem b)
  have serve (b) : ∃ u, Illuminates K u (z b) := by
    obtain ⟨V,hv⟩ := exists_finset_illuminates_subset h.body (Set.singleton_subset_iff.mpr (hz b))
    obtain ⟨u,_,hu⟩ := hv _ (Set.mem_singleton _)
    exact ⟨u,hu⟩
  choose w hw using serve
  let U := Z.image w
  let X := unlit K U
  have room (x) (hx : x ∈ X) : VerticalRoom K upRay x := by
    by_contra hn
    obtain ⟨b,ha,_⟩ := cube_active (h.into x hx.1)
    have hb : b ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.pin hx.1 hn ha⟩
    exact hx.2 ⟨_,Finset.mem_image_of_mem _ hb,of_unit_support h.body hx.1 (hw b).1
      (fun _ hf => h.move hx.1 ha (hz b) (he b) (hw b) hf (.inr hn))⟩
  let D := W.image (flatten ∘ w)
  have hin (x) (hx : x ∈ X) : ∃ d ∈ D, HorizontalInward K upRay d x := by
    have hn (b) (hb : P x = cubeCorner b) : b ∉ Z := by
      intro hZ
      have hc := (Finset.mem_filter.mp hZ).2
      have hzx : z b = x := hc ⟨hz b,he b⟩ ⟨hx.1,hb⟩
      exact hx.2 ⟨_,Finset.mem_image_of_mem _ hZ,hzx ▸ hw b⟩
    obtain ⟨b,hb,ha⟩ := hcover _ (h.into _ hx.1) hn
    refine ⟨_,Finset.mem_image_of_mem _ hb,?_⟩
    intro f hf hf'
    simp only [Function.comp_apply,flatten,map_sub,map_smul,hf',smul_zero,sub_zero]
    exact h.move hx.1 ha (hz b) (he b) (hw b) hf (.inl hf')
  obtain ⟨V,hV,hl⟩ := steep_cover h.body (compact_unlit h.body.isCompact)
    (fun _ hx => hx.1) room hin (by
      rintro _ hd t _
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hd
      exact flat_ne (w b) t)
  have hU : U.card ≤ Z.card := Finset.card_image_le
  have hD : D.card ≤ W.card := Finset.card_image_le
  rw [← minLights_body h.body]
  refine (minLights_le_of_illuminatesSet (U := U ∪ V) ?_).trans
    ((Finset.card_union_le U V).trans (by omega))
  intro x hx
  by_cases hu : ∃ u ∈ U, Illuminates K u x
  · obtain ⟨u,hu,hu'⟩ := hu
    exact ⟨u,Finset.mem_union_left _ hu,hu'⟩
  obtain ⟨v,hv,hv'⟩ := hl x ⟨hx,hu⟩
  exact ⟨v,Finset.mem_union_right _ hv,hv'⟩

theorem box_base {B : Set Plane} (h : InSquare B K) (hs : HitsSides B K)
    (hb : IsParallelotope B) : illuminationNumber K ≤ 16 := by
  obtain ⟨P,hp⟩ := square_projects_cube h hs hb
  exact hp.sixteen

end ParallelPlanes
