-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CubeColors
public import ParallelPlanes.Proofs.SteepPatch
public import ParallelPlanes.Proofs.Interpolate
public import ParallelPlanes.Proofs.Unlit
public import ParallelPlanes.Proofs.FanSupport

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {K : Set (Space 2)} {P : Space 2 → CubeCoord} {x y : Space 2} {b : CubeIndex}

def upRay : Space 2 := (0,0,1)

structure CubeProject (K : Set (Space 2)) (P : Space 2 → CubeCoord) : Prop where
  body : IsConvexBody K
  into : ∀ x ∈ K, inCube (P x)
  onto : ∀ p, inCube p → ∃ x ∈ K, P x = p
  vertical : ∀ x y, P x = P y → ∃ t : ℝ, x = y + t • upRay
  linear : ∀ x y : Space 2, ∀ a b : ℝ, a+b = 1 →
    P (a • x + b • y) = a • P x + b • P y

def collapsed (K : Set (Space 2)) (P : Space 2 → CubeCoord) (b : CubeIndex) :=
  {x ∈ K | P x = cubeCorner b}.Subsingleton

theorem square_projects_cube {B : Set Plane} (h : InSquare B K) (hs : HitsSides B K)
    (hb : IsParallelotope B) : ∃ P, CubeProject K P := by
  obtain ⟨e,he⟩ := hb
  let P : Space 2 → CubeCoord := fun x => ![e.symm x.1 0,e.symm x.1 1,x.2.1]
  refine ⟨P,h.1.2.1,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx1,hx2,hx3⟩ := h.2 hx
    rw [← he] at hx1
    have hv : e.symm x.1 ∈ unitCube 2 := by
      obtain ⟨p,hp,hp'⟩ := hx1
      rwa [← hp',e.symm_apply_apply]
    intro i
    fin_cases i
    · exact hv 0
    · exact hv 1
    exact hx2
  · intro p hp
    let q : Plane := WithLp.toLp 2 ![p 0,p 1]
    have hq : q ∈ unitCube 2 := by
      intro i
      fin_cases i
      · exact hp 0
      exact hp 1
    have hm : e q ∈ B := he ▸ Set.mem_image_of_mem _ hq
    obtain ⟨⟨u,hu⟩,⟨w,hw⟩,_⟩ := extend_sides h hs _ hm
    obtain ⟨hr,hr'⟩ := hp 2
    have hc := h.1.2.1.convex (show (e q,0,u) ∈ K from hu) (show (e q,1,w) ∈ K from hw)
      (sub_nonneg.mpr hr') hr (sub_add_cancel _ _)
    simp only [Prod.smul_mk,Prod.mk_add_mk,← add_smul,sub_add_cancel,one_smul,
      smul_zero,smul_eq_mul,mul_one,zero_add] at hc
    refine ⟨_,hc,?_⟩
    funext i
    fin_cases i <;> simp [P,q]
  · rintro ⟨p,x,y⟩ ⟨q,r,s⟩ hpq
    have hl : p = q := by
      apply e.symm.injective
      ext i
      fin_cases i
      · exact congrFun hpq 0
      exact congrFun hpq 1
    have heq : x = r := congrFun hpq 2
    subst q r
    exact ⟨y-s,by simp [upRay,Prod.smul_mk,Prod.mk_add_mk]⟩
  intro x y a b hab
  have ha : e.symm (a • x.1 + b • y.1) = a • e.symm x.1 + b • e.symm y.1 := by
    change e.symm.toAffineMap (a • x.1 + b • y.1) = _
    rw [show a = 1-b by linarith,← AffineMap.lineMap_apply_module,
      e.symm.toAffineMap.apply_lineMap,AffineMap.lineMap_apply_module]
    rfl
  funext i
  fin_cases i <;> simp [P,ha]

theorem CubeProject.extend (h : CubeProject K P) (hx : x ∈ K)
    (ha : activeCorner (P x) b) :
    ∃ y ∈ K, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t=1 ∧
      ∀ z, P z = cubeCorner b → P (s • z + t • y) = P x := by
  obtain ⟨r,hr,hr'⟩ := cube_extend (h.into x hx) ha
  obtain ⟨y,hy,he⟩ := h.onto _ hr'
  have hn : 0 < 1+r := by linarith
  have heq : r/(1+r) + 1/(1+r) = 1 := by field_simp; ring
  refine ⟨y,hy,r/(1+r),1/(1+r),div_pos hr hn,by positivity,heq,?_⟩
  intro z hz
  rw [h.linear _ _ _ _ heq,hz,he]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

end ParallelPlanes
