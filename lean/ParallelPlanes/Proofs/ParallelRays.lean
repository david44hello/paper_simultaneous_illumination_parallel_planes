-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CommonTilt
public import ParallelPlanes.Proofs.CapThrough
public import ParallelPlanes.Proofs.ChordThrough

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

def Endpoints (N : Set Z) (D : Finset Z) :=
  IsConvexBody N ∧ ∀ z ∈ N,
    (∃ u ∈ D, Illuminates N u z) ∨ ∃ x ∈ N, ∃ y ∈ N, x.2 < z.2 ∧ z.2 < y.2

theorem uniform_endpoints {D : Finset Z} (h : Endpoints M D) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      IlluminatesSet M (D ∪ horizontalPair t) M := by
  obtain ⟨hm,h⟩ := h
  let V (t : ℝ) := D ∪ horizontalPair t
  let R (z : Z) (t : ℝ) := z ∈ M → ∃ u ∈ V t, Illuminates M u z
  have hpatch (z : Z) (hz : z ∈ M) : ∃ (U : Set Z) (r : ℝ),
      IsOpen U ∧ z ∈ U ∧ 0 < r ∧ ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → R y t := by
    rcases h z hz with ⟨u,hu,hl⟩|hh
    · exact ray_patch (D := V) (m := fun _ => u) continuous_const
        (fun _ => Finset.mem_union_left _ hu) hl
    exact horizontal_patch (D := V) hm hz hh
      (fun _ _ hu => Finset.mem_union_right _ hu)
  obtain ⟨b,hb,hm'⟩ := uniform_cover hm.isCompact R hpatch
  exact ⟨b,hb,fun t ht htr z hz => hm' z hz t ht htr hz⟩

theorem parallel_rays {q : Z} (ha : EndRays A d) (hw : EndRays W e)
    (hm : IsConvexBody M) (h : ∀ z ∈ M,
      (∃ u ∈ ({d,e,q} : Finset Z), Illuminates M u z) ∨
      ∃ x ∈ M, ∃ y ∈ M, x.2 < z.2 ∧ z.2 < y.2) : TwoLists A M W := by
  obtain ⟨b,hb,hm'⟩ := uniform_endpoints (D := {d,e,q}) (M := M) ⟨hm,h⟩
  obtain ⟨r,hr,ha'⟩ := uniform_end ha
  obtain ⟨s,hs,hw'⟩ := uniform_end hw
  let t := min r (min s b) / 2
  have hp := lt_min hr (lt_min hs hb)
  have ht : 0 < t := half_pos hp
  obtain ⟨ht₁,ht₂,ht₃⟩ := (show t < r ∧ t < s ∧ t < b by
    simpa only [lt_min_iff] using half_lt_self hp)
  let U := insert d (horizontalPair t)
  let V := insert q (insert e (horizontalPair t))
  refine ⟨U,V,?_,ha' t ht ht₁,?_,?_⟩
  · have hU := Finset.card_insert_le d (horizontalPair t)
    have hV := Finset.card_insert_le e (horizontalPair t)
    have hV' := Finset.card_insert_le q (insert e (horizontalPair t))
    have hh : (horizontalPair t).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    unfold U V
    omega
  · intro z hz
    obtain ⟨u,hu,hl⟩ := hw' t ht ht₂ z hz
    exact ⟨u,Finset.mem_insert_of_mem hu,hl⟩
  · intro z hz
    obtain ⟨u,hu,hl⟩ := hm' t ht ht₃ z hz
    refine ⟨u,?_,hl⟩
    simp only [U,V,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hu ⊢
    tauto

theorem cap_ray (ha : Cap A 1 h l r) {s : ℝ} (hl : 0 < l + h*s)
    (hr : r + h*s < 1) : EndRays A (s,1) := by
  refine ⟨ha.body,ha.top,ha.origin,⟨1,one_pos,ha.endPt⟩,?_⟩
  intro z hz hb
  have he : z.2 = -h := (hb _ ha.start).antisymm (ha.shallow z hz)
  obtain ⟨hzl,hzr⟩ := ha.span z hz he
  have hu := cap_through ha hz he (c := z.1 + h*s) (by linarith) (by linarith)
  have hv := illuminates_smul_pos (inv_pos.mpr ha.height) hu
  have eq : h⁻¹ • ((z.1+h*s-z.1,h) : Z) = (s,1) := by
    have hn := ha.height.ne'
    ext <;> simp [hn]
  rwa [eq] at hv

theorem band_ray (hm : IsConvexBody M) {z : Z} (hz : z ∈ M) (h0 : z.2 = 0)
    {T s : ℝ} (ht : 0 < T) (hl : (0,T) ∈ M) (hr : (1,T) ∈ M)
    (hs : 0 < z.1 + T*s) (hs' : z.1 + T*s < 1) : Illuminates M (s,1) z := by
  have hh := chord_through hm hz hl hr (by rw [h0]; exact ht.ne) hs hs'
  have hv := illuminates_smul_pos (inv_pos.mpr ht) hh
  have he : T⁻¹ • ((z.1+T*s-z.1,T-z.2) : Z) = (s,1) := by
    ext <;> simp [h0,ht.ne']
  rwa [he] at hv

end ParallelPlanes
