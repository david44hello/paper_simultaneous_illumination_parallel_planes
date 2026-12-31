-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.SectionChart
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

theorem LongEdge.rev (he : LongEdge A x y g) : LongEdge A y x g := by
  refine ⟨?_,he.nz,he.level.symm,fun z hz => (he.top z hz).trans_eq he.level.symm⟩
  obtain ⟨hx,hy,m,hm,hs⟩ := he.anti
  exact ⟨hy,hx,-m,neg_lt_neg hm,fun z hz => ⟨neg_le_neg (hs z hz).2,neg_le_neg (hs z hz).1⟩⟩

theorem ExtraMark.rev (h : ExtraMark A M x y c d o) : ExtraMark A M y x d c o :=
  ⟨h.front,h.right,h.left,h.miss₂,h.miss₁⟩

theorem Aligned.rev (ha : Aligned A M x y c d g) : Aligned A M y x d c g := by
  refine ⟨⟨ha.first.rev,ha.second.rev,?_,?_⟩,ha.fb,ha.fa,ha.fd,ha.fc,ha.right,ha.left⟩
  · obtain ⟨t,ht,he⟩ := ha.parallel
    exact ⟨t,ht,by rw [← neg_sub y x,smul_neg,he,neg_sub]⟩
  · rcases ha.split with ⟨z,hz⟩|⟨z,hz⟩
    · exact .inl ⟨_,hz.rev⟩
    · exact .inr ⟨_,hz.rev⟩

theorem LongEdge.neq (he : LongEdge A x y g) : y-x ≠ 0 := by
  obtain ⟨_,_,m,hm,_⟩ := he.anti
  exact sub_ne_zero.mpr fun hy => hm.ne (congrArg m hy.symm)

theorem LongEdge.ker (he : LongEdge A x y g) : g (y-x) = 0 := by
  rw [map_sub,he.level,sub_self]

theorem LongEdge.span (he : LongEdge A x y g) {u : Plane} (hu : g u = 0) :
    ∃ s : ℝ, s • (y-x) = u := by
  obtain ⟨v,_,_,hs⟩ := axis_kernel_generator g he.nz
  obtain ⟨s,h1⟩ := hs (y-x) he.ker
  obtain ⟨t,h2⟩ := hs u hu
  have hn : s ≠ 0 := by
    rintro rfl
    exact he.neq (by rw [← h1,zero_smul])
  exact ⟨t/s,by rw [← h1,smul_smul,div_mul_cancel₀ _ hn,h2]⟩

theorem Aligned.orient (ha : Aligned A M x y c d g) (hj : j (d-c) ≠ 0) :
    ∃ x' y' c' d', Aligned A M x' y' c' d' g ∧ 0 < j (d'-c') := by
  rcases lt_or_gt_of_ne hj with h|h
  · exact ⟨_,_,_,_,ha.rev,by rw [← neg_sub d c,map_neg]; exact neg_pos.mpr h⟩
  · exact ⟨_,_,_,_,ha,h⟩

theorem make_chart (m n : Plane →ₗ[ℝ] ℝ) (u v : Plane)
    (hm : m u = 1) (hn : n u = 0) (hm' : m v = 0) (hn' : n v = 1) :
    ∃ L : Plane ≃ₗ[ℝ] Z, ∀ z, L z = (m z,n z) := by
  let T := m.prod n
  have hs : Function.Surjective T := by
    rintro ⟨s,t⟩
    refine ⟨s • u + t • v,?_⟩
    simp [T,hm,hn,hm',hn']
  have hi : Function.Injective T := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hs
    · simp [Plane,Euc,Module.finrank_prod]
  exact ⟨LinearEquiv.ofBijective T ⟨hi,hs⟩,fun _ => rfl⟩

theorem chart_val (L : Plane ≃ₗ[ℝ] Z) (p z : Plane) : chartAt L p z = L (z-p) := by
  change L (-p + z) = _
  rw [add_comm,sub_eq_add_neg]

theorem chart_diff (e : Plane ≃ᵃ[ℝ] Z) (x y : Plane) : e.linear (x-y) = e x - e y :=
  e.toAffineMap.linear_apply_vsub x y

theorem dominant_scale (hw : Dominant A M W) (he : LongEdge A x y g)
    (hc : c ∈ M) (hd : d ∈ M) {t : ℝ} (ht : t • (y-x) = d-c) : t ≤ 1 := by
  obtain ⟨m,hm,_,hs,_⟩ := hw _ _ _ he
  have hb := hs c hc d hd
  have hf := congrArg m ht
  rw [map_smul,map_sub,map_sub,smul_eq_mul] at hf
  nlinarith

end ParallelPlanes
