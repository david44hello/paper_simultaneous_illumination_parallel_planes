-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.EdgeLevel
public import ParallelPlanes.Proofs.LiftGroup

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {a b : Plane} {g : Plane →ₗ[ℝ] ℝ} {o : Euc (n+2)}

private theorem shared_step (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    (hk : IsConvexBody K) (ha : a ∈ localPlane ι K o) (hb : b ∈ localPlane ι K o)
    (hc : AreCompatible K (planePoint ι o a) (planePoint ι o b)) :
    ∃ (v : Euc (n+2)) (r : ℝ), 0 < r ∧ v ≠ 0 ∧ ∀ z ∈ segment ℝ a b,
      ∀ t : ℝ, 0 < t → t ≤ r → planePoint ι o z + t • v ∈ interior K := by
  obtain ⟨v,⟨hne,ra,hra,hta⟩,_,rb,hrb,htb⟩ := hc
  refine ⟨v,min ra rb,lt_min hra hrb,hne,?_⟩
  rintro _ ⟨s,u,hs,hu,hsu,rfl⟩ t ht ht'
  have h₁ := Illuminates.mono hk.convex (show planePoint ι o a ∈ K from ha)
    hra hta ht (ht'.trans (min_le_left _ _))
  have h₂ := Illuminates.mono hk.convex (show planePoint ι o b ∈ K from hb)
    hrb htb ht (ht'.trans (min_le_right _ _))
  have he : planePoint ι o (s • a + u • b) + t • v =
      s • (planePoint ι o a + t • v) + u • (planePoint ι o b + t • v) := by
    unfold planePoint
    rw [map_add,map_smul,map_smul]
    change o + (s • (ι a : Euc (n+2)) + u • (ι b : Euc (n+2))) + t • v =
      s • (o + (ι a : Euc (n+2)) + t • v) + u • (o + (ι b : Euc (n+2)) + t • v)
    calc
      _ = (s+u) • (o+t • v) + (s • (ι a : Euc (n+2)) + u • (ι b : Euc (n+2))) := by
        rw [hsu,one_smul]; abel
      _ = _ := by module
  rw [he]
  exact hk.convex.interior h₁ h₂ hs hu hsu

/-- A single light for the two ends of a longest exposed chord
leaves at most one more light for its entire section. -/
theorem edge_save (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) (ho : o ∈ fiber (r := 2) P K p)
    (hp : p ∈ sites P K 2) (he : LongEdge (localPlane ι K o) a b g)
    (hc : AreCompatible K (planePoint ι o a) (planePoint ι o b)) :
    SiteCover P K {p} 2 := by
  obtain ⟨d,R,hR,hreach⟩ := edge_exit (plane_body ι h.2.1 ho hp.2) he
  obtain ⟨v,r,hr,hv,hstep⟩ := shared_step ι h.2.1 he.anti.1 he.anti.2.1 hc
  let w := intoKer ι d + (r/R) • v
  refine ⟨{v,w}, (Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro x hx hxp
  have hx' : x ∈ fiber (r := 2) P K p := ⟨hx.1,hxp⟩
  rw [← fiber_in_coordinates ι ho] at hx'
  obtain ⟨z,hz,rfl⟩ := hx'
  rcases hreach z hz with hs|⟨t,ht,htR,hs⟩
  · exact ⟨v,by simp,hv,r,hr,hstep z hs r hr le_rfl⟩
  have hi : planePoint ι o z + t • w ∈ interior K := by
    have heq : planePoint ι o (z + t • d) = planePoint ι o z + t • intoKer ι d := by
      unfold planePoint intoKer
      rw [add_assoc, map_add, map_smul] <;> rfl
    dsimp only [w]
    rw [smul_add,smul_smul,← add_assoc,← heq]
    apply hstep _ hs _ (by positivity)
    exact (mul_le_mul_of_nonneg_right htR (by positivity : 0 ≤ r/R)).trans
      (mul_div_cancel₀ r hR.ne').le
  have hw : w ≠ 0 := by
    intro h0
    rw [h0,smul_zero,add_zero] at hi
    have hfr := h.2.1.extremePoints_subset_frontier hx
    rw [h.2.1.frontier_eq_sdiff] at hfr
    exact hfr.2 hi
  exact ⟨w,by simp,hw,t,ht,hi⟩

end ParallelPlanes
