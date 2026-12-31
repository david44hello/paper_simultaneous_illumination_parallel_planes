-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SpikeFamily
public import ParallelPlanes.Proofs.OneTurn

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t n : ℕ} {C : Family t} {a b d : Fin n → ℝ}

def TwoSamples (d : Fin n → ℝ) (p q : ℝ) :=
  ∃ i j, i ≠ j ∧ OpenArc p q (d i) ∧ OpenArc p q (d j)

theorem Traces.twice_packed (hc : Traces C a b) (d : Fin n → ℝ)
    (ht : ∀ i, TwoSamples d (a i) (b i)) (hs : ∀ r, TwoSamples d r (r+180)) :
    packing C * 2 ≤ n := by
  obtain ⟨P,hp,hcard⟩ := (packing_bound hc.bodies).2
  let R (x : ↥P) (i : Fin n) := Illuminates (C x.val.1) (unitVecDeg (d i)) x.val.2
  have hh (x : ↥P) : ∃ i j, i ≠ j ∧ R x i ∧ R x j := by
    rcases hc.remaining _ _ (hp.1 x.val x.property) with ⟨k,hk⟩|⟨r,hr⟩
    · obtain ⟨i,j,hne,hi,hj⟩ := ht k
      exact ⟨i,j,hne,(hk _).mpr hi,(hk _).mpr hj⟩
    obtain ⟨i,j,hne,hi,hj⟩ := hs r
    exact ⟨i,j,hne,hr _ hi,hr _ hj⟩
  choose f g hne hf hg using hh
  let F (x : ↥P × Bool) := if x.2 then f x.1 else g x.1
  have hf' (x : ↥P × Bool) : R x.1 (F x) := by
    unfold F
    split <;> [exact hf _;exact hg _]
  have hi : Function.Injective F := by
    rintro ⟨x,s⟩ ⟨y,u⟩ he
    have hxy : x = y := by
      apply Subtype.ext
      by_contra h
      exact hp.2 x.val x.property y.val y.property h
        ⟨_,hf' (x,s),by rw [he]; exact hf' (y,u)⟩
    subst y
    cases s <;> cases u <;> simp [F,hne,Ne.symm (hne x)] at *
  simpa [hcard] using Fintype.card_le_of_injective F hi

private theorem normalize_angle (v : Plane) (hv : v ≠ 0) :
    ∃ q : ℝ, ∀ A x, Illuminates A v x → Illuminates A (unitVecDeg q) x := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hv').le,inv_mul_cancel₀ hv'.ne']
  obtain ⟨q,_,hq⟩ := exists_angle_unitVecDeg hu
  exact ⟨q,fun _ _ h => hq ▸ illuminates_smul_pos (inv_pos.mpr hv') h⟩

theorem Traces.twice_hit (hc : Traces C a b)
    (ht : ∀ q, ∃ i j : Fin n, ∀ k, OpenArc (a k) (b k) q → k = i ∨ k = j) :
    n ≤ simultaneous C * 2 := by
  obtain ⟨U,hU,hu⟩ := simultaneous_attained hc.bodies
  choose f x hx hf using hc.corners
  have chooseRay (i : Fin n) : ∃ v : ↥U, Illuminates (C (f i)) v.val (x i) := by
    obtain ⟨v,hv,hh⟩ := hu _ _ (hx i)
    exact ⟨⟨v,hv⟩,hh⟩
  choose v hv using chooseRay
  have choice (w : ↥U) : ∃ i j : Fin n, ∀ k, v k = w → k = i ∨ k = j := by
    by_cases h0 : w.val = 0
    · obtain ⟨i,j,_⟩ := ht 0
      exact ⟨i,j,fun k hk => ((hv k).1 (by rw [hk,h0])).elim⟩
    obtain ⟨q,hq⟩ := normalize_angle _ h0
    obtain ⟨i,j,hh⟩ := ht q
    exact ⟨i,j,fun k hk => hh k ((hf k q).mp (hq _ _ (by rw [← hk]; exact hv k)))⟩
  choose i j hh using choice
  let F (k : Fin n) : ↥U × Bool := (v k,decide (k = i (v k)))
  let G (p : ↥U × Bool) := if p.2 then i p.1 else j p.1
  have hgf : Function.LeftInverse G F := by
    intro k
    simp only [G,F,decide_eq_true_eq]
    split
    · exact (by assumption : k = i (v k)).symm
    · exact ((hh (v k) k rfl).resolve_left (by assumption)).symm
  simpa [hU] using Fintype.card_le_of_injective F hgf.injective

theorem traces_gap {s : ℕ} (hc : Traces C a b) (hn : n = 2*s+1) (d : Fin n → ℝ)
    (ht : ∀ i, TwoSamples d (a i) (b i)) (hs : ∀ r, TwoSamples d r (r+180))
    (hcap : ∀ q, ∃ i j : Fin n, ∀ k, OpenArc (a k) (b k) q → k = i ∨ k = j) :
    Occurs t s (s+1) := by
  have hpack := hc.twice_packed d ht hs
  have hhit := hc.twice_hit hcap
  have hgap := (one_gap hc.bodies).2
  exact ⟨C,hc.bodies,by omega,by omega⟩

theorem traces_equal (hc : Traces C a b) (d : Fin n → ℝ)
    (ht : ∀ i, OpenArc (a i) (b i) (d i))
    (hs : ∀ r, ∃ i, OpenArc r (r+180) (d i))
    (hcap : ∀ q i j, OpenArc (a i) (b i) q → OpenArc (a j) (b j) q → i = j) :
    Occurs t n n := by
  choose f x hx hf using hc.corners
  have hlow : n ≤ packing C := by
    apply packing_tuple hc.bodies n (fun i => ⟨(f i,x i),hx i⟩)
    rintro i j hne ⟨q,hi,hj⟩
    exact hne (hcap q i j ((hf i q).mp hi) ((hf j q).mp hj))
  have hu : simultaneous C ≤ n := by
    refine Nat.sInf_le ⟨Finset.univ.image (fun i => unitVecDeg (d i)),
      Finset.card_image_le.trans (by simp),?_⟩
    intro j z hz
    rcases hc.remaining j z hz with ⟨i,hi⟩|⟨r,hr⟩
    · exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),(hi _).mpr (ht i)⟩
    obtain ⟨i,hi⟩ := hs r
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),hr _ hi⟩
  have h := (packing_bound hc.bodies).1
  exact ⟨C,hc.bodies,by omega,by omega⟩

end ParallelPlanes
