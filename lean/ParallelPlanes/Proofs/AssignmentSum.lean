-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AccountFinish
public import ParallelPlanes.Proofs.AccountSharp
public import ParallelPlanes.Proofs.BeyondOne

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

/-- Assemble disjoint vertex assignments and retain the equality witnesses. -/
theorem assignment_sum (hn : 1 ≤ n) (h : FiniteProjection P K B)
    (A : Euc n → Finset (Euc n))
    (hA : ∀ p ∈ locations P K \ vertSet B, (A p : Set (Euc n)) ⊆ vertSet B)
    (hd : (locations P K \ vertSet B).Pairwise (fun p q => Disjoint (A p) (A q)))
    (hl : ∀ p ∈ locations P K \ vertSet B,
      Account P K (insert p (A p : Set (Euc n))) (4*(A p).card)) :
    Account P K (locations P K) (4*(vertSet B).ncard) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hpoly,hv,_⟩ := projected_vertices h
  let V := hpoly.extremePoints_finite.toFinset
  let J := (show (locations P K \ vertSet B).Finite from h.2.2.2.sdiff).toFinset
  let U := J.biUnion A
  let R := V \ U
  have hv' (v) : v ∈ V ↔ v ∈ vertSet B := Set.Finite.mem_toFinset _
  have hj (p) : p ∈ J ↔ p ∈ locations P K \ vertSet B := Set.Finite.mem_toFinset _
  have hu : U ⊆ V := by
    intro v hU
    obtain ⟨p,hp,hvp⟩ := Finset.mem_biUnion.mp hU
    exact (hv' _).mpr (hA p ((hj p).mp hp) hvp)
  have hd' : Set.PairwiseDisjoint (J : Set (Euc n)) A :=
    fun p hp q hq hne => hd ((hj p).mp hp) ((hj q).mp hq) hne
  let G (p : Euc n) := insert p (A p : Set (Euc n))
  have he (x) : x ∈ ⋃ p ∈ J, G p ↔ x ∈ J ∨ x ∈ U := by
    simp only [G,Set.mem_iUnion,Set.mem_insert_iff,Finset.mem_coe,U,Finset.mem_biUnion]
    constructor
    · rintro ⟨p,hp,rfl|hx⟩
      · exact .inl hp
      · exact .inr ⟨p,hp,hx⟩
    · rintro (hx|⟨p,hp,hx⟩)
      · exact ⟨x,hx,.inl rfl⟩
      · exact ⟨p,hp,.inr hx⟩
  have hg : Set.PairwiseDisjoint (J : Set (Euc n)) G := by
    intro p hp q hq hne
    change Disjoint (G p) (G q)
    rw [Set.disjoint_left]
    have hp' := (hj p).mp hp
    have hq' := (hj q).mp hq
    intro x hx hy
    rcases Set.mem_insert_iff.mp hx with rfl|hx <;> rcases Set.mem_insert_iff.mp hy with heq|hy
    · exact hne heq
    · exact hp'.2 (hA q hq' hy)
    · exact hq'.2 (heq ▸ hA p hp' hx)
    · exact Finset.disjoint_left.mp (hd' hp hq hne) hx hy
  have hg' := account_sum J G (fun p => 4*(A p).card) (fun p hp => hl p ((hj p).mp hp)) hg
  have hr := account_sum (P := P) (K := K) R (fun p => {p}) (fun _ => 4)
    (fun p hp => single_account h (hv ((hv' _).mp (Finset.mem_sdiff.mp hp).1))) (by
      intro x _ y _ hne
      simpa using hne)
  have her : (⋃ p ∈ R, ({p} : Set (Euc n))) = (R : Set (Euc n)) := by ext; simp
  rw [her] at hr
  have hdis : Disjoint (⋃ p ∈ J, G p) (R : Set (Euc n)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp h2
    exact (he x).mp h1 |>.elim (fun h3 => ((hj x).mp h3).2 ((hv' x).mp hx)) hx'
  have hall : (⋃ p ∈ J, G p) ∪ (R : Set (Euc n)) = locations P K := by
    ext x
    rw [Set.mem_union,he]
    constructor
    · rintro ((hx|hx)|hx)
      · exact ((hj x).mp hx).1
      · exact hv ((hv' x).mp (hu hx))
      · exact hv ((hv' x).mp (Finset.mem_sdiff.mp hx).1)
    · intro hx
      by_cases hbx : x ∈ vertSet B
      · by_cases hux : x ∈ U
        · exact .inl (.inr hux)
        · exact .inr (Finset.mem_sdiff.mpr ⟨(hv' x).mpr hbx,hux⟩)
      · exact .inl (.inl ((hj x).mpr ⟨hx,hbx⟩))
  have hec : (vertSet B).ncard = V.card := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun x => (hv' x).symm)
  have htot := account_add hg' hr hdis
  rw [hall,← Finset.mul_sum,← Finset.card_biUnion hd',Finset.sum_const,smul_eq_mul] at htot
  have hrc : R.card = V.card - U.card := Finset.card_sdiff_of_subset hu
  have hle := Finset.card_le_card hu
  change Account P K (locations P K) (4*U.card + R.card*4) at htot
  rwa [show 4*U.card + R.card*4 = 4*(vertSet B).ncard by omega] at htot

end ParallelPlanes
