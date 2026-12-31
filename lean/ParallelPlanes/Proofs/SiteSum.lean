-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AssignCost

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {j m : ℕ} {S : Set (Euc n)} {A : Finset (Euc n)}

theorem site_sum (A : Finset (Euc n)) (ha : ∀ x ∈ A, SiteCover P K {x} m) :
    SiteCover P K A (m*A.card) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert x A hx ih =>
    rw [Finset.card_insert_of_notMem hx, Nat.mul_succ, Finset.coe_insert,
      ← Set.singleton_union,add_comm]
    exact cover_union (ha x (Finset.mem_insert_self _ _))
      (ih fun z hz => ha z (Finset.mem_insert_of_mem hz))

theorem site_extra (hc : SiteCover P K {p,v} j) (hv : v ∈ A)
    (ha : ∀ x ∈ A, x ≠ v → SiteCover P K {x} m) :
    SiteCover P K (insert p (A : Set (Euc n))) (j + m*(A.card-1)) := by
  have hr := site_sum (A.erase v) (P := P) (K := K) (m := m)
    (fun x hx => ha x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)
  have he : ({p,v} : Set (Euc n)) ∪ ↑(A.erase v) = insert p (A : Set (Euc n)) := by
    rw [Set.insert_union,Set.singleton_union,← Finset.coe_insert,Finset.insert_erase hv]
  have ht := cover_union hc hr
  rwa [he, Finset.card_erase_of_mem hv] at ht

theorem site_one_less {x : Euc n} (hc : A.card = 3) (hv : v ∈ A) (hx : x ∈ A) (hne : x ≠ v)
    (hpair : SiteCover P K {p,v} 4) (hl : SiteCover P K {x} 3)
    (ha : ∀ y ∈ A, SiteCover P K {y} 4) : SiteCover P K (insert p (A : Set (Euc n))) 11 := by
  let R := (A.erase v).erase x
  have hxe := Finset.mem_erase.mpr ⟨hne,hx⟩
  have hr := site_sum (P := P) (K := K) (m := 4) R
    (fun y hy => ha y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
  have he : {p,v} ∪ ({x} ∪ (R : Set (Euc n))) = insert p (A : Set (Euc n)) := by
    dsimp [R]
    rw [← Finset.coe_insert,Finset.insert_erase hxe,
      Set.insert_union,Set.singleton_union,← Finset.coe_insert,Finset.insert_erase hv]
  have hcard : R.card = 1 := by
    rw [show R = (A.erase v).erase x from rfl, Finset.card_erase_of_mem hxe,
      Finset.card_erase_of_mem hv,hc]
  have ht := cover_union hpair (cover_union hl hr)
  rw [he,hcard] at ht
  exact ht

theorem site_exact_sum (hk : IsConvexBody K) (A : Finset (Euc n))
    (ha : ∀ x ∈ A, (atSites P K {x}).Finite ∧ (atSites P K {x}).ncard = m) :
    Account P K (A : Set (Euc n)) (m*A.card) := by
  have ht (x : A) : SharpCover P K {x.val} m := by
    obtain ⟨hf,he⟩ := ha _ x.2
    exact ⟨site_increase (cover_marked hk hf) he.le, .inr ⟨hf,he.le⟩⟩
  have hu := sharp_sum (P := P) (K := K) (fun x : A => {x.val}) (fun _ => m) ht
  have he : (⋃ x : A, ({x.val} : Set (Euc n))) = ↑A := by ext; simp
  rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,mul_comm] at hu
  exact sharp_account hk hu

theorem easy_account (hc : SiteCover P K S 11) : Account P K S 12 :=
  ⟨site_increase hc (by decide),.inl ⟨11, by decide,hc⟩⟩

end ParallelPlanes
