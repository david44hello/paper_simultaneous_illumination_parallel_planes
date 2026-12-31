-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Arc

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma ncard_subtype_card {α : Type} (s : Set α) [Fintype ↥s] :
    s.ncard = Fintype.card ↥s := by
  first
  | simpa using (Nat.card_eq_fintype_card (α := ↥s))
  | simp [Set.ncard, Set.encard, ENat.card, Cardinal.mk_fintype]

theorem count_extremes {t : ℕ} {C : Family t} (S : Set (Boundary C)) (hf : S.Finite)
    (he : ∀ i, ∀ z ∈ (C i).extremePoints ℝ, ∃ x ∈ S, x.val = (i,z)) :
    (∀ i, ((C i).extremePoints ℝ).Finite) ∧
    (∑ i, ((C i).extremePoints ℝ).ncard) ≤ S.ncard := by
  have hfin : ∀ i, ((C i).extremePoints ℝ).Finite := by
    intro i
    apply (hf.image (fun x : Boundary C => x.val.2)).subset
    intro z hz
    obtain ⟨x, hx, hval⟩ := he i z hz
    exact ⟨x, hx, congrArg Prod.snd hval⟩
  refine ⟨hfin, ?_⟩
  letI : Fintype ↥S := hf.fintype
  letI : ∀ i : Fin t, Fintype ↥((C i).extremePoints ℝ) :=
    fun i => (hfin i).fintype
  have hex : ∀ p : (Σ i : Fin t, ↥((C i).extremePoints ℝ)),
      ∃ x : ↥S, x.val.val = (p.1, p.2.val) := by
    intro p
    obtain ⟨x, hx, hval⟩ := he p.1 p.2.val p.2.property
    exact ⟨⟨x, hx⟩, hval⟩
  choose f htag using hex
  have hinj : Function.Injective f := by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    have hp : (i, z.val) = (j, w.val) :=
      (htag ⟨i, z⟩).symm.trans
        ((congrArg (fun x : ↥S => x.val.val) h).trans (htag ⟨j, w⟩))
    have hij : i = j := congrArg Prod.fst hp
    subst j
    have hzw : z = w := Subtype.ext (congrArg Prod.snd hp)
    subst w
    rfl
  simpa only [Fintype.card_sigma, ncard_subtype_card] using
    Fintype.card_le_of_injective f hinj

end ParallelPlanes
