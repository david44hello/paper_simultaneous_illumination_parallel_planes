-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SeparateApart
public import ParallelPlanes.Proofs.OppositePoint
public import ParallelPlanes.Proofs.OppositeLow

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M : Set Plane} {a b c d : Plane} {g : Plane →ₗ[ℝ] ℝ}

structure Aligned (A M : Set Plane) (a b c d : Plane) (g : Plane →ₗ[ℝ] ℝ)
    : Prop extends Facing A M a b c d g where
  fa : a ∈ frontier A
  fb : b ∈ frontier A
  fc : c ∈ frontier M
  fd : d ∈ frontier M
  left : Apart A a M c
  right : Apart A b M d

theorem Aligned.flip (h : Aligned A M a b c d g) : Aligned M A c d a b (-g) := by
  refine ⟨⟨h.second,by rw [neg_neg]; exact h.first,?_,h.split.symm⟩,h.fc,h.fd,h.fa,h.fb,?_,?_⟩
  · obtain ⟨t,ht,he⟩ := h.parallel
    exact ⟨t⁻¹,inv_pos.mpr ht,by rw [← he,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]⟩
  · rintro ⟨u,hc,ha⟩
    exact h.left ⟨u,ha,hc⟩
  · rintro ⟨u,hd,hb⟩
    exact h.right ⟨u,hb,hd⟩

theorem Aligned.extra_min (h : Aligned A M a b c d g) (hA : IsConvexBody A)
    (hM : IsConvexBody M) {e : Plane} (he : ExtraMark A M a b c d e) :
    (∀ z ∈ A, g e ≤ g z) ∧ (∀ z ∈ A, g z = g e → z = e) := by
  have hu (z) (hz : z ∈ A) (heq : g z = g e) :=
    opposite_unique hA hM h.fa h.fb h.fc h.fd h.toFacing h.left h.right he hz heq
  exact ⟨opposite_low hA h.first he.front hu,hu⟩

/-- The two oppositely supported long chords forced by a failed four-ray cover. -/
def Obstruction (A M : Set Plane) :=
  ∃ a b c d g, Aligned A M a b c d g

theorem Obstruction.flip (h : Obstruction A M) : Obstruction M A := by
  obtain ⟨_,_,_,_,_,hf⟩ := h
  exact ⟨_,_,_,_,_,hf.flip⟩

theorem obstruction_of_marks (hA : IsConvexBody A) (hM : IsConvexBody M)
    (ha : a ∈ frontier A) (hb : b ∈ frontier A) (hc : c ∈ frontier M) (hd : d ∈ frontier M)
    (hab : AreAntipodal A a b) (hcd : AreAntipodal M c d) (hpar : along (b-a) (d-c))
    (hl : Apart A a M c) (hr : Apart A b M d) (hex : ∃ e, ExtraMark A M a b c d e) :
    Obstruction A M := by
  obtain ⟨g,hg,hu,hv⟩ := separate_apart hA hM ha hc hl
  have he : g b = g a ∧ g d = g c := by
    obtain ⟨r,hpos,hs⟩ := hpar
    have heq := congrArg g hs
    rw [map_smul,smul_eq_mul,map_sub,map_sub] at heq
    have hba := hu b hab.2.1
    have hdc := hv d hcd.2.1
    have hb' : g b = g a := by nlinarith
    exact ⟨hb',by rw [hb',sub_self,mul_zero] at heq; linarith⟩
  exact ⟨a,b,c,d,g,⟨⟨⟨hab,hg,he.1,hu⟩,⟨hcd,neg_ne_zero.mpr hg,by simp [he.2],
    fun z hz => neg_le_neg (hv z hz)⟩,hpar,.inl hex⟩,ha,hb,hc,hd,hl,hr⟩⟩

end ParallelPlanes
