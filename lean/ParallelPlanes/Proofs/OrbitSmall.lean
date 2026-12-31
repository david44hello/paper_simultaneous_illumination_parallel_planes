-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OrbitColors

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t n d : ℕ} {c : ℕ → Fin t}

private def TripleStart (c : ℕ → Fin t) (d i : ℕ) (a : Fin t) :=
  c i = a ∧ c (i+d) = a ∧ c (i+d+d) = a

private theorem turn_start (h : ColorWheel n d c) {a : Fin t} {i : ℕ}
    (ha : TripleStart c d i a) : TripleStart c d (i+n) a := by
  unfold TripleStart
  rw [show i+n+d = i+d+n by omega, show i+d+n+d = i+d+d+n by omega,
    h.turn, h.turn, h.turn]
  exact ha

private theorem find_start (h : ColorWheel n d c)
    (hn : n = 13 ∧ d = 4 ∨ n = 15 ∧ d = 5) {a : Fin t}
    (ha : 3 ≤ (colorSites n c a).card) :
    ∃ i, i < n ∧ (n = 15 → i < 5) ∧ TripleStart c d i a := by
  obtain ⟨i,j,l,h1,h2,h3,h4,h5,h6,hi,hj,hl⟩ := h.triple ha
  rcases (show i+d = j ∧ j+d = l ∨
      n = 13 ∧ j+d = l ∧ l+d = i+n ∨
      n = 13 ∧ l+d = i+n ∧ i+d = j by omega) with ⟨hij,hjl⟩|⟨r,hjl,hli⟩|⟨r,hli,hij⟩
  · exact ⟨i,by omega,by omega,hi,by rw [hij,hj],by rw [hij,hjl,hl]⟩
  · exact ⟨j,by omega,by omega,hj,by rw [hjl,hl],by rw [hjl,hli,h.turn,hi]⟩
  exact ⟨l,by omega,by omega,hl,by rw [hli,h.turn,hi],
    by rw [hli,show i+n+d = j+n by omega,h.turn,hj]⟩

private theorem forbidden (h : ColorWheel n d c) {i j : ℕ} {a b : Fin t}
    (hi : TripleStart c d i a) (hj : TripleStart c d j b) (hab : a ≠ b) :
    j ≠ i ∧ j ≠ i+d ∧ j ≠ i+d+d ∧ j ≠ i+2 ∧ j ≠ i+d+2 ∧ j ≠ i+d+d+2 := by
  obtain ⟨hi0,hi1,hi2⟩ := hi
  obtain ⟨hj0,hj1,hj2⟩ := hj
  refine ⟨fun he => hab (by rw [← hi0,← hj0,he]),fun he => hab (by rw [← hi1,← hj0,he]),
    fun he => hab (by rw [← hi2,← hj0,he]),?_,?_,?_⟩
  · intro he
    apply h.tight i (hi0.trans hi1.symm)
    rw [show i+d+2 = j+d by omega,hj1,hj2]
  · intro he
    apply h.tight i (hi0.trans hi1.symm)
    rw [← he,hj0,hj1]
  · intro he
    apply h.tight (i+d) (hi1.trans hi2.symm)
    rw [← he,hj0,hj1]

private theorem start_distance (h : ColorWheel n d c)
    (hn : n = 13 ∧ d = 4 ∨ n = 15 ∧ d = 5) {a b : Fin t} {i j : ℕ}
    (hi : i < n) (hi' : n = 15 → i < 5) (hs : TripleStart c d i a)
    (hj : j < n) (hj' : n = 15 → j < 5) (ht : TripleStart c d j b)
    (hab : a ≠ b) :
    i+1 = j ∨ j+1 = i ∨ (n = 13 ∧ (i+12 = j ∨ j+12 = i)) ∨
      (n = 15 ∧ (i+4 = j ∨ j+4 = i)) := by
  have aux (r s : ℕ) (u v : Fin t) (hr : TripleStart c d r u)
      (hs' : TripleStart c d s v) (hn' : n = 15) : r+3 ≠ s := by
    intro eq
    apply h.tight s (hs'.1.trans hs'.2.1.symm)
    rw [show s+d+2 = r+d+d by omega,show r+d+d+d = r+n by omega,
      h.turn,hr.1,hr.2.2]
  have ordered (r s : ℕ) (u v : Fin t) (hr : TripleStart c d r u)
      (hs' : TripleStart c d s v) (huv : u ≠ v) (hrs : r ≤ s)
      (hsn : s < n) (h5 : n = 15 → s < 5) :
      r+1 = s ∨ (n = 13 ∧ r+12 = s) ∨ (n = 15 ∧ r+4 = s) := by
    have h1 := forbidden h hr hs' huv
    rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h2 := forbidden h hs' (turn_start h hr) huv.symm
      omega
    · have h2 := aux r s u v hr hs' rfl
      omega
  rcases le_total i j with hle|hle
  · have := ordered i j a b hs ht hab hle hj hj'
    omega
  have := ordered j i b a ht hs hab.symm hle hi hi'
  omega

/-- Three separate triple colors would have three mutually adjacent origins,
on either a cycle of thirteen sites or one of five residues. -/
theorem no_color_wheel (h : ColorWheel n d c)
    (hs : (5 ≤ t ∧ n = 2*t+3 ∧ d = t-1) ∨ (11 ≤ t ∧ n = 2*t+1 ∧ d = t-3)) :
    False := by
  have hh := many_triples h (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 <
      (Finset.univ.filter (fun a => 3 ≤ (colorSites n c a).card)).card by omega)
  obtain ⟨i,j,l,h1,h2,h3,_⟩ := h.triple (Finset.mem_filter.mp ha).2
  have hn : n = 13 ∧ d = 4 ∨ n = 15 ∧ d = 5 := by omega
  obtain ⟨u,hu,v,hv,w,hw,huv,hvw⟩ := first_three
    (Finset.univ.filter (fun a => 3 ≤ (colorSites n c a).card)) (by omega)
  obtain ⟨r,hr,hr',hrs⟩ := find_start h hn (Finset.mem_filter.mp hu).2
  obtain ⟨s,hs,hs',hss⟩ := find_start h hn (Finset.mem_filter.mp hv).2
  obtain ⟨q,hq,hq',hqs⟩ := find_start h hn (Finset.mem_filter.mp hw).2
  have h4 := start_distance h hn hr hr' hrs hs hs' hss huv.ne
  have h5 := start_distance h hn hs hs' hss hq hq' hqs hvw.ne
  have h6 := start_distance h hn hr hr' hrs hq hq' hqs (huv.trans hvw).ne
  omega

end ParallelPlanes
