-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Lights from the first list are tilted from the first end,
those from the second list from the second end. -/
def TwoLists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A M W : Set E) : Prop :=
  ∃ U V : Finset E, U.card + V.card ≤ 7 ∧ IlluminatesSet A U A ∧
    IlluminatesSet W V W ∧ IlluminatesSet M (U ∪ V) M

end ParallelPlanes
