# Guide to the proofs of simultaneous illumination and parallel planes

Theorem numbers as in version 3 of the paper.

Start with the [claim map](CLAIM_MAP.tsv) and [Statements.lean](ParallelPlanes/Paper/Statements.lean). Most main theorems are stated at the end of their respective proof modules and re-exported through [ParallelPlanes.lean](ParallelPlanes.lean) and [RegistrySolution.lean](RegistrySolution.lean). The 14 comparisons in [RegistryChallenge.lean](RegistryChallenge.lean) cover the nine complete main theorems (Theorems 1.1, 1.2, 1.6, 1.7, 1.8, 3.1, 3.2, 3.3 and 3.4) together with Theorems 1.4(a) and 1.4(b) and the upper bound and parallelotope sufficiency of Theorem 1.5. Theorems 1.3, 1.4(c), 1.4(d), the strict bound and converse rigidity in Theorem 1.5, and Theorem 1.9 remain open in this package. Seven supporting results are listed separately in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and checked in [PrintAxioms.lean](PrintAxioms.lean).

## Objects and assumptions

[HadwigerChromatic/Defs.lean](HadwigerChromatic/Defs.lean) defines convex bodies (compact, convex, nonempty interior), illumination by nonzero directions at positive displacement, `minLights`, `illuminationNumber`, `AreCompatible`, convex polytopes, exposed faces, `unitCube`, `IsParallelotope`, linear projections, fibers and minimum light angles. [ParallelPlanes/Defs.lean](ParallelPlanes/Defs.lean) adds planar families, `simultaneous`, `planarNumber`, `IsPacking`, `packing`, `Spectrum`, surjective projections `Project n` from `ℝ^(n+2)` to `ℝ^n`, projected extreme-point locations, fiber-dimension sites, `FiniteProjection`, `budget`, `Grouping`, `Assigned`, square-fiber predicates (`InSquare`, `HitsSides`, `Mixed`, `Incident`, `Crossed`, `FullSide`, `MissOpposite`), `Paired` convex `2k`-gons and `outsideCost`.

The 14 comparisons are unconditional in the sense that they require no unproved results or external computations. Every hypothesis states the dimension and geometric data of the corresponding theorem in version 3 of the paper. [Witness.lean](ParallelPlanes/Proofs/Witness.lean) is a compiled non-vacuity test showing that the main geometric hypotheses hold simultaneously on standard examples; it supplies no assumption to the main proofs.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The planar results and their uses

A family is a tuple indexed by `Fin t`, so repetitions are allowed. A packing selects boundary points labeled by their body so that no two selected points can use a common direction. A single body may supply several points. The definition tests all nonzero vectors because positive scaling preserves illumination, giving disjoint open light intervals on the circle.

For **Theorem 1.1**, start at [planar_b](ParallelPlanes/Proofs/PlanarExact.lean). The upper bounds use the interval packing argument and exclude incompatible arrangements of directions. The lower examples include opposite triangles and thin parallelograms. At `t = 3` and `t = 4`, `high_angle` gives the necessary angle bounds, and `example_3` and `example_4` reach the endpoints `45` and `30` degrees.

For **Theorem 3.1**, [spectrum](ParallelPlanes/Proofs/Spectrum.lean) combines the one-unit gap, necessary restrictions on the packing and illumination counts, and attaining families in [SpectrumExamples.lean](ParallelPlanes/Proofs/SpectrumExamples.lean). The construction uses a disk with added points to realize prescribed normal arcs. Attainment of the packing supremum is proved in [Pack.lean](ParallelPlanes/Proofs/Pack.lean).

For **Theorem 3.2**, [finite_projection](ParallelPlanes/Paper/Statements.lean) combines [PlanarEquality.lean](ParallelPlanes/Proofs/PlanarEquality.lean), [FiniteProjection.lean](ParallelPlanes/Proofs/FiniteProjection.lean) and [ProjectionBase.lean](ParallelPlanes/Proofs/ProjectionBase.lean). Finite sampling, two turns around the circle and compactness control disjoint light intervals. At equality the distinguished exposed points fit inside the extremal packing, and separation recovers all extreme points.

## Finite projections

For **Theorem 3.3**, [assignment](ParallelPlanes/Proofs/Assigned.lean) takes disjoint assignments as its geometric hypothesis, using either two endpoints of an open segment or three distinct vertices of the minimal exposed face. The remaining triple of planar sections is handled by `three_sections` in [ParallelSeven.lean](ParallelPlanes/Proofs/ParallelSeven.lean).

For **Theorem 1.2**, [three_planes](ParallelPlanes/Proofs/ThreePlanes.lean) uses the two endpoints of an interval base, and at four locations orders the middle two before applying `four_line` to the full list without assuming polygonality of planar sections.

For **Theorem 1.4(a)**, [polytope_few_vertices](ParallelPlanes/Proofs/Few.lean) uses planar illumination in dimension two and transports a finite boundary-set theorem through coordinate equivalence in higher dimensions. For **Theorem 1.4(b)**, [one_extra](ParallelPlanes/Proofs/OneExtra.lean) uses an assignment on parallelotope bases and the improved base bound otherwise, with [BoxGap.lean](ParallelPlanes/Proofs/BoxGap.lean) restricting projected vertices of an affine cube. Parts (c) and (d) at `2^n + 2` locations remain open.

## Square fibers

For **Theorem 1.6**, [diagonal](ParallelPlanes/Proofs/Diagonal.lean) uses compact support tests for a common tilt without assuming a continuous choice of fibers. Both diagonal orientations carry their own strict crossing and incident-corner hypotheses, and `outsideCost` takes the supremum over compact subsets of the complement.

For **Theorem 1.7**, [nonisolated](ParallelPlanes/Proofs/Nonisolated.lean) removes parallelogram bases via `box_base` in [CubeLift.lean](ParallelPlanes/Proofs/CubeLift.lean). Over another base, if more than 16 lights were needed, the two diagonals yield adjacent large corners; reflections or exchange move them to the bottom, handled by either a lower triangle with three large corners or parity runs paired with top singleton intervals. Applying Theorem 1.7 gives the upper bound `16` of **Theorem 1.5** in [mixed_bound](ParallelPlanes/Proofs/MixedBound.lean), alongside parallelotope sufficiency in [box_image_number](ParallelPlanes/Proofs/MixedBound.lean).

For **Theorem 1.8**, [inner_polygon](ParallelPlanes/Proofs/InnerPolygon.lean) constructs the cyclic list of supporting angles, and [ArcCover.lean](ParallelPlanes/Proofs/ArcCover.lean) uses two arcs plus a mixed patch for `14` (`k ≥ 4`) or three arcs alone for `12` (`k ≥ 8`) under full closed-edge corner coverage.

For **Theorem 3.4**, [universal](ParallelPlanes/Proofs/Universal.lean) proves parts (a)–(c), including the compact-set version and the five-light improvement for triples using a full square witness, and [universal_planar](ParallelPlanes/Proofs/UniversalD.lean) proves part (d) (`I(K) ≤ 15`) from the corner missed on opposite supporting lines and the diagonal estimate.

## Checking the proofs

[RegistryChallenge.lean](RegistryChallenge.lean) repeats the required definitions and leaves exactly 14 theorem bodies open for comparison. [RegistrySolution.lean](RegistrySolution.lean) imports the proved library independently of that file. [comparator.json](comparator.json) lists the 14 theorem names and the permitted axioms, namely propositional extensionality, classical choice and quotient soundness. [PrintAxioms.lean](PrintAxioms.lean) displays dependencies for the 14 compared statements and seven supporting library results.

The comparison passed with Lean 4.37.1, Comparator and nanoda. These checks concern the exported proofs of the 14 named declarations. Agreement between a Lean statement and the printed mathematics requires reading the definitions and the paper.

## Reused sources and rights

The modules under `HadwigerChromatic/` originate in the companion to *Convex Bodies Projecting Along a Line onto a 0/1-Polytope Satisfy Hadwiger's (1957) Illumination Conjecture*, and the modules under `HadwigerNoTriple/` originate in the companion to *Hadwiger's (1957) Illumination Conjecture Holds for Polytopes Where No Direction Illuminates Three Vertices*. See [NOTICE](NOTICE) for exact source revisions and [LICENSE](../LICENSE) for rights.

Copyright (C) Dave Goel 2026–now. All rights reserved.
