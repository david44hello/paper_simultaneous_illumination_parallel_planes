<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Nine of the thirteen main theorems are proved in full, together with parts of Theorems 1.4 and 1.5. The 14 comparisons cover Theorems 1.1, 1.2, 1.4(a), 1.4(b), the upper bound and parallelotope sufficiency in Theorem 1.5, and Theorems 1.6, 1.7, 1.8, 3.1, 3.2, 3.3 and 3.4. Each uses only Lean's three standard axioms. None assumes an external theorem, a computation or another step of the paper.

Theorems 1.3, 1.4(c), 1.4(d), the strict bound and converse rigidity in Theorem 1.5, and Theorem 1.9 remain open in this formalization. The [claim map](CLAIM_MAP.tsv) lists the supporting results separately.

| Check | Scope | Result |
| --- | --- | --- |
| Lean 4 | Proofs of the 14 selected statements | Passed |
| nanoda | Independent kernel check of the exported proofs for those 14 statements | Passed |
| Comparator | Agreement with the 14 standalone Lean statements | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_simultaneous_illumination_parallel_planes/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.

# Martini and Soltan's (1999) Planar Illumination Problem Is Solved, and Hadwiger's (1957) Conjecture Holds for 4D Convex Hulls of Six Parallel Planar Sets

Dave Goel

[Paper, version 3](https://doi.org/10.5281/zenodo.25820833) · [Proof guide](WHAT_TO_READ.md) · [Lean statements](ParallelPlanes/Paper/Statements.lean)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes).

## Results

All dimensions here are finite Euclidean spaces. A convex body is a compact convex set with nonempty interior. A nonzero direction illuminates a point when some positive step along it enters the interior. The illumination number `I(K)` is the infimum over natural bounds on the size of a finite direction set illuminating the frontier of `K`. A parallelotope is an invertible affine image of the unit cube `[0, 1]^d`.

- **Theorem 1.1.** For every `t ≥ 1`, the planar simultaneous illumination number `b(t, 2)` equals `4, 6, 7, 9` for `t = 1, 2, 3, 4` and `2t` for `t ≥ 5`. For `0 < φ ≤ 90` degrees, attaining count `7` at `t = 3` holds if and only if `φ ≤ 45`, and attaining count `9` at `t = 4` holds if and only if `φ ≤ 30`. Whenever `t ≥ 2` and at least one body in the family is a parallelogram, `2t` directions suffice.
- **Theorem 1.2.** For a convex body `K ⊆ ℝ^3` and a surjective linear map `P : ℝ^3 → ℝ` whose projected extreme-point set is finite, at most three projected locations imply `I(K) ≤ 8` with equality if and only if `K` is a parallelepiped, and at most four projected locations imply `I(K) ≤ 9`.
- **Theorem 1.4(a) and 1.4(b).** In dimension `n ≥ 2`, every full-dimensional non-parallelotope convex polytope `B ⊆ ℝ^n` with at most `2^n + 2` vertices satisfies `I(B) ≤ 2^n − 1`. For a surjective linear projection `P : ℝ^(n+2) → ℝ^n` of a convex body `K` onto `B = P(K)` with at most `2^n + 1` projected extreme-point locations, `I(K) ≤ 2^(n+2)` with equality if and only if `K` is a parallelotope, and `I(K) ≤ 4 · 2^n − 1` whenever `B` is not a parallelotope. Parts (c) and (d) at `2^n + 2` locations remain open.
- **Theorem 1.5 (upper bound and parallelotope sufficiency).** For a convex body `K ⊆ B × [0, 1]^2` projecting onto a planar convex body `B ⊆ ℝ^2` whose extreme-base fibers meet all four sides of `[0, 1]^2` and each contain a horizontal or vertical unit chord, `I(K) ≤ 16`. Every four-dimensional parallelotope in `ℝ^2 × ℝ^2` has illumination number `16`. Converse rigidity at `16` and the bound `15` for non-parallelogram bases remain open.
- **Theorem 1.6.** For `n ≥ 1` and a convex body `K ⊆ B × [0, 1]^2` projecting onto a convex body `B ⊆ ℝ^n` whose extreme-base fibers meet all four sides of `[0, 1]^2`, each diagonal crossing together with the corresponding incident-side condition at the two opposite corners implies the corner-localized diagonal bound.
- **Theorem 1.7.** For a convex body `K ⊆ B × [0, 1]^2` projecting onto a planar convex body `B ⊆ ℝ^2` whose extreme-base fibers meet all four sides of `[0, 1]^2` and satisfy the incident-side non-isolation condition at every occurring corner, `I(K) ≤ 16`.
- **Theorem 1.8.** For `k ≥ 4`, a paired convex `2k`-gon `B ⊆ ℝ^2`, and a convex body `K ⊆ B × [0, 1]^2` projecting onto `B` in which every corner of `[0, 1]^2` occurs over every closed edge of `B`: four-side contacts and mixed unit chords at extreme base points give `I(K) ≤ 14`, and `k ≥ 8` gives `I(K) ≤ 12` without chord or four-side hypotheses.
- **Theorem 3.1.** For every `t ≥ 1`, every family of `t` planar convex bodies has simultaneous illumination number equal to its packing number or one larger; the exact set of attained pairs is characterized, with threshold shift at `t = 11`; and for every positive integer `k`, exceeding `k` lights forces packing number strictly greater than `k` across all families if and only if `k = 1` or `k` is at least the threshold.
- **Theorem 3.2.** For `n ≥ 1` and a surjective linear projection `P : ℝ^(n+2) → ℝ^n` with finitely many projected extreme-point locations, any valid grouping of full-dimensional fiber sites gives an upper bound on `I(K)`, minimum-group groupings are bounded by the projection budget, `I(K)` equals that budget if and only if the extreme points of `K` form a pairwise incompatible set of that cardinality, and both numerical criteria imply Hadwiger's bound and parallelotope rigidity.
- **Theorem 3.3.** Under a disjoint two-vertex or three-vertex assignment on a convex polytope base `B` with `v` vertices in dimension `n ≥ 1`, `I(K) ≤ 4v`, equality yields `4v` pairwise incompatible points in `K`, and `v ≤ 2^n` implies Hadwiger's bound and parallelotope rigidity.
- **Theorem 3.4.** Under crossed-chord fibers over a compact subset `H ⊆ B` whose convex hull has nonempty interior in dimension `n ≥ 1`, six ambient directions suffice over any compact jointly inward subset of `H`, `6 I(conv H)` directions suffice over `H` (giving `I(K) ≤ 6 I(B)` when `H` contains all projected extreme points), five directions suffice for three jointly inward points under a full-square witness and full-side fibers, and in dimension `2` over a non-parallelogram base with full-side fibers and a corner missed on opposite supporting lines, `I(K) ≤ 15`.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git and Bash. The project pins Lean and Mathlib to version 4.37.1. In this directory run

```sh
lake exe cache get
bash scripts/check.sh
```

The script builds the proof library, displays the axiom dependencies and runs Comparator. A successful run ends with `Your solution is okay!` from Comparator. The guide explains the 14 intentional proof placeholders in the standalone challenge.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE) and [NOTICE](NOTICE) for the source of the reused geometry modules.
