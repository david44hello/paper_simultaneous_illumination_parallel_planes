# Martini and Soltan's (1999) Planar Illumination Problem Is Solved, and Hadwiger's (1957) Conjecture Holds for 4D Convex Hulls of Six Parallel Planar Sets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/GTKWV.XRSDS  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25773870  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25773869

## Abstract

Martini and Soltan (1999) asked for the least number $b(t,d)$ of directions that always suffice to illuminate $t$ convex bodies in $\mathbb{R}^d$ at the same time, where the bodies do not hide each other. We solve this problem in the plane: $b(t,2)=4,6,7,9$ for $t=1,2,3,4$, and $b(t,2)=2t$ for all $t\ge 5$. For $t\ge 5$ this improves the upper bound $2t+1$ of Soltan. We also compare the number of directions that $t$ planar bodies need with the largest number of pairwise disjoint intervals of illuminating directions at their boundary points, and we determine all pairs of values that occur. Then we use planar bodies as the fibers of bodies in higher dimensions. Hadwiger's illumination conjecture says that every convex body in $\mathbb{R}^d$ can be illuminated by at most $2^d$ directions, and that only parallelotopes need all $2^d$. We prove it, with the case of equality, for all convex bodies in $\mathbb{R}^4$ whose extreme points lie in at most six parallel two-dimensional planes, that is, for all convex hulls of six parallel planar sets, and for all convex bodies in $\mathbb{R}^{n+2}$, $n\ge 2$, whose extreme points lie in at most $2^n+1$ such planes. The sections of the body by these planes can be arbitrary. In $\mathbb{R}^3$ we prove that a convex body whose extreme points lie in at most three parallel planes needs eight directions only if it is a parallelepiped. The proofs are elementary. The conjecture remains open in general.

## Contents

- `paper/simultaneous_illumination_parallel_planes_v1.pdf`: the paper (v1, 47 pages).
- `paper/simultaneous_illumination_parallel_planes_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982237** (`2026-12-30 01:50:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
