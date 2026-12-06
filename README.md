# Finite-region affine jamming in four dimensions

There exists a fixed packing of identical unit-diameter spheres in four-dimensional Euclidean space that is saturated and strictly jammed under a finite-region affine exterior test, and whose spatial sphere-count variance is at least `c R⁷` for all sufficiently large radii, for some `c > 0`. The theorem concerns the finite-region convention specified below. Its relationship to the infinite-system boundary wording of Torquato–Stillinger (2003) remains open.

This repository builds directly on [Quinn Halstead's 4D T/O Lean 4 formalization](https://github.com/QuinnHalstead/torquato-stillinger-2003-lean4/tree/07c4a36fdb4fcfc13527dd6cb983ed79999d855e) (Apache-2.0, commit `07c4a36`), which supplied the four-dimensional T/O stacking construction and initial Lean development, and follows the finite-region affine exterior convention stated by Dehao Lin in his three-dimensional work (v2.0.0; see [provenance](NOTICE.md)). Building on that baseline, this repository formalizes a single fixed bi-infinite T/O witness, nonlinear finite-region local isolation, and actual closed-ball spatial sphere-count variance.

**Start with [the definition and main theorem](FiniteAffineJamming.lean).** The public declaration is `FiniteAffineJamming.exists_strictlyJammed_saturated_nonhyperuniform`. The existence proof is nonconstructive. All conclusions refer to the same bi-infinite T/O stacking word.

**Cite v1.0.0:** StevenQinDev (2026), *Finite-region affine jamming in four dimensions*. Zenodo. [10.5281/zenodo.24885400](https://doi.org/10.5281/zenodo.24885400).

## The boundary convention

Fix any finite set of sphere labels. All centers outside it follow one affine deformation, and each selected center can also move independently. Subtract the common translation. The remaining parameters are a matrix `A` and the displacements of the selected centers relative to the affine image. Nonoverlap is tested on every distinct pair of centers.

In a neighborhood of the reference configuration, nonoverlap and `|det A| ≤ 1` imply that `A` is a proper orthogonal matrix and every relative displacement vanishes. The neighborhood can depend on the selected set. This states local isolation modulo Euclidean motions in the finite-region sense described in the "Conventions" section of Lin's v2 companion paper (see [provenance](NOTICE.md)).

Nonoverlap and saturation both use the standard Euclidean distance on four-dimensional space: the saturation bound gives a covering radius squared of at most `21/32`, strictly below the unit exclusion distance squared. The root lemmas [`basisLabel_bijective`](FiniteAffineJamming.lean), [`centerByBasis_eq_sphereCenter`](FiniteAffineJamming.lean), and [`vec4Coordinates_eq_toEuclidean4`](FiniteAffineJamming.lean) align the labelings and rigidity coordinates with `toEuclidean4`, and the squared-distance identity is [`toEuclidean4_dist_sq`](FiniteAffineJamming/DiscreteWindow.lean).

## What is counted

For each fixed radius `R`, count actual sphere centers in the closed ball of radius `R` around each window center. Average over window centers in the closed ball of radius `T` about the origin, subtract the mean for that same averaging ball, and take the spatial variance. As `T → ∞` this variance converges to `V(R)` with `c R⁷ ≤ V(R)` for all `R ≥ R₀` (some `c > 0`, `R₀ ≥ 4`), which implies `V(R)/R⁴ → ∞`.

Key entry points across the 26 Lean modules:

| Part of the proof | Entry points |
| --- | --- |
| Four-dimensional stack geometry and saturation | [Geometry](FiniteAffineJamming/Geometry.lean), [Saturation](FiniteAffineJamming/Saturation.lean) |
| Contact stresses and supercell rigidity | [Rigidity](FiniteAffineJamming/Rigidity.lean), [SupercellJamming](FiniteAffineJamming/SupercellJamming.lean) |
| Nonlinear isolation for an arbitrary finite region | [NonlinearSupercell](FiniteAffineJamming/NonlinearSupercell.lean), [FiniteRearrangement](FiniteAffineJamming/FiniteRearrangement.lean) |
| Exact counts and bilateral word frequencies | [DiscreteWindow](FiniteAffineJamming/DiscreteWindow.lean), [SlabFrequencies](FiniteAffineJamming/SlabFrequencies.lean) |
| Spatial averaging and the ball-window variance bound | [VerticalAveraging](FiniteAffineJamming/VerticalAveraging.lean), [ObservationBall](FiniteAffineJamming/ObservationBall.lean) |

## Reproduce

Lean 4.36.0 includes `leanexport` and `nanoda_bin`. With elan and Git available, run from the repository root:

```sh
lake exe cache get
lake build --wfail FiniteAffineJamming
lake env leanexport FiniteAffineJamming -- FiniteAffineJamming.exists_strictlyJammed_saturated_nonhyperuniform > .lake/theorem.ndjson
lake env nanoda_bin nanoda.json
```

Lean 4.36.0 and mathlib v4.36.0 are pinned, together with all transitive dependency revisions. The root module asks Lean for the transitive axioms of the public theorem and checks for precisely `propext`, `Classical.choice`, and `Quot.sound`. CI treats build warnings as failures, audits library declarations against the axiom allowlist, and exports `FiniteAffineJamming.exists_strictlyJammed_saturated_nonhyperuniform` and checks the proof with Nanoda, an independent Lean kernel implementation, allowing only those three axioms to be used.

The [v1.0.0 verification log](https://github.com/StevenQinDev/finite-affine-jamming-lean/actions/runs/47606025521) records the build, axiom audit, and Nanoda check for the archived release.

## Attribution

Quinn Halstead's upstream release supplied the four-dimensional T/O construction and initial Lean development. This repository packages StevenQinDev's extensions for the fixed witness, finite-region rigidity, and spatial variance. Dehao Lin independently gave three-dimensional constructions and specified the finite-region affine convention in v2. The result here concerns the four-dimensional Halstead stack. See [provenance and primary references](NOTICE.md).
