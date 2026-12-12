# A bounded integral representative of an intertwiner line

The only comparison is [PeriodLattice.bounded_similitude](PeriodLattice/Similitude.lean).
It proves the matrix argument in the proof of Theorem 1.3(2c), equations
(5.4)–(5.5), on pages 24–25 of the [paper](https://doi.org/10.5281/zenodo.25084477).

## Inputs

Fix r > 0 and an integral r by r matrix Q with a specified nonzero entry.
Let M be its largest absolute entry. The finite families Xₐ and Yₐ consist
of integral r by r matrices with absolute entries at most a natural number B.
Assume both of the following.

1. All rational solutions of Z Xₐ = Yₐ Z for every a form the line spanned
   by a given nonzero rational matrix v.
2. The same v satisfies vᵀ Q v = λ Q for a positive rational λ.

## Conclusion

Write H = (2B √(r²−1))^(r²−1). There is a nonzero rational t for which
G = tv is integral and there is a positive integer m satisfying

    Gᵀ Q G = m Q,    |Gᵢⱼ| ≤ M H for every entry,    m ≤ r² M² H².

The paper supplies the line and the positive multiplier using geometric
arguments and takes B from the bound rMω₁ before (5.4). Lean takes the
line, multiplier and entry bound as hypotheses. The bounds on the
entries of G and on m are polynomial in B and M at fixed r. The proof does
not reconstruct a Hodge orbit.

## Following the proof

1. [Intertwiners](PeriodLattice/Intertwiners.lean) writes the equations as
   an integer linear system in r² unknowns with coefficients bounded by 2B.
2. [KernelLine](PeriodLattice/KernelLine.lean) chooses independent equations.
   The cofactor construction and the determinant bound in
   [Reconstruction](PeriodLattice/Reconstruction.lean) produce a nonzero
   integral point g on the line with entries bounded by H.
3. For this integral g the scale factor in gᵀQg is rational.
   Multiplying g by the specified entry of Q clears the denominator of
   the new multiplier. Its sign is immaterial because the entry is squared.
   Estimating the double sum in a matrix entry gives the bound on m.

## Why no invertibility conclusion?

Take X = diag(0,1), Y = diag(0,2) and Q = v = diag(1,0). Then λ = 1
works and the solutions of ZX = YZ are exactly the multiples of v.
All are singular. The Lean statement allows this case.

The [claim map](CLAIM_MAP.tsv) lists all 29 library results. The others
include bounds on orthogonal Lie lattices, field degrees and discriminants.
The global Theorems 1.1–1.3 remain outside this formalization.

## Checks

From `lean/`, run `bash scripts/check.sh` for the build and 29 axiom reports.
With Comparator installed, run `lake comparator --config=comparator.json`.
The statement file has a single deliberate placeholder. The standalone
solution reproduces the argument using Mathlib and the three standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

The clean build with Lean 4.35.0 passed with warnings and zero errors.
Separate axiom checks covered the 29 library results and six standalone
theorems. Comparator accepted the single selected theorem in standard,
external NanoDa 0.4.32 and paranoid modes.

Lean replayed 14 library modules and the standalone solution separately.
The parent library module contains no declarations. The library export
covered all 57 requested constants and contained 34,715 records including
dependencies. Its SHA-256 is
`fa3c17ef6af92ddfa7f545f5b5eb00925f3ef8cc722e8d0be8218f18f16620ff`.

All seven export checker runs passed. Lean accepted the export in default
and paranoid modes. lean4lean checked 34,712 declarations. In verified
mode, con-leche and con-ron each accepted 34,715. Bundled NanoDa and
standalone NanoDa 0.4.32 each checked 36,373 declarations with no
typechecking errors and one diagnostic while printing axioms. These
two runs use the same implementation. The counts follow each tool's
convention.
