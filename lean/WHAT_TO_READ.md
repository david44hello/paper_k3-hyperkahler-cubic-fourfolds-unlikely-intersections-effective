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
line, multiplier and entry bound as hypotheses. The construction proves
the polynomial bounds on G and m. It does not reconstruct a Hodge orbit.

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
