# Scope of the matrix bound in v1.05

The comparison isolates the algebraic deduction from (5.4) to (5.5).
The input includes a nonzero rational solution spanning the full solution
space, a positive rational multiplier and a specified nonzero entry of Q.
No assumption of nonsingularity is needed for the two numerical bounds.

The proof uses the signed entry of Q in the rescaling step. Its absolute
value controls the matrix entries and its square controls the multiplier.
The paper uses the absolute value for the scaling itself.

The [proof guide](WHAT_TO_READ.md) explains the construction and its limits.
The [claim map](CLAIM_MAP.tsv) lists the remaining library results and
separates them from the geometric claims outside the proofs.
