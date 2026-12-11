/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Bracket

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix
open scoped Matrix BigOperators

/-- Right multiplication by a nonsingular Gram matrix preserves the integral independence of skew units. -/
theorem generator_independence {r : ℕ} (Q : Mat r) (hq : Q.det ≠ 0) :
    LinearIndependent ℤ (fun p : Pair r => gen Q p.val.1 p.val.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro u hu k
  let S := ∑ p : Pair r, u p • skew p.val.1 p.val.2
  have prod : S*Q = 0 := by simpa only [S,Finset.sum_mul,Matrix.smul_mul,gen] using hu
  have zero := congrArg (fun z : Mat r => z*Q.adjugate) prod
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, zero_mul] at zero
  have e := congrFun (congrFun zero k.val.1) k.val.2
  change Q.det * S k.val.1 k.val.2 = 0 at e
  rw [show S k.val.1 k.val.2 = u k from upper_entry _ _] at e
  exact (mul_eq_zero.mp e).resolve_left hq

/-- An integral isometry acts on the ordered-pair basis by its two-by-two minors. -/
theorem exterior_square_action {r : ℕ} (Q : Mat r) (γ : GL (Fin r) ℤ) (hg : γ.valᵀ*Q*γ.val = Q)
    (a b : Fin r) :
    γ.val*gen Q a b*γ.inv = ∑ p : Pair r,
      (γ.val p.val.1 a * γ.val p.val.2 b - γ.val p.val.1 b * γ.val p.val.2 a) •
        gen Q p.val.1 p.val.2 := by
  let S := γ.val*skew a b*γ.valᵀ
  have hs : Sᵀ = -S := by simp [S,transpose_mul,Matrix.mul_assoc]
  have eq : Q*γ.inv = γ.valᵀ*Q := by
    simpa only [Matrix.mul_assoc,γ.val_inv,Matrix.mul_one] using
      (congrArg (fun M : Mat r => M*γ.inv) hg).symm
  have slice (i j) : S i j = γ.val i a * γ.val j b - γ.val i b * γ.val j a := by
    simp [S,skew, mul_sub, sub_mul, Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, Finset.sum_ite_irrel]
  calc
    _ = S*Q := by simp only [gen,S,Matrix.mul_assoc,eq]
    _ = _ := by conv_lhs => rw [skew_reconstruction S hs]
                simp only [Finset.sum_mul,Matrix.smul_mul,slice,gen]

end PeriodLattice
