/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Basic

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
theorem image_index {n : ℕ} (A : Mat n) (ha : A.det ≠ 0) :
    A.mulVecLin.range.toAddSubgroup.index = A.det.natAbs := by
  let b := Pi.basisFun ℤ (Fin n)
  let e := LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero ha)
  rw [AddSubgroup.index_eq_natAbs_det b _ (b.map e), Module.Basis.det_apply]
  congr 2
  ext i j
  change b.repr (A *ᵥ (b j)) i = A i j
  simp [b, Pi.basisFun_repr, Pi.basisFun_apply]

theorem orthogonal_discriminant {a b : ℕ} (A : Mat a) (B X : Matrix (Fin a) (Fin b) ℤ)
    (C Y : Mat b) (hs : A.IsSymm) (ha : A.det ≠ 0) (hy : Y.det ≠ 0)
    (orth : A*X + B*Y = 0)
    (full : Y.mulVecLin.range.toAddSubgroup = A.mulVecLin.range.toAddSubgroup.comap B.mulVecLin.toAddMonoidHom) :
    let Q := fromBlocks A B Bᵀ C
    let U := fromRows X Y
    Y.det.natAbs ∣ A.det.natAbs ∧ (Uᵀ*Q*U).det.natAbs ≤ Q.det.natAbs*A.det.natAbs := by
  dsimp only
  have div : Y.det.natAbs ∣ A.det.natAbs := by
    rw [← image_index Y hy, ← image_index A ha, full, AddSubgroup.index_comap]
    exact AddSubgroup.relIndex_dvd_index_of_normal _ _
  refine ⟨div,?_⟩
  let Q := fromBlocks A B Bᵀ C
  let U := fromRows X Y
  let P := fromBlocks (1 : Mat a) X (0 : Matrix (Fin b) (Fin a) ℤ) Y
  let H := Bᵀ*X+C*Y
  have qp : Q*P = fromBlocks A 0 Bᵀ H := by simp [Q,P,H,fromBlocks_multiply,orth]
  have de := congrArg Matrix.det qp
  simp only [Matrix.det_mul, P, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_zero₁₂] at de
  have gram : Uᵀ*Q*U = Yᵀ*H := by
    rw [Matrix.mul_assoc]
    simp [U,Q,H,fromBlocks_mul_fromRows,transpose_fromRows,fromCols_mul_fromRows,orth]
  have dd : A.det*(Uᵀ*Q*U).det = Q.det*Y.det^2 := by
    rw [gram, det_mul, det_transpose]
    linear_combination (norm := ring) -Y.det * de
  have nd := congrArg Int.natAbs dd
  simp only [Int.natAbs_mul, Int.natAbs_pow] at nd
  have hn := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hle := Nat.le_of_dvd hn div
  exact Nat.le_of_mul_le_mul_left (by
    calc
      _ = _ := nd
      _ ≤ Q.det.natAbs*A.det.natAbs^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
      _ = _ := by ring) hn


end PeriodLattice

