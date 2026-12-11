/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Models
public import PeriodLattice.Action

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix
open scoped Matrix BigOperators

private theorem sum_det {a b : ℕ} (A : Mat a) (B : Mat b) : (orthSum A B).det = A.det*B.det := by
  rw [orthSum, det_reindex_self, det_fromBlocks_zero₂₁]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem e8_unit : IsUnit negE.det := by
  let B : Mat 8 :=
    !![-4,-7,-10,-8,-6,-4,-2,-5; -7,-14,-20,-16,-12,-8,-4,-10;
       -10,-20,-30,-24,-18,-12,-6,-15; -8,-16,-24,-20,-15,-10,-5,-12;
       -6,-12,-18,-15,-12,-8,-4,-9; -4,-8,-12,-10,-8,-6,-3,-6;
       -2,-4,-6,-5,-4,-3,-2,-3; -5,-10,-15,-12,-9,-6,-3,-8]
  have inv : negE*B = 1 := by decide
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by simpa using congrArg Matrix.det inv⟩

/-- The explicit Gram models have absolute discriminants 2d and 3. -/
theorem geometric_discriminants (d : ℕ) : (polarized d).det = -(2*(d:ℤ)) ∧ cubic.det = 3 := by
  have e : negE.det*negE.det = 1 := by
    rcases Int.isUnit_iff.mp e8_unit with h|h <;> rw [h] <;> decide
  have u : hyp.det = -1 := by norm_num [hyp, det_fin_two]
  have h : common.det = 1 := by
    unfold common
    rw [sum_det (orthSum hyp hyp) (orthSum negE negE),sum_det hyp hyp,sum_det negE negE,u,e]
    norm_num
  constructor
  · unfold polarized
    rw [sum_det common (!![-(2*(d:ℤ))] : Mat 1),h,one_mul,det_fin_one]; rfl
  · unfold cubic
    rw [sum_det common (!![-2,1;1,-2] : Mat 2),h,one_mul,det_fin_two]; norm_num

theorem geometric_bases (d : ℕ) (hd : d ≠ 0) :
    LinearIndependent ℤ (fun p : Pair 21 => gen (polarized d) p.val.1 p.val.2) ∧
    LinearIndependent ℤ (fun p : Pair 22 => gen cubic p.val.1 p.val.2) := by
  obtain ⟨a,b⟩ := geometric_discriminants d
  exact ⟨generator_independence _ (by simp [a,hd]), generator_independence _ (by norm_num [b])⟩
end PeriodLattice
