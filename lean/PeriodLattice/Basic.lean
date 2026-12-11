/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.FieldTheory.Relrank
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
abbrev Pair (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def skew {r : ℕ} (a b : Fin r) : Mat r := single a b 1 - single b a 1
def gen {r : ℕ} (Q : Mat r) (a b : Fin r) := skew a b * Q
def twist {r : ℕ} (Q A B : Mat r) := A*Q*B - B*Q*A
def str {r : ℕ} (Q : Mat r) (i : Pair r) : Matrix (Pair r) (Pair r) ℤ :=
  fun k j => twist Q (skew i.val.1 i.val.2) (skew j.val.1 j.val.2) k.val.1 k.val.2
def normQ {r : ℕ} (Q : Mat r) := Finset.univ.sup (fun ij : Fin r × Fin r => (Q ij.1 ij.2).natAbs)
def hyp : Mat 2 := !![0,1;1,0]
def negE : Mat 8 :=
  !![-2,1,0,0,0,0,0,0; 1,-2,1,0,0,0,0,0; 0,1,-2,1,0,0,0,1; 0,0,1,-2,1,0,0,0;
     0,0,0,1,-2,1,0,0; 0,0,0,0,1,-2,1,0; 0,0,0,0,0,1,-2,0; 0,0,1,0,0,0,0,-2]
def orthSum {a b : ℕ} (A : Mat a) (B : Mat b) : Mat (a+b) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
def common : Mat 20 := orthSum (orthSum hyp hyp) (orthSum negE negE)
def polarized (d : ℕ) : Mat 21 := orthSum common (!![-(2*(d:ℤ))] : Mat 1)
def cubic : Mat 22 := orthSum common (!![-2,1;1,-2] : Mat 2)

/-- A transcendence basis with a positive, bounded residual field degree. -/
def fgDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ), AlgebraicIndependent ℚ t ∧
    adjoin ℚ (Set.range t) ≤ K ∧ 0 < (adjoin ℚ (Set.range t)).relfinrank K ∧
    (adjoin ℚ (Set.range t)).relfinrank K ≤ D

theorem norm_bound {r : ℕ} (Q : Mat r) (a b : Fin r) : (Q a b).natAbs ≤ normQ Q :=
  Finset.le_sup (f := fun ij : Fin r × Fin r => (Q ij.1 ij.2).natAbs) (Finset.mem_univ (a,b))

theorem card_pairs (r : ℕ) : Fintype.card (Pair r) = r.choose 2 := by
  classical
  rw [Fintype.card_subtype]
  simpa [Finset.univ_product_univ] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin r))))

@[simp] theorem skew_transpose {r : ℕ} (a b : Fin r) : (skew a b)ᵀ = -skew a b := by
  simp [skew, transpose_sub, Matrix.transpose_single, neg_sub]

theorem twist_skew {r : ℕ} (Q A B : Mat r) (hQ : Q.IsSymm) (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    (twist Q A B)ᵀ = -twist Q A B := by
  simp [twist, transpose_sub, transpose_mul, hQ.eq, hA, hB, Matrix.mul_assoc, neg_sub]

theorem upper_entry {r : ℕ} (u : Pair r → ℤ) (i : Pair r) :
    (∑ j, u j • skew j.val.1 j.val.2) i.val.1 i.val.2 = u i := by
  classical
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · have hi := i.property
    simp [skew, Matrix.single_apply, hi.ne, hi.ne', Matrix.smul_apply]
  · intro j _ hj
    have e₁ : ¬(j.val.1 = i.val.1 ∧ j.val.2 = i.val.2) :=
      fun h => hj (Subtype.ext (Prod.ext h.1 h.2))
    have e₂ : ¬(j.val.2 = i.val.1 ∧ j.val.1 = i.val.2) := by
      rintro ⟨ha,hb⟩
      exact (not_lt_of_gt i.property) (by simpa only [ha,hb] using j.property)
    simp [skew, Matrix.single_apply, e₁, e₂, Matrix.smul_apply]
  · simp

theorem skew_reconstruction {r : ℕ} (M : Mat r) (hM : Mᵀ = -M) :
    M = ∑ j : Pair r, M j.val.1 j.val.2 • skew j.val.1 j.val.2 := by
  let S := ∑ j : Pair r, M j.val.1 j.val.2 • skew j.val.1 j.val.2
  have hs : Sᵀ = -S := by
    simp only [S, transpose_sum, transpose_smul, skew_transpose, smul_neg, Finset.sum_neg_distrib]
  have up (a b : Fin r) (h : a < b) : S a b = M a b := upper_entry _ ⟨(a,b),h⟩
  ext a b
  have e := congrFun (congrFun hM a) b
  have d := congrFun (congrFun hs a) b
  change M b a = -M a b at e
  change S b a = -S a b at d
  change M a b = S a b
  rcases lt_trichotomy a b with h|h|h
  · exact (up _ _ h).symm
  · subst b; omega
  · have := up _ _ h; omega

end PeriodLattice
