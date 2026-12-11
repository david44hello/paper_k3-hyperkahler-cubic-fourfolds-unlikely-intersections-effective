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
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def normQ {r : ℕ} (Q : Mat r) := Finset.univ.sup (fun ij : Fin r × Fin r => (Q ij.1 ij.2).natAbs)

/-- Assume the full rational intertwiner space is spanned by a nonzero solution v
with positive multiplier. Then a nonzero rational multiple of v is integral and satisfies
the similitude equation with a positive integer multiplier, with bounds on both. -/
theorem bounded_similitude {r q : ℕ} (hr : 0 < r) (Q : Mat r) (i j : Fin r) (hij : Q i j ≠ 0)
    (X Y : Fin q → Mat r) (B : ℕ) (hX : ∀ a i j, (X a i j).natAbs ≤ B)
    (hY : ∀ a i j, (Y a i j).natAbs ≤ B) (v : Matrix (Fin r) (Fin r) ℚ) (hv : v ≠ 0)
    (lam : ℚ) (hlam : 0 < lam) (sim : vᵀ * Q.map (Int.cast : ℤ → ℚ) * v = lam • Q.map (Int.cast : ℤ → ℚ))
    (sol : ∀ a, v*(X a).map (Int.cast : ℤ → ℚ) = (Y a).map (Int.cast : ℤ → ℚ)*v)
    (line : ∀ z : Matrix (Fin r) (Fin r) ℚ,
      (∀ a, z*(X a).map (Int.cast : ℤ → ℚ) = (Y a).map (Int.cast : ℤ → ℚ)*z) →
      ∃ t : ℚ, z = t • v) :
    let H : ℝ := (Real.sqrt ((r^2-1:ℕ):ℝ)*(2*B))^(r^2-1)
    ∃ (G : Mat r) (t : ℚ) (m : ℤ), t ≠ 0 ∧ G.map (Int.cast : ℤ → ℚ) = t • v ∧
      0 < m ∧ Gᵀ*Q*G = m • Q ∧ (∀ a b, |(G a b:ℝ)| ≤ normQ Q * H) ∧
      (m:ℝ) ≤ r^2 * (normQ Q : ℝ)^2 * H^2 := by
  sorry

end PeriodLattice
