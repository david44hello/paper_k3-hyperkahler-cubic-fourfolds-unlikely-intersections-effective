/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Basic

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix
open scoped Matrix BigOperators
def pairing {r : ℕ} {R : Type*} [CommRing R] (Q : Matrix (Fin r) (Fin r) R) (x y : Fin r → R) :=
  x ⬝ᵥ (Q *ᵥ y)
def periodVector {r : ℕ} (x y : Fin r → ℝ) (i : Fin r) : ℂ := x i + y i*Complex.I

private theorem pairing_sym {r : ℕ} {R : Type*} [CommRing R] (Q : Matrix (Fin r) (Fin r) R)
    (h : Q.IsSymm) (x y : Fin r → R) : pairing Q x y = pairing Q y x := by
  simpa only [pairing,h.eq] using Matrix.dotProduct_transpose_mulVec Q x y

private theorem complex_pair {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) (x y u v : Fin r → ℝ) :
    pairing (Q.map Complex.ofReal) (periodVector x y) (periodVector u v) =
      ((pairing Q x u - pairing Q y v : ℝ) : ℂ) + ((pairing Q x v + pairing Q y u : ℝ) : ℂ)*Complex.I := by
  simp only [pairing, periodVector, Matrix.dot_mulVec_eq_sum_sum, Matrix.map_apply, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring_nf
  simp [Complex.I_sq]
  <;> ring

/-- Isotropy and positivity of a type-IV period line characterize equal positive lengths and orthogonality. -/
theorem period_line_criterion {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) (hs : Q.IsSymm)
    (x y : Fin r → ℝ) :
    (pairing (Q.map Complex.ofReal) (periodVector x y) (periodVector x y) = 0 ∧
     0 < (pairing (Q.map Complex.ofReal) (periodVector x y) (star (periodVector x y))).re) ↔
    pairing Q x x = pairing Q y y ∧ pairing Q x y = 0 ∧ 0 < pairing Q x x := by
  have conj : star (periodVector x y) = periodVector x (-y) := by
    funext i
    simp [periodVector,Complex.star_def]
  rw [conj,complex_pair,complex_pair, Complex.ext_iff]
  simp [pairing,Matrix.mulVec_neg,dotProduct_neg, ← show y ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ y from pairing_sym Q hs y x]
  constructor <;> rintro h <;> rcases h with ⟨h1,h2⟩ <;> constructor <;> first | constructor <;> linarith | linarith

def rotation {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) (x y z : Fin r → ℝ) :=
  (pairing Q y z / pairing Q x x) • x - (pairing Q x z / pairing Q x x) • y

/-- Rotation on the oriented positive plane, zero on its orthogonal complement, with cubic polynomial. -/
theorem rotation_on_period_line {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) (hs : Q.IsSymm)
    (x y : Fin r → ℝ) (len : pairing Q x x = pairing Q y y)
    (orth : pairing Q x y = 0) (positive : 0 < pairing Q x x) :
    rotation Q x y x = -y ∧ rotation Q x y y = x ∧
    (∀ z, pairing Q x z = 0 → pairing Q y z = 0 → rotation Q x y z = 0) ∧
    ∀ z, rotation Q x y (rotation Q x y (rotation Q x y z)) = -rotation Q x y z := by
  have orth' : pairing Q y x = 0 := (pairing_sym Q hs _ _).trans orth
  have lin (u z w : Fin r → ℝ) (a b : ℝ) :
      pairing Q u (a • z - b • w) = a*pairing Q u z - b*pairing Q u w := by
    simp [pairing,Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,dotProduct_smul]
  refine ⟨by simp [rotation, orth',positive.ne'], by simp [rotation,← len,orth,positive.ne'], ?_, ?_⟩
  · intro z e f; simp [rotation,e,f]
  · intro z
    funext i
    simp only [rotation, lin, orth, orth', ← len, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    field_simp [positive.ne']; ring
end PeriodLattice
