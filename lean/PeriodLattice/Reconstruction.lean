/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Basic

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
private theorem abs_cast_bound {x : ℤ} {n : ℕ} : |x| ≤ (n:ℤ) ↔ x.natAbs ≤ n := by
  rw [← Int.natCast_natAbs, Int.ofNat_le]

theorem hadamard {n : ℕ} (M : Mat n) (B : ℕ) (hb : ∀ i j, (M i j).natAbs ≤ B) :
    |(M.det : ℝ)| ≤ (Real.sqrt n * B)^n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v (i : Fin n) : E := WithLp.toLp 2 (fun j => (M j i : ℝ))
  let o := b.toBasis.orientation
  letI : Fact (Module.finrank ℝ E = n) := ⟨by simp [E]⟩
  have hdet : b.toBasis.det v = (M.det : ℝ) := by
    rw [Module.Basis.det_apply, Int.cast_det]
    rfl
  have geom := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b, hdet] at geom
  have bound (i : Fin n) : ‖v i‖ ≤ Real.sqrt n * B := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _ : Fin n, (B : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro j _
        have he : |(M j i : ℝ)| ≤ B := by exact_mod_cast (abs_cast_bound.mpr (hb j i))
        simpa [v] using pow_le_pow_left₀ (abs_nonneg _) he 2
      _ = _ := by simp
  exact geom.trans (by simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (v i)) (fun i _ => bound i))

theorem bounded_kernel_vector {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) ℤ) (B : ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ B) (rank : ∃ j : Fin (n+1), (A.submatrix id j.succAbove).det ≠ 0) :
    ∃ w : Fin (n+1) → ℤ, w ≠ 0 ∧ A *ᵥ w = 0 ∧
      ∀ j, |(w j : ℝ)| ≤ (Real.sqrt n * B)^n := by
  classical
  let M : Mat (n+1) := Matrix.of (Fin.cons (0 : Fin (n+1) → ℤ) A)
  let w (j : Fin (n+1)) := M.adjugate j 0
  have row0 : ∀ j, M 0 j = 0 := fun _ => rfl
  have det0 := Matrix.det_eq_zero_of_row_eq_zero 0 row0
  have formula (j : Fin (n+1)) : w j = (-1:ℤ)^j.val * (A.submatrix id j.succAbove).det := by
    dsimp [w]
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, zero_add, Fin.succAbove_zero]
    rfl
  obtain ⟨j,hj⟩ := rank
  refine ⟨w,?_,?_,?_⟩
  · intro e
    have nz : w j ≠ 0 := by rw [formula]; exact mul_ne_zero (pow_ne_zero _ (by decide)) hj
    exact nz (congrFun e j)
  · funext i
    have e := congrFun (congrFun (Matrix.mul_adjugate M) i.succ) 0
    rw [det0,zero_smul] at e
    exact e
  · intro k
    rw [formula, Int.cast_mul, abs_mul]
    simpa using hadamard (A.submatrix id k.succAbove) B (fun i j => h i _)

theorem integral_multiplier {r : ℕ} (Q g : Mat r) (lam : ℚ)
    (hs : (gᵀ * Q * g).map (Int.cast : ℤ → ℚ) = lam • Q.map (Int.cast : ℤ → ℚ))
    (i j : Fin r) (hn : Q i j ≠ 0) (hpos : 0 < lam) (G : ℕ) (hg : ∀ u v, (g u v).natAbs ≤ G) :
    ∃ m : ℤ, 0 < m ∧ (m : ℚ) = (Q i j : ℚ)^2 * lam ∧
      m.natAbs ≤ r^2*(normQ Q)^2*G^2 ∧
      ((Q i j • g)ᵀ * Q * (Q i j • g)) = m • Q := by
  let H := gᵀ*Q*g
  let m := Q i j * H i j
  have entry (a b : Fin r) : (H a b : ℚ) = lam*(Q a b : ℚ) := congrFun (congrFun hs a) b
  have hm : (m:ℚ) = (Q i j:ℚ)^2*lam := by dsimp [m]; push_cast; rw [entry]; ring
  have mx : 0 < m := by
    have := mul_pos (sq_pos_of_ne_zero (by exact_mod_cast hn : (Q i j:ℚ) ≠ 0)) hpos
    exact_mod_cast (hm ▸ this : 0 < (m:ℚ))
  have row (a b : Fin r) : ((gᵀ*Q) a b).natAbs ≤ r*G*normQ Q := by
    rw [Matrix.mul_apply]
    have bound := Finset.abs_sum_le_sum_abs (fun k : Fin r => gᵀ a k*Q k b) Finset.univ
    have each (k : Fin r) : |gᵀ a k*Q k b| ≤ (G:ℤ)*normQ Q := by
      rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast Nat.mul_le_mul (hg k a) (norm_bound Q k b)
    have total := bound.trans (Finset.sum_le_sum (s := Finset.univ) (fun k _ => each k))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    apply abs_cast_bound.mp
    push_cast
    simpa [mul_assoc] using total
  have boundH : (H i j).natAbs ≤ r*(r*G*normQ Q)*G := by
    dsimp [H]; rw [Matrix.mul_apply]
    have bound := Finset.abs_sum_le_sum_abs (fun k : Fin r => (gᵀ*Q) i k*g k j) Finset.univ
    have each (k : Fin r) : |(gᵀ*Q) i k*g k j| ≤ (r*G*normQ Q:ℕ)*(G:ℤ) := by
      rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast Nat.mul_le_mul (row i k) (hg k j)
    have total := bound.trans (Finset.sum_le_sum (s := Finset.univ) (fun k _ => each k))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    apply abs_cast_bound.mp
    push_cast
    simpa [mul_assoc] using total
  refine ⟨m,mx,hm,?_,?_⟩
  · dsimp [m]; rw [Int.natAbs_mul]
    calc
      _ ≤ _ := Nat.mul_le_mul (norm_bound Q i j) boundH
      _ = _ := by ring
  · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    ext a b
    change Q i j * (Q i j * H a b) = m*Q a b
    apply (Int.cast_injective (α := ℚ))
    push_cast
    rw [entry, hm]; ring


end PeriodLattice

