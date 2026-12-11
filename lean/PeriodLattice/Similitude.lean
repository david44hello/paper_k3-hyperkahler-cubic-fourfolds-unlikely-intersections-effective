/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Intertwiners

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix
open scoped Matrix BigOperators

/-- The integral positive similitude and its two size bounds, reconstructed from a rational intertwiner line. -/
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
  let H : ℝ := (Real.sqrt ((r^2-1:ℕ):ℝ)*(2*B))^(r^2-1)
  have posH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨g,t,ht,gv,hb⟩ := integral_intertwiner hr X Y B hX hY v hv sol line
  have bound (a b : Fin r) : (g a b).natAbs ≤ ⌊H⌋₊ := by
    apply Nat.le_floor
    have h := hb a b
    simpa only [Nat.cast_ofNat, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using h
  have simg : (gᵀ * Q * g).map (Int.cast : ℤ → ℚ) = (t^2*lam) • Q.map (Int.cast : ℤ → ℚ) := by
    change (Int.castRingHom ℚ).mapMatrix (gᵀ*Q*g) = _
    simp only [map_mul]
    change ((g.map (Int.cast : ℤ → ℚ))ᵀ * Q.map (Int.cast : ℤ → ℚ) * g.map (Int.cast : ℤ → ℚ)) = _
    rw [gv,transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, sim, smul_smul, smul_smul]
    congr 1; ring
  obtain ⟨m,hm,_,mb,eq⟩ := integral_multiplier Q g (t^2*lam) simg i j hij
    (mul_pos (sq_pos_of_ne_zero ht) hlam) _ bound
  refine ⟨Q i j • g,(Q i j:ℚ)*t,m,mul_ne_zero (by exact_mod_cast hij) ht,?_,hm,eq,?_,?_⟩
  · ext a b
    change ((Q i j*g a b : ℤ):ℚ) = ((Q i j:ℚ)*t)*v a b
    push_cast
    have he : (g a b:ℚ) = t*v a b := congrFun (congrFun gv a) b
    rw [he]; ring
  · intro a b
    change |((Q i j*g a b:ℤ):ℝ)| ≤ _
    rw [Int.cast_mul,abs_mul]
    apply mul_le_mul _ (hb _ _) (abs_nonneg _) (Nat.cast_nonneg _)
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast norm_bound Q i j
  · have z : (m:ℝ) = (m.natAbs:ℝ) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hm]
    rw [z]
    calc
      _ ≤ (r:ℝ)^2*(normQ Q:ℝ)^2*(⌊H⌋₊:ℝ)^2 := by exact_mod_cast mb
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le posH) _) (by positivity)
end PeriodLattice
