/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.KernelLine

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix
open scoped Matrix BigOperators

/-- Recovery on a one-dimensional rational space of simultaneous intertwiners, from the original matrix equations. -/
theorem integral_intertwiner {r q : ℕ} (hr : 0 < r) (X Y : Fin q → Mat r) (B : ℕ)
    (hX : ∀ a i j, (X a i j).natAbs ≤ B) (hY : ∀ a i j, (Y a i j).natAbs ≤ B)
    (v : Matrix (Fin r) (Fin r) ℚ) (hv : v ≠ 0)
    (sol : ∀ a, v*(X a).map (Int.cast : ℤ → ℚ) = (Y a).map (Int.cast : ℤ → ℚ)*v)
    (line : ∀ z : Matrix (Fin r) (Fin r) ℚ,
      (∀ a, z*(X a).map (Int.cast : ℤ → ℚ) = (Y a).map (Int.cast : ℤ → ℚ)*z) →
      ∃ t : ℚ, z = t • v) :
    ∃ (g : Mat r) (t : ℚ), t ≠ 0 ∧ g.map (Int.cast : ℤ → ℚ) = t • v ∧
      ∀ i j, |(g i j : ℝ)| ≤ (Real.sqrt ((r^2-1 : ℕ):ℝ) * (2*B))^(r^2-1) := by
  classical
  let n := r^2-1
  let I := Fin r × Fin r
  have card : Fintype.card (Fin (n+1)) = Fintype.card I := by
    simp [I,n,pow_two,Nat.sub_add_cancel (show 1 ≤ r*r by nlinarith)]
  let e : Fin (n+1) ≃ I := Fintype.equivOfCardEq card
  let coeff (a : Fin q) (s k : I) : ℤ :=
    (if k.1=s.1 then X a k.2 s.2 else 0) - (if k.2=s.2 then Y a s.1 k.1 else 0)
  let A : Matrix (Fin q × I) (Fin (n+1)) ℤ := fun s j => coeff s.1 s.2 (e j)
  let pack (z : Matrix (Fin r) (Fin r) ℚ) (j : Fin (n+1)) := z (e j).1 (e j).2
  let unpack (z : Fin (n+1) → ℚ) : Matrix (Fin r) (Fin r) ℚ := fun i j => z (e.symm (i,j))
  have inverse (z : Fin (n+1) → ℚ) : pack (unpack z) = z := by funext k; simp [pack,unpack]
  have eqn (z : Matrix (Fin r) (Fin r) ℚ) (s : Fin q × I) :
      ((A.map (Int.cast : ℤ → ℚ)) *ᵥ pack z) s =
        (z * (X s.1).map (Int.cast : ℤ → ℚ) - (Y s.1).map (Int.cast : ℤ → ℚ) * z) s.2.1 s.2.2 := by
    change ∑ k, (coeff s.1 s.2 (e k) : ℚ) * z (e k).1 (e k).2 = _
    rw [e.sum_comp (fun k => (coeff s.1 s.2 k : ℚ)*z k.1 k.2)]
    simp only [coeff, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
    simp [I, Fintype.sum_prod_type, apply_ite, ite_mul, mul_comm]
  have kernel (z : Matrix (Fin r) (Fin r) ℚ) :
      A.map (Int.cast : ℤ → ℚ) *ᵥ pack z = 0 ↔
        ∀ a, z*(X a).map (Int.cast : ℤ → ℚ) = (Y a).map (Int.cast : ℤ → ℚ)*z := by
    constructor
    · intro he a
      ext i j
      have h := congrFun he (a,(i,j))
      rw [eqn] at h
      exact sub_eq_zero.mp h
    · intro he
      funext s
      rw [eqn,he,sub_self]; rfl
  have bound (s : Fin q × I) (j : Fin (n+1)) : (A s j).natAbs ≤ 2*B := by
    change (coeff s.1 s.2 (e j)).natAbs ≤ 2*B
    unfold coeff
    split_ifs <;> first
      | exact (Int.natAbs_sub_le _ _).trans (by have := hX s.1 (e j).2 s.2.2; have := hY s.1 s.2.1 (e j).1; omega)
      | simp <;> first | omega | nlinarith [hX s.1 (e j).2 s.2.2, hY s.1 s.2.1 (e j).1]
  have nonzero : pack v ≠ 0 := by
    intro h
    apply hv
    ext i j
    simpa [pack] using congrFun h (e.symm (i,j))
  obtain ⟨w,t,ht,eq,hb⟩ := bounded_kernel_line A (2*B) bound (pack v) nonzero ((kernel v).2 sol) (by
    intro y hy
    obtain ⟨t, he⟩ := line (unpack y) ((kernel _).1 (by rwa [inverse]))
    exact ⟨t, by rw [← inverse y, he]; rfl⟩)
  refine ⟨fun i j => w (e.symm (i,j)),t,ht,?_,?_⟩
  · ext i j
    change (w (e.symm (i,j)) : ℚ) = t*v i j
    simpa [pack] using eq (e.symm (i,j))
  · intro i j
    exact_mod_cast hb (e.symm (i,j))

end PeriodLattice
