/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Reconstruction
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix
open scoped Matrix BigOperators

/-- Extract a bounded integral generator of a rational kernel line from any finite system of integer equations. -/
theorem bounded_kernel_line {ι : Type*} [Fintype ι] {n : ℕ} (A : Matrix ι (Fin (n+1)) ℤ) (B : ℕ)
    (hb : ∀ i j, (A i j).natAbs ≤ B) (v : Fin (n+1) → ℚ) (hv : v ≠ 0)
    (hz : A.map (Int.cast : ℤ → ℚ) *ᵥ v = 0)
    (line : ∀ y, A.map (Int.cast : ℤ → ℚ) *ᵥ y = 0 → ∃ t : ℚ, y = t • v) :
    ∃ (w : Fin (n+1) → ℤ) (t : ℚ), t ≠ 0 ∧ (∀ j, (w j : ℚ) = t*v j) ∧
      ∀ j, |(w j : ℝ)| ≤ (Real.sqrt n*B)^n := by
  classical
  let R := A.map (Int.cast : ℤ → ℚ)
  have ker : R.mulVecLin.ker = Submodule.span ℚ {v} := by
    apply le_antisymm
    · intro y hy
      obtain ⟨t,rfl⟩ := line y hy
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · apply Submodule.span_le.mpr
      simpa using hz
  have dimension : R.rank = n := by
    have he := R.mulVecLin.finrank_range_add_finrank_ker
    rw [ker, finrank_span_singleton hv, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
    change Module.finrank ℚ R.mulVecLin.range = n
    omega
  obtain ⟨κ,a,inj,span,li⟩ := exists_linearIndependent' ℚ R.row
  letI := Fintype.ofInjective a inj
  have card : Fintype.card κ = n := by
    rw [← finrank_span_eq_card li,span,← R.rank_eq_finrank_span_row,dimension]
  let e : Fin n ≃ κ := Fintype.equivOfCardEq (by simpa using card.symm)
  let S := A.submatrix (a ∘ e) id
  have allRows (y : Fin (n+1) → ℚ) (h : S.map (Int.cast : ℤ → ℚ) *ᵥ y = 0) : R *ᵥ y = 0 := by
    funext i
    have mem : R.row i ∈ Submodule.span ℚ (Set.range (R.row ∘ a)) := by
      rw [span]; exact Submodule.subset_span ⟨i,rfl⟩
    change R.row i ⬝ᵥ y = 0
    suffices general : ∀ u ∈ Submodule.span ℚ (Set.range (R.row ∘ a)), u ⬝ᵥ y = 0 from general _ mem
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨k,rfl⟩ := hu; obtain ⟨j,rfl⟩ := e.surjective k; exact congrFun h j
    | zero => simp
    | add u w _ _ hu hw => simp [add_dotProduct,hu,hw]
    | smul t w _ hw => simp [smul_dotProduct,hw]
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by simpa [funext_iff] using hv
  let M : Mat (n+1) := Matrix.of (Fin.cons (Pi.single j 1) S)
  have nonsing : (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (M.map (Int.cast : ℤ → ℚ)).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    change M.map (Int.cast : ℤ → ℚ) *ᵥ y = 0 at hy
    have htail : S.map (Int.cast : ℤ → ℚ) *ᵥ y = 0 := funext (fun i => congrFun hy i.succ)
    obtain ⟨t,eq⟩ := line y (allRows y htail)
    have h0 := congrFun hy 0
    change (∑ z, ((((Pi.single j 1 : Fin (n+1) → ℤ) z : ℤ) : ℚ) * y z)) = 0 at h0
    simp [Pi.single_apply] at h0
    rw [eq] at h0 ⊢
    have ht : t = 0 := (mul_eq_zero.mp h0).resolve_right hj
    simp [ht]
  have detM : M.det ≠ 0 := by
    intro h; apply nonsing; rw [← Int.cast_det,h,Int.cast_zero]
  let w : Fin (n+1) → ℤ := fun k => M.adjugate k 0
  have weq (k : Fin (n+1)) : M k ⬝ᵥ w = (M.det • (1 : Mat (n+1))) k 0 :=
    congrFun (congrFun (Matrix.mul_adjugate M) k) 0
  have wj : w j = M.det := by
    have he := weq 0
    change Pi.single j (1:ℤ) ⬝ᵥ w = _ at he
    simpa [dotProduct, Pi.single_apply, Matrix.one_apply] using he
  let wq : Fin (n+1) → ℚ := fun k => (w k : ℚ)
  have hw : S.map (Int.cast : ℤ → ℚ) *ᵥ wq = 0 := by
    funext i
    have he := weq i.succ
    change (∑ z, S i z*w z) = _ at he
    have hi : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp only [Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero] at he
    change ∑ z, (S i z : ℚ)*(w z : ℚ) = 0
    exact_mod_cast he
  obtain ⟨t,ht⟩ := line wq (allRows wq hw)
  refine ⟨w,t,?_,fun k => congrFun ht k,?_⟩
  · intro z; have he := congrFun ht j
    change (w j : ℚ) = t*v j at he
    rw [z,zero_mul,wj] at he
    exact detM (by exact_mod_cast he)
  · intro k
    have eq : w k = (-1:ℤ)^k.val * (S.submatrix id k.succAbove).det := by
      dsimp [w]; rw [adjugate_fin_succ_eq_det_submatrix]; simp only [Fin.val_zero,zero_add,Fin.succAbove_zero]; rfl
    rw [eq, Int.cast_mul, abs_mul]
    simpa using hadamard (S.submatrix id k.succAbove) B (fun i l => hb _ _)
end PeriodLattice
