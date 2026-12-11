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

theorem norm_bound {r : ℕ} (Q : Mat r) (a b : Fin r) : (Q a b).natAbs ≤ normQ Q :=
  Finset.le_sup (f := fun ij : Fin r × Fin r => (Q ij.1 ij.2).natAbs) (Finset.mem_univ (a,b))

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

#print axioms PeriodLattice.bounded_similitude
