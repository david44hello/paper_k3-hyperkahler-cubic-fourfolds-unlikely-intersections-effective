/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Basic

@[expose] public section
noncomputable section
namespace PeriodLattice
open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
private abbrev E {r : ℕ} (i : Pair r) := skew i.val.1 i.val.2
theorem twist_formula {r : ℕ} (Q : Mat r) (hs : Q.IsSymm) (a b c d : Fin r) :
    twist Q (skew a b) (skew c d) = Q b c • skew a d - Q b d • skew a c -
      Q a c • skew b d + Q a d • skew b c := by
  simp only [twist, skew, sub_mul, mul_sub, single_mul_mul_single, one_mul, mul_one, smul_sub,
    Matrix.smul_single, zsmul_eq_mul]
  rw [hs.apply c b, hs.apply d b, hs.apply c a, hs.apply d a]
  simp only [Int.cast_id]
  abel

private theorem expansion {r : ℕ} (Q : Mat r) (hs : Q.IsSymm) (p q : Pair r) :
    twist Q (E p) (E q) = ∑ i, str Q p i q • E i :=
  skew_reconstruction _ (twist_skew Q _ _ hs (skew_transpose _ _) (skew_transpose _ _))

theorem orthogonal_bracket {r : ℕ} (Q : Mat r) (hQ : Q.IsSymm) (p q : Pair r) :
    let a := p.val.1; let b := p.val.2; let c := q.val.1; let d := q.val.2
    let Z := gen Q a b * gen Q c d - gen Q c d * gen Q a b
    Z = Q b c • gen Q a d - Q b d • gen Q a c - Q a c • gen Q b d + Q a d • gen Q b c ∧
    Z = ∑ k : Pair r, str Q p k q • gen Q k.val.1 k.val.2 := by
  dsimp only
  have eq : gen Q p.val.1 p.val.2 * gen Q q.val.1 q.val.2 -
      gen Q q.val.1 q.val.2 * gen Q p.val.1 p.val.2 = twist Q (E p) (E q) * Q := by
    simp only [gen, twist, sub_mul, Matrix.mul_assoc, E]
  rw [eq]
  constructor
  · rw [twist_formula Q hQ]
    simp only [gen, sub_mul, add_mul, Matrix.smul_mul]
  · rw [expansion Q hQ, Finset.sum_mul]
    simp only [Matrix.smul_mul, gen, E]

private theorem sandwich {r : ℕ} (Q : Mat r) (p q : Pair r) (x y : Fin r) :
    (E p * Q * E q) x y =
      if x = p.val.1 then
        (if y = q.val.2 then Q p.val.2 q.val.1 else if y = q.val.1 then -Q p.val.2 q.val.2 else 0)
      else if x = p.val.2 then
        (if y = q.val.2 then -Q p.val.1 q.val.1 else if y = q.val.1 then Q p.val.1 q.val.2 else 0)
      else 0 := by
  have hp := p.property.ne
  have hq := q.property.ne
  simp only [E, skew, sub_mul, mul_sub, Matrix.single_mul_mul_single, one_mul, mul_one,
    Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> grind

private theorem sandwich_bound {r : ℕ} (Q : Mat r) (p q : Pair r) (x y : Fin r) :
    ((E p * Q * E q) x y).natAbs ≤ normQ Q := by
  rw [sandwich]; split_ifs <;> simp [norm_bound]

private theorem struct_bound {r : ℕ} (Q : Mat r) (p q k : Pair r) : (str Q p k q).natAbs ≤ normQ Q := by
  by_cases same : p=q
  · subst q; simp [str, twist]
  have support (p q : Pair r) (h : (E p*Q*E q) k.val.1 k.val.2 ≠ 0) :
      (k.val.1 = p.val.1 ∨ k.val.1 = p.val.2) ∧ (k.val.2 = q.val.1 ∨ k.val.2 = q.val.2) := by
    rw [sandwich] at h; split_ifs at h <;> grind
  have hz : (E p*Q*E q) k.val.1 k.val.2 = 0 ∨ (E q*Q*E p) k.val.1 k.val.2 = 0 := by
    by_contra! h
    obtain ⟨h1,h2⟩ := support _ _ h.1
    obtain ⟨h3,h4⟩ := support _ _ h.2
    apply same
    apply Subtype.ext
    apply Prod.ext <;> have hp := p.property <;> have hq := q.property <;> have hk := k.property <;> grind
  change ((E p*Q*E q) k.val.1 k.val.2 - (E q*Q*E p) k.val.1 k.val.2).natAbs ≤ _
  rcases hz with h|h <;> simp [h,sandwich_bound]

private theorem right_sum {r : ℕ} (Q A : Mat r) (u : Pair r → ℤ) :
    twist Q A (∑ k, u k • E k) = ∑ k, u k • twist Q A (E k) := by
  simp only [twist, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub, Finset.sum_sub_distrib]

private theorem left_sum {r : ℕ} (Q A : Mat r) (u : Pair r → ℤ) :
    twist Q (∑ k, u k • E k) A = ∑ k, u k • twist Q (E k) A := by
  simp only [twist, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_sub, Finset.sum_sub_distrib]

theorem small_lie_lattice {r : ℕ} (Q : Mat r) (hQ : Q.IsSymm) :
    Fintype.card (Pair r) = r.choose 2 ∧
    (∀ i k j, str Q i k j = -str Q j k i) ∧
    (∀ i j, str Q i * str Q j - str Q j * str Q i = ∑ k, str Q i k j • str Q k) ∧
    ∀ i j k, (str Q i j k).natAbs ≤ normQ Q := by
  refine ⟨card_pairs r,?_,?_,fun i j k => struct_bound Q i k j⟩
  · intro i k j; simp [str, twist, Matrix.sub_apply]
  · intro i j
    ext k l
    have jac : twist Q (E i) (twist Q (E j) (E l)) - twist Q (E j) (twist Q (E i) (E l)) =
        twist Q (twist Q (E i) (E j)) (E l) := by
      simp only [twist, mul_sub, sub_mul, Matrix.mul_assoc]; abel
    rw [expansion Q hQ j l, expansion Q hQ i l, expansion Q hQ i j, right_sum, right_sum, left_sum] at jac
    have e := congrFun (congrFun jac k.val.1) k.val.2
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
    simp only [Matrix.mul_apply,str,E, mul_comm] at e ⊢
    exact e


end PeriodLattice

