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

public import Mathlib.Data.Nat.Factorization.PrimePow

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



open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem sum_sym {a b : ℕ} {A : Mat a} {B : Mat b} (ha : A.IsSymm) (hb : B.IsSymm) :
    (orthSum A B).IsSymm := (ha.fromBlocks (show (0 : Matrix (Fin a) (Fin b) ℤ)ᵀ = 0 from rfl) hb).reindex _

private theorem sum_norm {a b : ℕ} (A : Mat a) (B : Mat b) :
    normQ (orthSum A B) ≤ max (normQ A) (normQ B) := by
  apply Finset.sup_le
  rintro ⟨i,j⟩ _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [orthSum, Matrix.reindex_apply] <;> first | exact Or.inl (norm_bound _ _ _) | exact Or.inr (norm_bound _ _ _)

private theorem diagonal_structure {r : ℕ} (Q : Mat r) (hs : Q.IsSymm) (a b t : Fin r) (hab : a < b) (hbt : b < t) :
    str Q ⟨(a,t),lt_trans hab hbt⟩ ⟨(a,b),hab⟩ ⟨(b,t),hbt⟩ = -Q t t := by
  unfold str
  dsimp only
  rw [twist_formula Q hs]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp [skew, Matrix.single_apply, Matrix.smul_apply, hab.ne, hab.ne', hbt.ne, hbt.ne',
    (lt_trans hab hbt).ne, (lt_trans hab hbt).ne']

theorem geometric_lattices (d : ℕ) (hd : 0 < d) :
    (polarized d).IsSymm ∧ cubic.IsSymm ∧ normQ (polarized d) = 2*d ∧ normQ cubic = 2 ∧
    (∃ i j k, (str (polarized d) i j k).natAbs = 2*d) ∧
    (∃ i j k, (str cubic i j k).natAbs = 2) ∧
    max (Fintype.card (Pair 21)) (normQ (polarized d)) = max 210 (2*d) ∧
    max (Fintype.card (Pair 22)) (normQ cubic) = 231 := by
  have hU : hyp.IsSymm := by decide
  have hE : negE.IsSymm := by decide
  have hC : common.IsSymm := sum_sym (sum_sym hU hU) (sum_sym hE hE)
  have hP : (polarized d).IsSymm := sum_sym hC (by apply Matrix.IsSymm.ext; intro i j; fin_cases i; fin_cases j; rfl)
  have hc : cubic.IsSymm := sum_sym hC (by decide)
  have ed : (2*(d:ℤ)).natAbs = 2*d := by rw [Int.natAbs_mul]; rfl
  have hu : normQ hyp = 1 := by decide
  have he : normQ negE = 2 := by decide
  have cb : normQ common ≤ 2 := by
    refine (sum_norm _ _).trans (max_le ?_ ?_)
    · simpa [hu] using (sum_norm hyp hyp).trans (show max (normQ hyp) (normQ hyp) ≤ 2 by simp [hu])
    · simpa [he] using sum_norm negE negE
  have ep : polarized d 20 20 = -(2*(d:ℤ)) := rfl
  have ec : cubic 21 21 = -2 := rfl
  have np : normQ (polarized d) = 2*d := by
    apply le_antisymm
    · apply (sum_norm _ _).trans
      apply max_le (by omega)
      apply Finset.sup_le
      rintro ⟨i,j⟩ _; fin_cases i; fin_cases j
      change (-(2*(d:ℤ))).natAbs ≤ 2*d
      simp [ed]
    · simpa [ep,ed] using norm_bound (polarized d) 20 20
  have nc : normQ cubic = 2 := by
    apply le_antisymm
    · exact (sum_norm _ _).trans (max_le cb (by decide))
    · simpa [ec] using norm_bound cubic 21 21
  refine ⟨hP,hc,np,nc,?_,?_,?_,?_⟩
  · refine ⟨⟨(0,20),by decide⟩,⟨(0,1),by decide⟩,⟨(1,20),by decide⟩,?_⟩
    rw [diagonal_structure (polarized d) hP 0 1 20 (by decide) (by decide), ep]
    simp [ed]
  · refine ⟨⟨(0,21),by decide⟩,⟨(0,1),by decide⟩,⟨(1,21),by decide⟩,?_⟩
    rw [diagonal_structure cubic hc 0 1 21 (by decide) (by decide), ec]
    decide
  · rw [card_pairs,np]; rfl
  · rw [card_pairs,nc]; decide



open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
private abbrev Adjacent (R : Type*) [Ring R] := {x : R // x*(x+1) = 0}

private theorem local_count (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    Nat.card (Adjacent (ZMod (p^k))) = 2 := by
  have hm : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
  letI : Fact (1 < p^k) := ⟨hm⟩
  letI : NeZero (p^k) := ⟨by omega⟩
  have options (x : Adjacent (ZMod (p^k))) : x.val = 0 ∨ x.val = -1 := by
    have cast : ((x.val.val * (x.val.val+1) : ℕ) : ZMod (p^k)) = 0 := by
      push_cast; simpa using x.property
    have div := (ZMod.natCast_eq_zero_iff _ _).mp cast
    rcases ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).isPrimePow_dvd_mul (hp.isPrimePow.pow hk.ne')).mp div with h|h
    · left
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
    · right
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
      push_cast at e
      simpa using (eq_neg_of_add_eq_zero_left e)
  let map : Bool → Adjacent (ZMod (p^k)) := fun b =>
    if b then ⟨-1,by simp⟩ else ⟨0,by simp⟩
  have bij : Function.Bijective map := by
    constructor
    · intro a b e; cases a <;> cases b <;> simp_all [map]
    · intro x; rcases options x with e|e
      · exact ⟨false,Subtype.ext e.symm⟩
      · exact ⟨true,Subtype.ext e.symm⟩
  simpa using Nat.card_congr (Equiv.ofBijective map bij).symm

private theorem adjacent_count (d : ℕ) (hd : d ≠ 0) : Nat.card (Adjacent (ZMod d)) = 2^d.primeFactors.card := by
  let E := ZMod.equivPi d hd
  let F (p : d.primeFactors) := ZMod ((p:ℕ)^d.factorization p)
  let eqv : Adjacent (ZMod d) ≃ (∀ p, Adjacent (F p)) :=
    (E.toEquiv.subtypeEquiv (p := fun x => x*(x+1)=0)
      (q := fun y => ∀ i, y i*(y i+1)=0) (by
        intro x
        change x*(x+1)=0 ↔ ∀ i, E x i*(E x i+1)=0
        rw [← E.injective.eq_iff, map_mul, map_add, map_one, map_zero, funext_iff]
        rfl)).trans (Equiv.subtypePiEquivPi (β := F) (p := fun i (x : F i) => x*(x+1)=0))
  rw [Nat.card_congr eqv, Nat.card_pi]
  have hc (p : d.primeFactors) : Nat.card (Adjacent (F p)) = 2 :=
    local_count _ _ (Nat.prime_of_mem_primeFactors p.property) (Nat.pos_of_ne_zero (by simpa [← Nat.support_factorization] using p.property))
  simp [hc]

private theorem odd_test (d k : ℕ) :
    ((2*k+1)^2 % (4*d) = 1 % (4*d)) ↔ d ∣ k*(k+1) := by
  change (2*k+1)^2 ≡ 1 [MOD 4*d] ↔ _
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [show (1:ℤ)-(2*(k:ℤ)+1)^2 = -(4*((k:ℤ)*(k+1))) by ring, dvd_neg, mul_dvd_mul_iff_left (by norm_num : (4:ℤ) ≠ 0)]
  exact_mod_cast Iff.rfl

theorem discriminant_count (d : ℕ) (hd : 0 < d) :
    ((Finset.range (2*d)).filter fun u => u^2 % (4*d) = 1 % (4*d)).card =
      2^d.primeFactors.card ∧ 2^d.primeFactors.card ≤ d := by
  classical
  letI : NeZero d := ⟨hd.ne'⟩
  let S := (Finset.range (2*d)).filter fun u => u^2 % (4*d) = 1 % (4*d)
  let f (x : Adjacent (ZMod d)) : ℕ := 2*x.val.val+1
  have member (x : Adjacent (ZMod d)) : f x ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by have := x.val.val_lt; dsimp [f]; omega), (odd_test _ _).2 ?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast; simpa using x.property
  have bij : Function.Bijective (fun x : Adjacent (ZMod d) => (⟨f x,member x⟩ : S)) := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply ZMod.val_injective
      have eq := congrArg Subtype.val h
      change 2*x.val.val+1 = 2*y.val.val+1 at eq
      omega
    · rintro ⟨u,hu⟩
      obtain ⟨ltD, hm⟩ := Finset.mem_filter.mp hu
      have ltD := Finset.mem_range.mp ltD
      have two : u^2 % 2 = 1 := Nat.ModEq.of_dvd (show 2 ∣ 4*d by exact ⟨2*d,by ring⟩) hm
      have odd : u % 2 = 1 := by
        by_contra! h
        have e : u%2 = 0 := by omega
        rw [Nat.pow_mod, e] at two
        norm_num at two
      have expr : u = 2*(u/2)+1 := by omega
      have hdiv := (odd_test d (u/2)).1 (by rwa [← expr])
      have z : (((u/2:ℕ):ZMod d))*(((u/2:ℕ):ZMod d)+1)=0 := by
        simpa using (ZMod.natCast_eq_zero_iff _ _).2 hdiv
      refine ⟨⟨_,z⟩,Subtype.ext ?_⟩
      change 2*((u/2:ℕ):ZMod d).val+1 = u
      rw [ZMod.val_natCast_of_lt (by omega : u/2 < d)]
      omega
  constructor
  · calc
      _ = Nat.card S := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = _ := (Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans (adjacent_count d hd.ne')
  · calc
      _ = ∏ _ ∈ d.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)



open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
theorem fg_degree_transfer (K : IntermediateField ℚ ℂ) (D : ℕ) (hk : fgDegree D K) :
    (∀ L : IntermediateField ℚ ℂ, K ≤ L → 0 < K.relfinrank L → fgDegree (K.relfinrank L*D) L) ∧
    ∀ (x : ℂ) (p : Polynomial ℚ), p ≠ 0 → Polynomial.aeval x p = 0 →
      fgDegree (p.natDegree*D) (K ⊔ adjoin ℚ {x}) := by
  have tower (L : IntermediateField ℚ ℂ) (hKL : K ≤ L) (hd : 0 < K.relfinrank L) :
      fgDegree (K.relfinrank L * D) L := by
    obtain ⟨m,t,ht,leK,pos,bdd⟩ := hk
    refine ⟨m,t,ht,leK.trans hKL,?_,?_⟩ <;>
      rw [← IntermediateField.relfinrank_mul_relfinrank leK hKL]
    · exact Nat.mul_pos pos hd
    · simpa [Nat.mul_comm] using Nat.mul_le_mul_right (K.relfinrank L) bdd
  refine ⟨tower,?_⟩
  intro x p hp hx
  let q := p.map (algebraMap ℚ K)
  have hq : q ≠ 0 := Polynomial.map_ne_zero hp
  have root : Polynomial.aeval x q = 0 := by simpa [q] using hx
  have integ : IsIntegral K x := (show IsAlgebraic K x from ⟨q,hq,root⟩).isIntegral
  let L := K ⊔ IntermediateField.adjoin ℚ {x}
  have leL : K ≤ L := le_sup_left
  have degree : K.relfinrank L = (minpoly K x).natDegree := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le leL]
    have eq : IntermediateField.extendScalars leL = adjoin K {x} :=
      IntermediateField.restrictScalars_injective ℚ (by rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup])
    rw [eq, IntermediateField.adjoin.finrank integ]
  obtain ⟨m,t,ht,hle,pos,bdd⟩ := tower L leL (degree ▸ minpoly.natDegree_pos integ)
  refine ⟨m,t,ht,hle,pos,bdd.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [degree]
  simpa [q] using Polynomial.natDegree_le_of_dvd (minpoly.dvd K x root) hq



open Matrix IntermediateField
open scoped Matrix BigOperators Polynomial
theorem image_index {n : ℕ} (A : Mat n) (ha : A.det ≠ 0) :
    A.mulVecLin.range.toAddSubgroup.index = A.det.natAbs := by
  let b := Pi.basisFun ℤ (Fin n)
  let e := LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero ha)
  rw [AddSubgroup.index_eq_natAbs_det b _ (b.map e), Module.Basis.det_apply]
  congr 2
  ext i j
  change b.repr (A *ᵥ (b j)) i = A i j
  simp [b, Pi.basisFun_repr, Pi.basisFun_apply]

theorem orthogonal_discriminant {a b : ℕ} (A : Mat a) (B X : Matrix (Fin a) (Fin b) ℤ)
    (C Y : Mat b) (hs : A.IsSymm) (ha : A.det ≠ 0) (hy : Y.det ≠ 0)
    (orth : A*X + B*Y = 0)
    (full : Y.mulVecLin.range.toAddSubgroup = A.mulVecLin.range.toAddSubgroup.comap B.mulVecLin.toAddMonoidHom) :
    let Q := fromBlocks A B Bᵀ C
    let U := fromRows X Y
    Y.det.natAbs ∣ A.det.natAbs ∧ (Uᵀ*Q*U).det.natAbs ≤ Q.det.natAbs*A.det.natAbs := by
  dsimp only
  have div : Y.det.natAbs ∣ A.det.natAbs := by
    rw [← image_index Y hy, ← image_index A ha, full, AddSubgroup.index_comap]
    exact AddSubgroup.relIndex_dvd_index_of_normal _ _
  refine ⟨div,?_⟩
  let Q := fromBlocks A B Bᵀ C
  let U := fromRows X Y
  let P := fromBlocks (1 : Mat a) X (0 : Matrix (Fin b) (Fin a) ℤ) Y
  let H := Bᵀ*X+C*Y
  have qp : Q*P = fromBlocks A 0 Bᵀ H := by simp [Q,P,H,fromBlocks_multiply,orth]
  have de := congrArg Matrix.det qp
  simp only [Matrix.det_mul, P, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_zero₁₂] at de
  have gram : Uᵀ*Q*U = Yᵀ*H := by
    rw [Matrix.mul_assoc]
    simp [U,Q,H,fromBlocks_mul_fromRows,transpose_fromRows,fromCols_mul_fromRows,orth]
  have dd : A.det*(Uᵀ*Q*U).det = Q.det*Y.det^2 := by
    rw [gram, det_mul, det_transpose]
    linear_combination (norm := ring) -Y.det * de
  have nd := congrArg Int.natAbs dd
  simp only [Int.natAbs_mul, Int.natAbs_pow] at nd
  have hn := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hle := Nat.le_of_dvd hn div
  exact Nat.le_of_mul_le_mul_left (by
    calc
      _ = _ := nd
      _ ≤ Q.det.natAbs*A.det.natAbs^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
      _ = _ := by ring) hn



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
#print axioms PeriodLattice.orthogonal_bracket
#print axioms PeriodLattice.small_lie_lattice
#print axioms PeriodLattice.geometric_lattices
#print axioms PeriodLattice.discriminant_count
#print axioms PeriodLattice.fg_degree_transfer
#print axioms PeriodLattice.orthogonal_discriminant
#print axioms PeriodLattice.bounded_kernel_vector
#print axioms PeriodLattice.integral_multiplier
