/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section
noncomputable section
namespace PeriodLattice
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


end PeriodLattice

