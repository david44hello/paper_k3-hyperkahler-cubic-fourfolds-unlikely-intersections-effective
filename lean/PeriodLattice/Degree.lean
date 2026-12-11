/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Basic

@[expose] public section
noncomputable section
namespace PeriodLattice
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


end PeriodLattice

