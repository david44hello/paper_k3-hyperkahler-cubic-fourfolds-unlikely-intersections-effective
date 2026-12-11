/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Bracket

@[expose] public section
noncomputable section
namespace PeriodLattice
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


end PeriodLattice

