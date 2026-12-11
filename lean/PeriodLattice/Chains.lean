/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import PeriodLattice.Basic

@[expose] public section
noncomputable section
namespace PeriodLattice
variable {α : Type*} [PartialOrder α]

def lengths (P : α → Prop) (v : α) : Set ℕ :=
  {k | ∃ c : Fin (k+1) → α, StrictMono c ∧ ∀ i, P (c i) ∧ c i ≤ v}
def dimension (P : α → Prop) (v : α) := sSup (lengths P v)

theorem length_mono {P : α → Prop} {v w : α} (hle : v ≤ w) : lengths P v ⊆ lengths P w := by
  rintro k ⟨c,hc,hp⟩
  exact ⟨c,hc,fun i => ⟨(hp i).1,(hp i).2.trans hle⟩⟩

private theorem length_nonempty {P : α → Prop} {v : α} (hv : P v) : (lengths P v).Nonempty :=
  ⟨0, fun _ => v, fun _ _ h => by omega, fun _ => ⟨hv,le_rfl⟩⟩

theorem strict_dimension {P : α → Prop} {v w : α} (hv : P v) (hw : P w) (hlt : v < w)
    (hb : BddAbove (lengths P w)) : dimension P v < dimension P w := by
  have hvb := hb.mono (length_mono (P := P) hlt.le)
  obtain ⟨c,hc,hp⟩ := Nat.sSup_mem (length_nonempty hv) hvb
  let k := dimension P v
  change Fin (k+1) → α at c
  let d : Fin ((k+1)+1) → α := Fin.snoc c w
  have hd : StrictMono d := by
    intro i j h
    induction i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [d] using lt_of_le_of_lt (hp i).2 hlt
      | cast j => simpa [d] using hc (Fin.castSucc_lt_castSucc_iff.mp h)
  have he : k+1 ∈ lengths P w := by
    refine ⟨d,hd,?_⟩
    intro j
    induction j using Fin.lastCases with
    | last => simpa [d] using And.intro hw (le_refl w)
    | cast j => simpa [d] using And.intro (hp j).1 ((hp j).2.trans hlt.le)
  exact Nat.lt_of_succ_le (le_csSup hb he)

/-- A defect drop in a bounded chain interval gives a proper optimal cover of no larger defect. -/
theorem proper_optimal_cover (P : α → Prop) (δ : α → ℤ) {v y : α} (hy : P y)
    (hyv : y ≤ v) (hdrop : δ y < δ v) (hb : BddAbove (lengths P v)) :
    ∃ w, P w ∧ y ≤ w ∧ w < v ∧ δ w ≤ δ y ∧ ∀ u, P u → w < u → u ≤ v → δ w < δ u := by
  have extn (k : ℕ) (a : α) (pa : P a) (av : a ≤ v) (hk : dimension P v - dimension P a = k) :
      ∃ w, P w ∧ a ≤ w ∧ w ≤ v ∧ δ w ≤ δ a ∧ ∀ u, P u → w < u → u ≤ v → δ w < δ u := by
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      by_cases done : ∀ u, P u → a < u → u ≤ v → δ a < δ u
      · exact ⟨a,pa,le_rfl,av,le_rfl,done⟩
      push Not at done
      obtain ⟨b,pb,ab,bv,ba⟩ := done
      have ltD := strict_dimension pa pb ab (hb.mono (length_mono bv))
      have leD : dimension P b ≤ dimension P v :=
        csSup_le_csSup hb (length_nonempty pb) (length_mono bv)
      obtain ⟨w,pw,bw,wv,dw,opt⟩ := ih _ (by omega : dimension P v - dimension P b < k) b pb bv rfl
      exact ⟨w,pw,ab.le.trans bw,wv,dw.trans ba,opt⟩
  obtain ⟨w,pw,yw,wv,dw,opt⟩ := extn _ y hy hyv rfl
  exact ⟨w,pw,yw,wv.lt_of_ne (fun e => by subst w; omega),dw,opt⟩

end PeriodLattice
