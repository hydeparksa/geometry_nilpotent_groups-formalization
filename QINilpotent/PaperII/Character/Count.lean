module

public import QINilpotent.PaperII.Bigrading.Basis
public import QINilpotent.PaperII.Euler.Minors
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Expand the Euler product over subsets of a basis and group terms by
cardinality. Each occurrence of a degree gets a separate index. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

variable {ι : Type*} (w : ι → Parity.Degree)

def weight (n : ℕ) (s : Set.powersetCard ι n) : Parity.Degree := ∑ j ∈ s.val, w j

theorem subsets (s : Finset ι) (p : Parity.Degree) :
    coeff (s.val.map w) p.1 p.2 =
      ∑ t ∈ s.powerset, if ∑ i ∈ t, w i = p then (-1:ℤ)^t.card else 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨a,b⟩ := p
    simp [coeff_empty,Prod.ext_iff,eq_comm]
  | @insert a s h ih =>
    rw [Finset.insert_val_of_notMem h,Multiset.map_cons,coeff_cons,ih p,
      show p.1-(w a).1 = (p-w a).1 from rfl,show p.2-(w a).2 = (p-w a).2 from rfl,
      ih (p-w a),Finset.sum_powerset_insert h,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t mt => ?_
    have k : a ∉ t := fun m => h (Finset.mem_powerset.mp mt m)
    rw [Finset.sum_insert k,Finset.card_insert_of_notMem k,pow_succ]
    simp only [eq_sub_iff_add_eq']
    split <;> simp

theorem count [Fintype ι] (p : Parity.Degree) :
    coeff (degrees w) p.1 p.2 = ∑ n ∈ Finset.range (Fintype.card ι + 1),
      (-1:ℤ)^n * Fintype.card {s // weight w n s = p} := by
  rw [degrees,subsets,Finset.sum_powerset,Finset.card_univ]
  refine Finset.sum_congr rfl fun n _ => ?_
  have eq (s : Finset ι) : s ∈ Finset.powersetCard n Finset.univ ↔ s ∈ Set.powersetCard ι n := by
    rw [Finset.mem_powersetCard,and_iff_right (Finset.subset_univ s)]
    rfl
  rw [Finset.sum_subtype _ eq,Fintype.card_subtype,← Finset.sum_boole,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Set.powersetCard.card_eq]
  by_cases h : weight w n t = p
  · rw [ite_eq_left (show (∑ i ∈ t.val, w i) = p from h),ite_eq_left h,mul_one]
  · rw [ite_eq_right (show (∑ i ∈ t.val, w i) ≠ p from h),ite_eq_right h,mul_zero]

end QINilpotent.PaperII.Character
