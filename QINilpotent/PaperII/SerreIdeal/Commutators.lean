module

public import QINilpotent.PaperII.SerreIdeal.Operators

/-! The diagonal acts on the two simple operators with opposite labels. Their mixed commutator is supported on matching indices. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}
variable [Fintype ι]

theorem axis_down (i j : ι) (u : Positive K A) :
    axis K A i ((lowering K A j).value u) - (lowering K A j).value (axis K A i u) =
      -((A.entry i j : K) • (lowering K A j).value u) := by
  refine by_degree (fun x =>
    axis K A i ((lowering K A j).value x) - (lowering K A j).value (axis K A i x) =
      -((A.entry i j : K) • (lowering K A j).value x)) ?_ (by simp) ?_ u
  · intro d x m
    rw [marked i (lower_mem j m),marked i m,map_smul,← sub_smul,sub_eq_add_neg d,mark_add,
      mark_neg,mark_unit,Int.cast_add,Int.cast_neg,add_sub_cancel_left,neg_smul]
  · intro x y a b
    simp only [map_add,smul_add,add_sub_add_comm,a,b,neg_add]

omit [Fintype ι] in
theorem axis_up (i j : ι) (u : Positive K A) :
    axis K A i ⁅gen K A j,u⁆ - ⁅gen K A j,axis K A i u⁆ =
      (A.entry i j : K) • ⁅gen K A j,u⁆ := by
  rw [LieDerivation.apply_lie_eq_sub,axis_gen,lie_smul,← lie_skew u (gen K A j),
    smul_neg,sub_neg_eq_add,add_sub_cancel_left]

omit [Fintype ι] in
theorem up_down (i j : Node o) (h : u ∈ upper K A o) :
    ⁅gen K A i.val,(lowering K A j.val).value u⁆ -
        (lowering K A j.val).value ⁅gen K A i.val,u⁆ =
      if i = j then axis K A i.val u else 0 := by
  rw [Variation.rule,lower_gen,coeff_gen,coeff_upper j h,zero_lie,add_zero,zero_smul,sub_zero]
  by_cases n : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,neg_one_smul,← sub_eq_add_neg,sub_sub_cancel]
  rw [ite_eq_right (mt Subtype.ext (Ne.symm n)),ite_eq_right n,zero_smul,add_zero,sub_self]

end QINilpotent.PaperII.Serre
