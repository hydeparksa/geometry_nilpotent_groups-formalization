module

public import QINilpotent.PaperII.SerreGrading.Nilpotence

/-! Integral reflection in one simple degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable [Fintype ι]

theorem mark_add (A : Datum ι) (i : ι) (d e : ι → ℤ) :
    mark A i (d+e) = mark A i d + mark A i e := by
  simp [mark,add_mul,Finset.sum_add_distrib]

theorem mark_zsmul (A : Datum ι) (i : ι) (n : ℤ) (d : ι → ℤ) :
    mark A i (n • d) = n * mark A i d := by
  simp [mark,Finset.mul_sum,mul_assoc]

theorem mark_neg (A : Datum ι) (i : ι) (d : ι → ℤ) :
    mark A i (-d) = -mark A i d := by
  simp [mark,Finset.sum_neg_distrib]

@[simp] theorem mark_unit (A : Datum ι) (i j : ι) :
    mark A i (unit j) = A.entry i j := by
  simp [mark]

theorem mark_line (A : Datum ι) (i : ι) (d : ι → ℤ) (a : ℤ) :
    mark A i (d + a • unit i) = mark A i d + 2 * a := by
  rw [mark_add,mark_zsmul,mark_unit,mul_comm a]
  simp [Datum.entry]

def reflect (A : Datum ι) (i : ι) (d : ι → ℤ) := d + (-mark A i d) • unit i

theorem reflect_neg (A : Datum ι) (i : ι) (d : ι → ℤ) :
    reflect A i (-d) = - reflect A i d := by
  simp [reflect,mark_neg,add_comm]

@[simp] theorem reflect_unit (A : Datum ι) (i : ι) :
    reflect A i (unit i) = -unit i := by
  ext j
  simp [reflect,Datum.entry]
  split <;> norm_num

@[simp] theorem reflect_twice (A : Datum ι) (i : ι) (d : ι → ℤ) :
    reflect A i (reflect A i d) = d := by
  unfold reflect
  rw [mark_line,add_assoc,← add_smul,show -mark A i d + -(mark A i d + 2 * -mark A i d) = 0 by ring,
    zero_smul,add_zero]

theorem height_reflect (A : Datum ι) (i : ι) (d : ι → ℤ) :
    height (reflect A i d) = height d - mark A i d := by
  rw [reflect,height_add,sub_eq_add_neg]
  simp [height]

end QINilpotent.PaperII.Serre
