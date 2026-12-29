module

public import QINilpotent.PaperII.SerreEvaluation.Null

/-! The kernel on a fixed layer is central in the positive algebra and killed by every lowering, including the extra one. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {o : ι} {u v : Positive K A} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : Chevalley K A L}
namespace Evaluation
variable (f : Evaluation s)
variable [Fintype ι] [CharZero K] (R : Realisation V A o) (r : R.Independent)
variable {n : ℤ}
include R r

theorem central_letter (h : u ∈ layer K A o n) (k : f.map u = 0) (i : ι) :
    ⁅gen K A i,u⁆ = 0 := by
  exact f.kernel_induction (R.positive_base r) h k (ad K _ (gen K A i)).ker
    (fun _ _ _ a b => f.bracket_zero R a b i)

theorem central (h : u ∈ layer K A o n) (k : f.map u = 0) (v : Positive K A) :
    ⁅v,u⁆ = 0 := by
  refine Serre.induction (fun z => ⁅z,u⁆ = 0) (f.central_letter R r h k)
    (zero_lie _) ?_ ?_ ?_ v
  · intro x y a b
    rw [add_lie,a,b,add_zero]
  · intro t x a
    rw [smul_lie,a,smul_zero]
  · intro x y a b
    rw [lie_lie,a,b,lie_zero,lie_zero,sub_zero]

theorem killed (h : u ∈ layer K A o n) (k : f.map u = 0) (i : ι) :
    (lowering K A i).value u = 0 := by
  exact f.kernel_induction (R.positive_base r) h k (lowering K A i).value.ker
    (fun _ _ _ a b => f.lower_zero R a b i)

end Evaluation

end QINilpotent.PaperII.Serre
