module

public import QINilpotent.PaperII.SerreEvaluation.Separation

/-! The only possible homogeneous kernel is of norm zero. Both neighbours in each simple direction have positive norm. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {o : ι} {u v : Positive K A} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : Chevalley K A L}
variable [Fintype ι]

theorem Realisation.null_data (R : Realisation V A o) (p : R.sq d ≤ 0) :
    R.weight d = 0 ∧ (R.cost = 0 ∨ d o = 0) := by
  have b := mul_nonneg R.nonneg (sq_nonneg (d o : ℝ))
  rw [Realisation.sq] at p
  have t : R.cost * (d o : ℝ)^2 = 0 := by nlinarith [sq_nonneg ‖R.weight d‖]
  refine ⟨norm_eq_zero.mp (by nlinarith),?_⟩
  simpa using t

theorem Realisation.neighbours (R : Realisation V A o) (p : R.sq d ≤ 0) (i : ι) :
    0 < R.sq (d + unit i) ∧ 0 < R.sq (d - unit i) := by
  have t : 0 < R.sq (unit i) := by rw [R.sq_unit]; exact R.positive i
  obtain ⟨w,z⟩ := R.null_data p
  have e : R.weight (-unit i) = -R.weight (unit i) := by
    simp [Realisation.weight,Finset.sum_neg_distrib]
  rw [Realisation.sq,Realisation.sq,R.weight_add,w,zero_add,sub_eq_add_neg,
    R.weight_add,w,zero_add,e,norm_neg]
  unfold Realisation.sq at t
  rcases z with z|z <;> simp [z] at t ⊢ <;> exact t

namespace Evaluation
variable (f : Evaluation s) [CharZero K] (R : Realisation V A o)
include R

theorem bracket_zero (h : u ∈ slice K A d) (k : f.map u = 0) (i : ι) :
    ⁅gen K A i,u⁆ = 0 := by
  by_cases p : 0 < R.sq d
  · rw [f.real_kernel R h k p,lie_zero]
  exact f.real_kernel R (raise_mem i h) (by rw [LieHom.map_lie,k,lie_zero])
    (R.neighbours (le_of_not_gt p) i).1

theorem lower_zero (h : u ∈ slice K A d) (k : f.map u = 0) (i : ι) :
    (lowering K A i).value u = 0 := by
  by_cases p : 0 < R.sq d
  · rw [f.real_kernel R h k p,map_zero]
  have z := le_of_not_gt p
  have n : d ≠ unit i := by
    intro e
    rw [e,R.sq_unit] at z
    exact (R.positive i).not_ge z
  have r := f.raising i u
  rw [k,lie_zero,coeff_zero h n,zero_smul,add_zero] at r
  exact f.real_kernel R (lower_mem i h) r.symm (R.neighbours z i).2

end Evaluation

end QINilpotent.PaperII.Serre
