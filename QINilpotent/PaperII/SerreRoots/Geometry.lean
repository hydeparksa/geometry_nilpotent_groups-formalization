module

public import QINilpotent.PaperII.SerreStrings.Orbit
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The simple degrees have both an ordinary degree and a Euclidean weight. The extra cost may vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι V : Type*} [Field K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq ι] [Fintype ι] {o i j : ι} {d e : ι → ℤ} {A : Datum ι}

structure Realisation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : Datum ι) (o : ι) where
  beta : ι → V
  cost : ℝ
  nonneg : 0 ≤ cost
  length : ι → ℝ
  positive : ∀ i, 0 < length i
  cartan : ∀ i j, 2 * (⟪beta i,beta j⟫ + cost * unit i o * unit j o) = length i * A.entry i j

namespace Realisation
variable (R : Realisation V A o)

noncomputable def weight (d : ι → ℤ) := ∑ i, (d i : ℝ) • R.beta i

noncomputable def sq (d : ι → ℤ) := ‖R.weight d‖ ^ 2 + R.cost * (d o : ℝ)^2

@[simp] theorem weight_unit (i : ι) : R.weight (unit i) = R.beta i := by
  simp [weight,ite_smul]

theorem weight_add (d e : ι → ℤ) : R.weight (d+e) = R.weight d + R.weight e := by
  simp [weight,add_smul,Finset.sum_add_distrib]

theorem weight_zsmul (a : ℤ) (d : ι → ℤ) : R.weight (a • d) = (a : ℝ) • R.weight d := by
  simp [weight,Finset.smul_sum,mul_smul]

@[simp] theorem sq_unit (i : ι) : R.sq (unit i) = R.length i := by
  have t := R.cartan i i
  rw [real_inner_self_eq_norm_sq,Datum.entry,ite_eq_left rfl] at t
  rw [sq,weight_unit]
  push_cast at t
  linarith

theorem degree_sum (d : ι → ℤ) : (∑ i, (d i : ℝ) * (unit i o : ℝ)) = d o := by
  simp

theorem pair (i : ι) (d : ι → ℤ) :
    2 * (⟪R.beta i,R.weight d⟫ + R.cost * unit i o * d o) = R.length i * mark A i d := by
  rw [weight,inner_sum,← degree_sum d,mark,Int.cast_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right,Int.cast_mul]
  linear_combination (d j : ℝ) * R.cartan i j

end Realisation

end QINilpotent.PaperII.Serre
