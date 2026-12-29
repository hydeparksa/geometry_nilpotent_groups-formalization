module

public import QINilpotent.PaperI.UpperForm.Time

/-! The second corrections of the first lifts can be written using only the diagonal representatives and the definite vector. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Diagonal (tensor V p) ι)
    (kill : ∀ a ∈ fourth I, p a = 0)
open LieSubmodule

noncomputable def coefficient (i : ι) : Dual ℝ U :=
  -(Loops.tau V p (A.e i)) + ∑ j, ((Loops.tau V p (A.e i) (A.e j))/2) • A.x j

theorem coefficient_apply (i : ι) (x : U) : coefficient V p A i x =
    -Loops.tau V p (A.e i) x + ∑ j, Loops.tau V p (A.e i) (A.e j)/2 * A.x j x := by
  simp only [coefficient,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem coefficient_e (i j : ι) :
    coefficient V p A i (A.e j) = Loops.tau V p (A.e j) (A.e i)/2 := by
  rw [coefficient_apply]
  simp only [A.xe,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [tau_skew V p (A.e i)]
  ring

noncomputable def adjust : U →ₗ[ℝ] M :=
  ∑ i, (coefficient V p A i).smulRight ⁅V.s (A.e i),V.s A.d⁆

theorem adjust_mem (x : U) : adjust V p A x ∈ second I := by
  rw [adjust,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun _ _ => (second I).smul_mem _ (lie_mem_lie (V.mem _) (V.mem _))

theorem diagonal_value (x : U) (i : ι) : p ⁅V.s x,⁅V.s (A.e i),V.s A.d⁆⁆ = A.x i x := by
  rw [← tensor_apply,A.definite]
  simp [A.xe,mul_ite]

theorem adjust_value (x y : U) : p ⁅V.s x,adjust V p A y⁆ = ∑ i, A.x i x * coefficient V p A i y := by
  rw [adjust,LinearMap.sum_apply,lie_sum,_root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.smulRight_apply,lie_smul,map_smul,diagonal_value,smul_eq_mul,mul_comm]

end QINilpotent.PaperI.Upper
