module

public import QINilpotent.PaperII.Adapted.Minimum
public import QINilpotent.PaperII.Automorphisms.Component
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! Elementary operator identities for the compact group and its
polar factor. We use continuous operators for the topology and
linear equivalences for the horizontal group. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

open Variation

theorem det_adjoint (A : V →L[ℝ] V) : A†.det = A.det := by
  let v := stdOrthonormalBasis ℝ V
  change LinearMap.det (A†).toLinearMap = LinearMap.det A.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap,← LinearMap.det_toMatrix v.toBasis,
    LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose,LinearMap.det_toMatrix]
  rfl

omit [FiniteDimensional ℝ V] in
theorem det_mul (A B : V →L[ℝ] V) : (A * B).det = A.det * B.det :=
  LinearMap.det_comp _ _

omit [FiniteDimensional ℝ V] in
theorem det_one : (1 : V →L[ℝ] V).det = 1 := LinearMap.det_id

omit [FiniteDimensional ℝ V] in
theorem det_smul (t : ℝ) (A : V →L[ℝ] V) :
    (t • A).det = t ^ finrank ℝ V * A.det := LinearMap.det_smul t _

theorem adj_mul (A B : V →L[ℝ] V) : (A * B)† = B† * A† := star_mul _ _

theorem adj_smul (t : ℝ) (A : V →L[ℝ] V) : (t • A)† = t • A† := by
  simp

theorem op_mul (a b : V ≃ₗ[ℝ] V) : operator (a*b) = operator a * operator b := rfl
theorem op_one : operator (1 : V ≃ₗ[ℝ] V) = 1 := rfl

theorem op_inv (a : V ≃ₗ[ℝ] V) : operator a * operator a⁻¹ = 1 := by
  rw [← op_mul,mul_inv_cancel,op_one]

theorem inv_op (a : V ≃ₗ[ℝ] V) : operator a⁻¹ * operator a = 1 := by
  rw [← op_mul,inv_mul_cancel,op_one]

theorem det_op (a : V ≃ₗ[ℝ] V) : (operator a).det ≠ 0 := by
  have eq := congrArg ContinuousLinearMap.det (op_inv a)
  rw [det_mul,det_one] at eq
  exact left_ne_zero_of_mul_eq_one eq

omit [FiniteDimensional ℝ V] in
theorem Unimodular.ne {A : V →L[ℝ] V} (h : Unimodular A) : A.det ≠ 0 := by
  have a : |A.det| = 1 := h
  exact fun z => by rw [z,abs_zero] at a; exact zero_ne_one a

theorem as_operator {A : V →L[ℝ] V} (ha : A.det ≠ 0) : ∃ a : V ≃ₗ[ℝ] V, operator a = A :=
  ⟨LinearMap.equivOfDetNeZero A.toLinearMap ha,rfl⟩

end QINilpotent.PaperII.Adapted
