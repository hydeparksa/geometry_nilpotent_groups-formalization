module

public import QINilpotent.PaperII.LightChanges.Extend

/-! Conjugation preserves Lie brackets and the trace pairing. For an orthogonal matrix it acts on both slots of a rank-one tensor. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def conjugate (h : Y * X = 1) : Matrix I I ℝ →ₗ⁅ℝ⁆ Matrix I I ℝ where
  toFun Z := X * Z * Y
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl
  map_lie' := by
    intro A B
    rw [Ring.lie_def,Ring.lie_def,Matrix.mul_sub,Matrix.sub_mul]
    simp only [← mul_assoc,show ∀ z, z * Y * X = z from fun z => by rw [mul_assoc,h,mul_one]]

theorem conjugate_trace (h : Y * X = 1) (A B : Matrix I I ℝ) :
    pairing ℝ I (conjugate h A) (conjugate h B) = pairing ℝ I A B := by
  change (X * A * Y * (X * B * Y)).trace = (A * B).trace
  rw [← mul_assoc,← mul_assoc,mul_assoc (X * A) Y X,h,mul_one,mul_assoc X A B,
    Matrix.trace_mul_comm _ Y,← mul_assoc,h,one_mul]

theorem conjugate_tensor (h : s.reflect X * X = 1) (a b : I → ℝ) :
    conjugate h (s.tensor a b) = s.tensor (X *ᵥ a) (X *ᵥ b) := by
  change X * s.tensor a b * s.reflect X = _
  rw [s.mul_tensor,s.tensor_mul_matrix,s.reflect_reflect]

theorem conjugate_wedge (h : s.reflect X * X = 1) (a b : I → ℝ) :
    conjugate h (s.wedge a b) = s.wedge (X *ᵥ a) (X *ᵥ b) := by
  rw [Signs.wedge,map_sub,conjugate_tensor,conjugate_tensor,Signs.wedge]

end QINilpotent.PaperII.LightFrame
