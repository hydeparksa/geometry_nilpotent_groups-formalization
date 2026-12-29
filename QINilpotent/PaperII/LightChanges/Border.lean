module

public import QINilpotent.PaperII.LightChanges.Conjugation

/-! Fix the extra coordinate of the vector model. The same change then acts on its diagonal and off-diagonal blocks. -/
@[expose] public section
namespace QINilpotent.PaperII.LightFrame
open Module Set LieAlgebra
open Matrix OrthogonalModel RankOne
open scoped RealInnerProductSpace

variable {I U : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {s : Signs ℝ I} {t i j : I}
    {X Y : Matrix I I ℝ} {a b : I → ℝ} {u v w : U} {r : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing

def border (X : Matrix I I ℝ) : Ambient ℝ I :=
  Matrix.of fun i j => match i,j with
  | none,none => 1
  | some i,some j => X i j
  | _,_ => 0

omit [DecidableEq I] in
theorem border_product (X Y : Matrix I I ℝ) :
    border X * border Y = border (X * Y) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_option,border]

theorem border_one (h : Y * X = 1) : border Y * border X = 1 := by
  rw [border_product,h]
  ext i j
  cases i <;> cases j <;> simp [border,Matrix.one_apply]

theorem conjugate_pad (h : Y * X = 1) (Z : Matrix I I ℝ) :
    conjugate (border_one h) (pad Z) = pad (conjugate h Z) := by
  change border X * pad Z * border Y = pad (X * Z * Y)
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_option,border]

theorem conjugate_block (h : s.reflect X * X = 1) (a : I → ℝ) :
    conjugate (border_one h) (s.block a) = s.block (X *ᵥ a) := by
  change border X * s.block a * border (s.reflect X) = _
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_option,border,Matrix.mulVec_apply,
    dotProduct]
  rename_i j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Signs.σ]
  calc
    _ = s.ε i * s.ε i * (s.ε j * (X j i * a i)) := by ring
    _ = _ := by rw [s.sq,one_mul]

end QINilpotent.PaperII.LightFrame
