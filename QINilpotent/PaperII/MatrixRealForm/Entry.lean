module

public import QINilpotent.PaperII.RealExtension.Criterion

/-! The complex orthogonal matrices are obtained by applying the scalar inclusion entry by entry. Real projection is taken in these coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix RealLayers

variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℝ I}
    {X Y : Matrix I I ℝ} {U V : Matrix I I ℂ} {a : I → ℝ} {b : I → ℂ}
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def inclusion : Matrix I I ℝ →ₗ⁅ℝ⁆ Matrix I I ℂ where
  toFun X := Matrix.of fun i j => (X i j : ℂ)
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp [Complex.real_smul]
  map_lie' {X Y} := by
    ext i j
    simp [Ring.lie_def,Matrix.mul_apply]

variable (I) in
noncomputable def realPart : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℝ where
  toFun X := Matrix.of fun i j => (X i j).re
  map_add' X Y := by ext i j; simp
  map_smul' c X := by ext i j; simp

@[simp] theorem inclusion_apply (X : Matrix I I ℝ) (i j : I) : inclusion X i j = (X i j : ℂ) := rfl
omit [DecidableEq I] [Fintype I] in
@[simp] theorem realPart_apply (U : Matrix I I ℂ) (i j : I) : realPart I U i j = (U i j).re := rfl

theorem entry_real (X : Matrix I I ℝ) : realPart I (inclusion X) = X := by ext; simp

theorem entry_imaginary (X : Matrix I I ℝ) : realPart I (Complex.I • inclusion X) = 0 := by
  ext
  simp

theorem entry_split (U : Matrix I I ℂ) :
    inclusion (realPart I U) - Complex.I • inclusion (realPart I (Complex.I • U)) = U := by
  ext i j
  simp [mul_comm Complex.I,Complex.re_add_im]

namespace Signs
variable (s)

noncomputable def complex : Signs ℂ I where
  ε i := s.ε i
  sq i := by rw [← Complex.ofReal_mul,s.sq,Complex.ofReal_one]

omit [DecidableEq I] [Fintype I] in
theorem complex_sign (i j : I) : s.complex.σ i j = (s.σ i j : ℂ) := by
  rw [σ,σ,Complex.ofReal_mul]; rfl

theorem reflect_inclusion (X : Matrix I I ℝ) :
    s.complex.reflect (inclusion X) = inclusion (s.reflect X) := by
  ext
  simp [s.complex_sign]

omit [DecidableEq I] [Fintype I] in
theorem reflect_real (U : Matrix I I ℂ) :
    s.reflect (realPart I U) = realPart I (s.complex.reflect U) := by
  ext
  simp [s.complex_sign]

end Signs

end QINilpotent.PaperII.OrthogonalModel
