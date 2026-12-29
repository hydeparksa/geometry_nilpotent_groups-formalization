module

public import QINilpotent.PaperII.MatrixRealForm.SelfAdjoint

/-! Real form of the vector model. Both taking the real part and including into complex matrices commute with forming the two blocks. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix RealLayers

variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℝ I}
    {X Y : Matrix I I ℝ} {U V : Matrix I I ℂ} {a : I → ℝ} {b : I → ℂ}
attribute [local instance 100] LieRing.ofAssociativeRing

theorem include_pad (X : Matrix I I ℝ) : inclusion (pad X) = pad (inclusion X) := by
  ext i j
  cases i <;> cases j <;> simp

omit [DecidableEq I] [Fintype I] in
theorem project_pad (U : Matrix I I ℂ) : realPart (Option I) (pad U) = pad (realPart I U) := by
  ext i j
  cases i <;> cases j <;> simp

namespace Signs
variable (s)

theorem include_block (a : I → ℝ) :
    inclusion (s.block a) = s.complex.block (fun i => (a i : ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [complex]

omit [DecidableEq I] [Fintype I] in
theorem project_block (b : I → ℂ) :
    realPart (Option I) (s.complex.block b) = s.block (fun i => (b i).re) := by
  ext i j
  cases i <;> cases j <;> simp [complex]

noncomputable def vectorForm (d : 3 ≤ Fintype.card I) :
    RealForm (s.vector d) (s.complex.vector d) inclusion where
  re := realPart _
  real := entry_real
  imaginary := entry_imaginary
  split := entry_split
  even := by
    rintro _ ⟨X,m,rfl⟩
    exact ⟨_,s.include_skew m,(include_pad X).symm⟩
  odd := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(s.include_block a).symm⟩
  re_even := by
    rintro _ ⟨U,m,rfl⟩
    exact ⟨_,s.project_skew m,(project_pad U).symm⟩
  re_odd := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,(s.project_block b).symm⟩

end Signs

end QINilpotent.PaperII.OrthogonalModel
