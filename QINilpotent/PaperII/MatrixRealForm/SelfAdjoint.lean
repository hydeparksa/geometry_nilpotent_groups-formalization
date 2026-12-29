module

public import QINilpotent.PaperII.MatrixRealForm.Entry

/-! Real form of the traceless self-adjoint model. Inclusion and real projection commute with the adjoint, and both respect the trace constraint. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix RealLayers

variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℝ I}
    {X Y : Matrix I I ℝ} {U V : Matrix I I ℂ} {a : I → ℝ} {b : I → ℂ}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Signs
variable (s)

theorem include_skew (h : X ∈ s.skews) : inclusion X ∈ s.complex.skews := by
  rw [mem_skews,reflect_inclusion,s.mem_skews.mp h,map_neg]

omit [DecidableEq I] [Fintype I] in
theorem project_skew (h : U ∈ s.complex.skews) : realPart I U ∈ s.skews := by
  rw [mem_skews,reflect_real,s.complex.mem_skews.mp h,map_neg]

theorem include_self (h : X ∈ s.traceless) : inclusion X ∈ s.complex.traceless := by
  obtain ⟨k,b⟩ := s.mem_traceless.mp h
  rw [mem_traceless,reflect_inclusion,k]
  refine ⟨rfl,?_⟩
  have t : (inclusion X).trace = (X.trace : ℂ) := by simp [Matrix.trace]
  rw [t,b,Complex.ofReal_zero]

omit [DecidableEq I] in
theorem project_self (h : U ∈ s.complex.traceless) : realPart I U ∈ s.traceless := by
  obtain ⟨k,b⟩ := s.complex.mem_traceless.mp h
  rw [mem_traceless,reflect_real,k]
  refine ⟨rfl,?_⟩
  have t : (realPart I U).trace = Complex.reLm (U.trace) := by simp [Matrix.trace]
  rw [t,b,map_zero]

noncomputable def symmetricForm (d : 3 ≤ Fintype.card I) :
    RealForm (s.symmetric d) (s.complex.symmetric d) inclusion where
  re := realPart I
  real := entry_real
  imaginary := entry_imaginary
  split := entry_split
  even _ := s.include_skew
  odd _ := s.include_self
  re_even _ := s.project_skew
  re_odd _ := s.project_self

theorem include_tensor (a b : I → ℝ) :
    inclusion (s.tensor a b) = s.complex.tensor (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) := by
  ext
  simp [complex]

end Signs

end QINilpotent.PaperII.OrthogonalModel
