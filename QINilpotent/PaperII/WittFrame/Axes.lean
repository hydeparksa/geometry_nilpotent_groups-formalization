module

public import QINilpotent.PaperII.WittBase.DoubleRoot

/-! The complex vector coordinates and the real weight coordinates are indexed by the same set. The latter use only one index from each hyperbolic plane. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {i j k t : I} {S T : Finset I}

noncomputable def axis (i : I) : I → ℂ := Pi.single i 1

noncomputable def weightAx (i : I) := EuclideanSpace.basisFun I ℝ i

omit [DecidableEq I] in
@[simp] theorem weight_unit (i : I) : ‖weightAx i‖ = 1 :=
  (EuclideanSpace.basisFun I ℝ).norm_eq_one i

omit [DecidableEq I] in
theorem weight_orthogonal (h : i ≠ j) : ⟪weightAx i,weightAx j⟫ = 0 :=
  (EuclideanSpace.basisFun I ℝ).orthonormal.inner_eq_zero h

theorem pair_axis (s : Signs ℂ I) (x : I → ℂ) (i : I) :
    s.form x (axis i) = s.ε i * x i := by
  rw [Signs.form,axis,dotProduct_single_one]; rfl

theorem axis_square (s : Signs ℂ I) (i : I) : s.form (axis i) (axis i) = s.ε i := by
  rw [pair_axis,axis,Pi.single_eq_same,mul_one]

theorem axis_orthogonal (s : Signs ℂ I) (h : i ≠ j) : s.form (axis i) (axis j) = 0 := by
  rw [pair_axis,axis,Pi.single_eq_of_ne h.symm,mul_zero]

noncomputable def space (S : Finset I) := Submodule.span ℂ (axis '' (S : Set I))

omit [Fintype I] in
theorem axis_mem (h : i ∈ S) : axis i ∈ space S := Submodule.subset_span ⟨i,h,rfl⟩

omit [Fintype I] in
theorem space_le (h : ∀ i ∈ S, axis i ∈ P) : space S ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,m,rfl⟩
  exact h i m

omit [Fintype I] in
theorem space_mono (h : S ⊆ T) : space S ≤ space T :=
  space_le (fun _ m => axis_mem (h m))

omit [Fintype I] in
theorem space_one (i : I) : space {i} = Submodule.span ℂ {axis i} := by simp [space]

omit [Fintype I] in
theorem space_empty : space (∅ : Finset I) = ⊥ := by simp [space]

theorem perp_space (h : ∀ i ∈ S, s.form a (axis i) = 0) : Perp s a (space S) := by
  intro x m
  induction m using Submodule.span_induction with
  | mem y l =>
    obtain ⟨i,b,rfl⟩ := l
    exact h i b
  | zero => rw [Signs.form,dotProduct_zero]
  | add x y _ _ p q => rw [s.form_add,p,q,zero_add]
  | smul t x _ p => rw [s.form_smul,p,mul_zero]

end QINilpotent.PaperII.Witt
