module

public import QINilpotent.PaperII.Relation.Area

/-! Write a complex vector as a pair of real vectors. Real
covectors suffice to generate the complex support of the relation.
The sign gives insertion into the first slot. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}

variable [FiniteDimensional ℝ V]

noncomputable def realPart (C : Form V 2 →L[ℝ] ℂ) (ξ : V →L[ℝ] ℝ) : V :=
  -contract (Complex.reCLM.comp C) (cov ξ)

noncomputable def imagPart (C : Form V 2 →L[ℝ] ℂ) (ξ : V →L[ℝ] ℝ) : V :=
  -contract (Complex.imCLM.comp C) (cov ξ)

theorem real_eval (C : Form V 2 →L[ℝ] ℂ) (ξ η : V →L[ℝ] ℝ) :
    (C (area ξ η)).re = η (realPart C ξ) := by
  rw [realPart,map_neg,contract_eq,area_skew,map_neg]
  rfl

theorem imag_eval (C : Form V 2 →L[ℝ] ℂ) (ξ η : V →L[ℝ] ℝ) :
    (C (area ξ η)).im = η (imagPart C ξ) := by
  rw [imagPart,map_neg,contract_eq,area_skew,map_neg]
  rfl

def Eigen (C : Form V 2 →L[ℝ] ℂ) (J K : V →L[ℝ] V) (A : V →ₗ[ℝ] V) (a : ℂ) :=
  ∀ ξ : V →L[ℝ] ℝ,
    let u := A (realPart C ξ)
    let v := A (imagPart C ξ)
    J u - K v = a.re • u - a.im • v ∧ J v + K u = a.re • v + a.im • u

theorem Eigen.scalar {J K A : V →L[ℝ] V} {a : ℂ} (h : Eigen C J K A.toLinearMap a)
    (ξ η : V →L[ℝ] ℝ) :
    C (area ξ ((η.comp J).comp A)) + Complex.I * C (area ξ ((η.comp K).comp A)) =
      a * C (area ξ (η.comp A)) := by
  obtain ⟨r,s⟩ := h ξ
  have re := congrArg η r
  have im := congrArg η s
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at re im
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      real_eval,imag_eval,ContinuousLinearMap.comp_apply,zero_mul,one_mul,zero_sub]
    exact (sub_eq_add_neg _ _).symm.trans re
  · simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      real_eval,imag_eval,ContinuousLinearMap.comp_apply,zero_mul,one_mul,zero_add]
    exact im

end QINilpotent.PaperII.Relation
