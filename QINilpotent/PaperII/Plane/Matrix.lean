module

public import QINilpotent.PaperII.Plane.Derivative

/-! In the ordered real basis of the complex plane the
second column of the adjugate is the real coordinate differential
rotated by a quarter turn. -/
@[expose] public section
namespace QINilpotent.PaperII.Plane
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Hankel

variable {h a : ℂ → ℂ} {s : Set ℂ} {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

theorem determinant (A : ℂ →L[ℝ] ℂ) :
    A.det = (A 1).re * (A I).im - (A I).re * (A 1).im := by
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coe_basisOneI_repr,coe_basisOneI]

theorem column (A : ℂ →L[ℝ] ℂ) :
    adjugate A I = (-(A I).re) • (1 : ℂ) + (A 1).re • I := by
  have t := adjugate_matrix basisOneI A I
  rw [Matrix.adjugate_fin_two] at t
  have u := congrFun t 0
  have v := congrFun t 1
  simp [LinearMap.toMatrix_apply,coe_basisOneI_repr,coe_basisOneI,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two] at u v
  exact Complex.ext (by simpa using u) (by simpa using v)

theorem coords (z : ℂ) : z.re • (1 : ℂ) + z.im • I = z := by
  simpa only [real_smul,mul_one] using z.re_add_im

theorem eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℂ →L[ℝ] E) (z : ℂ) : B z = z.re • B 1 + z.im • B I := by
  exact (congrArg B (coords z).symm).trans (by rw [map_add,map_smul,map_smul])

theorem regular {p q : ℝ} (n : A 1 ≠ 0) (k : q ≠ 0)
    (b : A I = p • A 1 + q • (I * A 1)) :
    A.det ≠ 0 ∧ (0 < A.det ↔ 0 < q) := by
  have d : A.det = q * ‖A 1‖ ^ 2 := by
    rw [determinant,b,← normSq_eq_norm_sq,normSq_apply]
    simp only [add_re,add_im,smul_re,smul_im,I_mul_re,I_mul_im,smul_eq_mul]
    ring
  have w := sq_pos_of_pos (norm_pos_iff.mpr n)
  rw [d]
  exact ⟨mul_ne_zero k w.ne',mul_pos_iff_of_pos_right w⟩

theorem compare {B : ℂ →L[ℝ] ℂ} {p q : ℝ} (n : A 1 ≠ 0)
    (b : A I = p • A 1 + q • (I * A 1)) (c : B I = p • B 1 + q • (I * B 1)) :
    B (adjugate A I) = I • B (adjugate A 1) := by
  let r := B 1 / A 1
  have t : B 1 = r * A 1 := (div_mul_cancel₀ _ n).symm
  have k : B I = r * A I := by
    rw [b,c,t,real_smul,real_smul,real_smul,real_smul]
    ring
  have g (z) : B z = r * A z := by
    rw [eval B z,eval A z,t,k,real_smul,real_smul,real_smul,real_smul]
    ring
  rw [g,g,mul_adjugate,mul_adjugate,real_smul,real_smul,smul_eq_mul]
  ring

end QINilpotent.PaperII.Plane
