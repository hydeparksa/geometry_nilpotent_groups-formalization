module

public import QINilpotent.PaperII.Primitive.Pairing

/-! Apply the product rule to the compact test multiplied
by the coefficient. The term containing both differentials
vanishes by the proportionality assumption. -/
@[expose] public section
namespace QINilpotent.PaperII.Primitive
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane

variable {p q f g h : ℂ → ℂ} {a b χ : ℂ → ℝ} {x y z u v : ℂ} {s : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {φ : ContDiffBump (0 : ℂ)} {r t : ℝ} {k l : ℝ≥0}

def Parallel (p q : ℂ → ℂ) : Prop :=
  ∀ᵐ x, fderiv ℝ p x I * fderiv ℝ q x 1 = fderiv ℝ p x 1 * fderiv ℝ q x I

noncomputable def form (p q : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ := p z • fderiv ℝ q z

def CurlFree (A : ℂ → ℂ →L[ℝ] ℂ) : Prop :=
  ∀ χ : ℂ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∫ x, fderiv ℝ χ x I • A x 1 - fderiv ℝ χ x 1 • A x I) = 0

theorem form_int (l : LocallyLipschitz p) (k : LocallyLipschitz q) :
    LocallyIntegrable (form p q) volume :=
  (local_diff k).continuous_smul l.continuous

theorem curl (l : LocallyLipschitz p) (k : LocallyLipschitz q) (b : Parallel p q) :
    CurlFree (form p q) := by
  intro χ c a
  have t := (c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz
  have z := pair (product (ofRealCLM.lipschitzWith.locallyLipschitz.comp t) l) k
    (a.comp_left (map_zero ofRealCLM)).mul_right
  refine Eq.trans (integral_congr_ae ?_) z.2
  filter_upwards [ae_diff l,b] with x u v
  have d := c.differentiable (by simp) x
  rw [fderiv_fun_mul (ofRealCLM.differentiableAt.comp _ d) u,fderiv_comp _ ofRealCLM.differentiableAt d]
  simp only [form,real_smul,add_apply,smul_apply,smul_eq_mul,Function.comp_apply,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,ofRealCLM_apply]
  linear_combination -(↑(χ x) : ℂ) * v

theorem symmetric (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (h : B I 1 = B 1 I) (x y : ℂ) :
    B x y = B y x := by
  rw [Plane.eval B x,Plane.eval B y]
  simp only [add_apply,smul_apply]
  rw [Plane.eval (B 1) x,Plane.eval (B 1) y,Plane.eval (B I) x,Plane.eval (B I) y,h]
  module

end QINilpotent.PaperII.Primitive
